From Stdlib Require Import List Arith Lia ZArith.
From VLN Require Export Torsor Syntax Reduction.
Import ListNotations.

(** Entries are stored newest first. A telescope, in contrast, is read
    from its outermost binder to its innermost. *)
Definition lctx := list (D * tm).
Definition ictx := list tm.
Definition lctx_emp : lctx := [].
Definition lctx_ext (G : lctx) i A := (i,A) :: G.
Fixpoint lookup_lvl (G : lctx) (x : D) : option tm :=
  match G with
  | [] => None
  | (y,A)::G' => if d_eqb x y then Some A else lookup_lvl G' x
  end.
Definition lctx_trunc j (G : lctx) :=
  filter (fun e => d_ltb (fst e) j) G.
Definition lctx_shift k (G : lctx) :=
  map (fun e => (d_shift (fst e) k, shift_lvl k (snd e))) G.
Definition lctx_subst_par rho (G : lctx) :=
  map (fun e => (fst e, subst_lvl_par rho (snd e))) G.
Fixpoint lctx_sub_lvl p x (G : lctx) : lctx :=
  match G with
  | [] => []
  | (y,A)::G' =>
    if d_ltb y x then G
    else if d_eqb y x then G'
    else (d_shift y (-1), sub_lvl p x A) :: lctx_sub_lvl p x G'
  end.
Definition d0 := mkD 0%Z.
Fixpoint tele_ext (d phi : ictx) : ictx :=
  match phi with [] => d | A::rest => tele_ext (A::d) rest end.
Fixpoint lookup_idx (d : ictx) (y : nat) : option tm :=
  match d with
  | [] => None
  | A::d' => option_map (lift_idx 1 0)
                (match y with 0 => Some A | S z => lookup_idx d' z end)
  end.

Lemma lookup_bound d y T : lookup_idx d y = Some T -> y < length d.
Proof.
  revert y T; induction d; intros [|y] T H; simpl in *; try discriminate; try lia.
  destruct (lookup_idx d y) eqn:E; [specialize (IHd _ _ E); lia|discriminate].
Qed.

Definition seal_env (m : seal_mode) (G : lctx) (i : D) : lctx * D :=
  match m with SLocal => (G, i) | STotal => (lctx_emp, d0) end.

Lemma seal_env_cases s G i :
  (fst (seal_env s G i) = G /\ snd (seal_env s G i) = i) \/
  (fst (seal_env s G i) = lctx_emp /\ snd (seal_env s G i) = d0).
Proof. destruct s; simpl; auto. Qed.

(** Ordinals below omega squared, written omega * tier + finite part. *)
Record ord_w2 := Ord { ord_tier : nat; ord_fin : nat }.
Definition ord_zero := Ord 0 0.
Definition ord_lim (t : nat) := Ord t 0.
Definition ord_succ a := Ord (ord_tier a) (S (ord_fin a)).
Definition ord_le a b :=
  ord_tier a < ord_tier b \/ (ord_tier a = ord_tier b /\ ord_fin a <= ord_fin b).
Definition ord_lt a b := ord_le (ord_succ a) b.

Inductive LvlWf G d i n : tm -> Prop :=
| lw_lim t : LvlWf G d i n (TLim [] t)
| lw_succ k : LvlWf G d i n k -> LvlWf G d i n (TSucc [] k)
| lw_bvar y u : y < n -> lookup_idx d y = Some (TLevelLt [] u) -> LvlWf G d i n (TBVar [] y)
| lw_fvar x u : d_lt x i -> lookup_lvl G x = Some (TLevelLt [] u) -> LvlWf G d i n (TFVar [] x).

Fixpoint eval_lvl (F : D -> ord_w2) (B : nat -> ord_w2) (k : tm) : ord_w2 :=
  match k with
  | TLvl [] t => ord_lim t
  | TSucc [] t => ord_succ (eval_lvl F B t)
  | TBVar [] y => B y
  | TFVar [] x => F x
  | _ => ord_zero
  end.
Definition ValidVal G d i n F B :=
  (forall x u, d_lt x i -> lookup_lvl G x = Some (TLevelLt [] u) ->
    ord_lt (F x) (eval_lvl F (fun _ => ord_zero) u)) /\
  (forall y u, y < n -> lookup_idx d y = Some (TLevelLt [] u) ->
    ord_lt (B y) (eval_lvl F B u)).
Definition LvlLe G d i n k l := LvlWf G d i n k /\ LvlWf G d i n l /\
  forall F B, ValidVal G d i n F B -> ord_le (eval_lvl F B k) (eval_lvl F B l).
Definition LvlLt G d i n k l := LvlWf G d i n k /\ LvlWf G d i n l /\
  forall F B, ValidVal G d i n F B -> ord_lt (eval_lvl F B k) (eval_lvl F B l).

Lemma ord_trans a b c : ord_le a b -> ord_le b c -> ord_le a c.
Proof. unfold ord_le, ord_succ; simpl; lia. Qed.
Lemma ord_mono a b : ord_le a b -> ord_le (ord_succ a) (ord_succ b).
Proof. unfold ord_le, ord_succ; simpl; lia. Qed.
Lemma ord_refl a : ord_le a a.
Proof. unfold ord_le, ord_succ; simpl; lia. Qed.
Lemma ord_next a : ord_le a (ord_succ a).
Proof. unfold ord_le, ord_succ; simpl; lia. Qed.
Lemma lvl_le_refl G d i n k : LvlWf G d i n k -> LvlLe G d i n k k.
Proof. repeat split; auto using ord_refl. Qed.
Lemma lvl_le_trans G d i n k l m :
  LvlLe G d i n k l -> LvlLe G d i n l m -> LvlLe G d i n k m.
Proof. intros [K [_ P]] [_ [M Q]]; repeat split; eauto using ord_trans. Qed.
Lemma lvl_lt_le G d i n k l : LvlLt G d i n k l -> LvlLe G d i n k l.
Proof. intros [K [L P]]; repeat split; auto; intros; eapply ord_trans; [apply ord_next|apply P; auto]. Qed.
Lemma lvl_lt_le_trans G d i n k l m :
  LvlLt G d i n k l -> LvlLe G d i n l m -> LvlLt G d i n k m.
Proof. intros [K [_ P]] [_ [M Q]]; repeat split; unfold ord_lt in *; eauto using ord_trans. Qed.
Lemma lvl_le_lt_trans G d i n k l m :
  LvlLe G d i n k l -> LvlLt G d i n l m -> LvlLt G d i n k m.
Proof. intros [K [_ P]] [_ [M Q]]; repeat split; unfold ord_lt in *; eauto using ord_trans, ord_mono. Qed.
Lemma lvl_lt_trans G d i n k l m :
  LvlLt G d i n k l -> LvlLt G d i n l m -> LvlLt G d i n k m.
Proof. eauto using lvl_lt_le_trans, lvl_lt_le. Qed.
Lemma lvl_zero_le G d i n k : LvlWf G d i n k -> LvlLe G d i n (TZero []) k.
Proof.
  intros K; split; [constructor|split; auto]; intros F B _; simpl.
  unfold ord_le, ord_lim; simpl; lia.
Qed.
Lemma lvl_zero_omega G d i n : LvlLt G d i n (TZero []) (TOmega []).
Proof. repeat split; try constructor; intros; left; simpl; lia. Qed.
Lemma lvl_lt_succ G d i n k : LvlWf G d i n k -> LvlLt G d i n k (TSucc [] k).
Proof. intros; repeat split; auto using lw_succ; intros; apply ord_refl. Qed.
Lemma lvl_succ_omega G d i n k :
  LvlLt G d i n k (TOmega []) -> LvlLt G d i n (TSucc [] k) (TOmega []).
Proof.
  intros [K [L P]]; repeat split; auto using lw_succ.
  intros F B V; specialize (P F B V); simpl in *.
  unfold ord_lt, ord_le, ord_succ, ord_lim in *; simpl in *; lia.
Qed.
Lemma lvl_le_succ_mono G d i n k l :
  LvlLe G d i n k l -> LvlLe G d i n (TSucc [] k) (TSucc [] l).
Proof. intros [K [L P]]; repeat split; auto using lw_succ; intros; apply ord_mono, P; auto. Qed.
Lemma lvl_lt_succ_mono G d i n k l :
  LvlLt G d i n k l -> LvlLt G d i n (TSucc [] k) (TSucc [] l).
Proof. intros [K [L P]]; repeat split; auto using lw_succ; intros; apply ord_mono, P; auto. Qed.

Lemma lvl_scope G d i n k : LvlWf G d i n k -> wf_raw k /\ lc_at n k /\ lvl_below i k.
Proof.
  induction 1; rewrite ?wf_uop; simpl; try tauto;
    (split; [split; [exact I|exists n; simpl; auto]|auto]).
Qed.
Lemma lvl_normal G d i n k : LvlWf G d i n k -> forall t, pstep k t -> t = k.
Proof.
  induction 1; intros v' R; try solve [eapply pstep_lvl_inv; eauto].
  - destruct (pstep_uop_inv _ _ _ R) as [w [-> P]]; now rewrite (IHLvlWf _ P).
  - remember (TBVar [] y) as v; destruct R; try discriminate; [congruence|destruct b; discriminate|].
    unfold prod1, pi_act, mk_pi in Heqv; destruct b; try discriminate; destruct phi; discriminate.
  - remember (TFVar [] x) as v; destruct R; try discriminate; [congruence|destruct b; discriminate|].
    unfold prod1, pi_act, mk_pi in Heqv; destruct b; try discriminate; destruct phi; discriminate.
Qed.
Lemma normal_steps k : (forall t, pstep k t -> t = k) -> forall t, msteps k t -> t = k.
Proof. intros P t R; induction R; auto; rewrite (P _ H) in *; auto. Qed.
Lemma lvl_conv_eq G d i n k l :
  LvlWf G d i n k -> LvlWf G d i n l -> Conv k l -> k = l.
Proof.
  intros K L C; destruct (conv_join _ _ C) as [w [_ [P Q]]].
  exact (eq_trans (eq_sym (normal_steps _ (lvl_normal _ _ _ _ _ K) _ P))
    (normal_steps _ (lvl_normal _ _ _ _ _ L) _ Q)).
Qed.

Lemma lvl_free G d i n k : LvlWf G d i n k -> G = lctx_emp -> pfree k.
Proof. induction 1; intros; subst; simpl; auto; discriminate. Qed.

Lemma raw_uop G d i n k op : LvlWf G d i n k -> wf_raw (TUOp [] op k) /\ lc_at n (TUOp [] op k).
Proof. intros K; rewrite wf_uop; simpl; pose proof (lvl_scope _ _ _ _ _ K); tauto. Qed.

Lemma eval_closed G i k : LvlWf G [] i 0 k -> forall F B C, eval_lvl F B k = eval_lvl F C k.
Proof. induction 1; intros; simpl; auto; [f_equal; auto|lia]. Qed.

Lemma eval_empty k : LvlWf lctx_emp [] d0 0 k ->
  forall X Y F B, eval_lvl X Y k = eval_lvl F B k.
Proof. induction 1; intros; simpl; auto; try discriminate; f_equal; auto. Qed.

Lemma lim_plus_wf G d i n t m : LvlWf G d i n (lim_plus t m).
Proof. induction m; simpl; constructor; auto. Qed.
Lemma eval_lim_plus F B t m : eval_lvl F B (lim_plus t m) = Ord t m.
Proof. induction m; simpl; [auto|now rewrite IHm]. Qed.

Lemma lim_le G d i n t u : t <= u -> LvlLe G d i n (TLim [] t) (TLim [] u).
Proof. intros; split; [constructor|split; [constructor|]]; intros; unfold ord_le; simpl; lia. Qed.

Lemma nat_wf G d i n m : LvlWf G d i n (nat_lvl m).
Proof. apply lim_plus_wf. Qed.
Lemma eval_nat F B m : eval_lvl F B (nat_lvl m) = Ord 0 m.
Proof. apply eval_lim_plus. Qed.
Lemma nat_lt G d i n m p : m < p -> LvlLt G d i n (nat_lvl m) (nat_lvl p).
Proof. intros; repeat split; auto using nat_wf; intros; rewrite !eval_nat; right; auto. Qed.

(** Reduction and conversion at literal bounds and universes. *)
Lemma bound_normal G d i n u : LvlWf G d i n u ->
  forall t, pstep (TLevelLt [] u) t -> t = TLevelLt [] u.
Proof.
  intros V t R; destruct (pstep_uop_inv _ _ _ R) as [v [-> P]].
  now rewrite (lvl_normal _ _ _ _ _ V _ P).
Qed.

Definition Stable a b := forall G d i n u, LvlWf G d i n u ->
  a = TLevelLt [] u -> b = a.
Lemma stable_id a : Stable a a.
Proof. unfold Stable; auto. Qed.
Lemma stable_par a b : pstep a b -> Stable a b.
Proof. intros R G d i n u U E; subst; eauto using bound_normal. Qed.
Lemma step_unary a b : step a b -> forall op k, a = TUOp [] op k -> exists v, step k v.
Proof.
  destruct 1; intros op0 t E; try discriminate; try solve [destruct b; discriminate];
    try solve [unfold prod1, pi_act, mk_pi in E; destruct b; try discriminate; destruct phi; discriminate].
  injection E as -> ->; eauto.
Qed.
Lemma lvl_no_step G d i n k : LvlWf G d i n k -> forall t, ~ step k t.
Proof.
  induction 1; intros v' R.
  all: try solve [destruct (step_unary _ _ R _ _ eq_refl) as [v Q]; exact (IHLvlWf _ Q)].
  all: inversion R; subst; try discriminate;
    match goal with
    | E : bind _ ?b = _ |- _ => destruct b; discriminate
    | E : prod1 _ ?b = _ |- _ => unfold prod1, pi_act, mk_pi in E;
        destruct b; try discriminate; destruct phi; discriminate
    end.
Qed.
Lemma stable_step a b : step a b -> Stable a b.
Proof.
  intros R G d i n u U E; destruct (step_unary _ _ R _ _ E) as [v Q].
  exfalso; eapply lvl_no_step; eauto.
Qed.

Lemma to_universe G d i n k T : LvlWf G d i n k -> Conv T (TU [] k) -> msteps T (TU [] k).
Proof.
  intros K C; destruct (conv_join _ _ C) as [w [_ [P Q]]].
  destruct (msteps_uop_inv _ _ _ Q) as [v [-> R]].
  now rewrite (normal_steps _ (lvl_normal _ _ _ _ _ K) _ R) in P.
Qed.

(** Cumulativity adds universe comparison to conversion. *)
Inductive Cumul G d i n : tm -> tm -> Prop :=
| cum_conv A B : Conv A B -> Cumul G d i n A B
| cum_u A B k l : Conv A (TU [] k) -> LvlLe G d i n k l -> Conv (TU [] l) B -> Cumul G d i n A B.
Lemma cumul_conv_l G d i n A B C :
  Conv A B -> Cumul G d i n B C -> Cumul G d i n A C.
Proof. intros E R; destruct R; eauto using Cumul, conv_trans. Qed.
Lemma cumul_conv_r G d i n A B C :
  Cumul G d i n A B -> Conv B C -> Cumul G d i n A C.
Proof. intros R E; destruct R; eauto using Cumul, conv_trans. Qed.
Lemma cumul_trans G d i n A B C :
  Cumul G d i n A B -> Cumul G d i n B C -> Cumul G d i n A C.
Proof.
  intros R S; destruct R; [eauto using cumul_conv_l|]; destruct S; [eauto using cumul_conv_r, cum_u|].
  assert (l = k0) by (eapply lvl_conv_eq; [apply H0|apply H3|apply conv_u_inj; eauto using conv_trans]).
  subst; eauto using cum_u, lvl_le_trans.
Qed.
Lemma cumul_u_inv G d i n k l :
  Cumul G d i n (TU [] k) (TU [] l) -> LvlWf G d i n k -> LvlWf G d i n l -> LvlLe G d i n k l.
Proof.
  intros C K L; inversion C; subst.
  - replace l with k by (eapply lvl_conv_eq; eauto using conv_u_inj); auto using lvl_le_refl.
  - replace k with k0 by (symmetry; eapply lvl_conv_eq; [exact K|apply H0|auto using conv_u_inj]).
    replace l with l0 by (eapply lvl_conv_eq; [apply H0|exact L|auto using conv_u_inj]); auto.
Qed.
Lemma cumul_to_pi G d i n T a b : Cumul G d i n T (prod1 a b) -> Conv T (prod1 a b).
Proof. inversion 1; subst; auto; exfalso; eapply conv_u_pi_absurd; eauto. Qed.
Lemma pi_injective a b x y : Conv (prod1 a b) (prod1 x y) -> Conv a x /\ Conv b y.
Proof.
  intros C; destruct (conv_wf _ _ C) as [P Q]; rewrite wf_prod1 in P,Q.
  destruct P,Q; apply conv_pi_inj; auto.
Qed.
Lemma conv_prod a b x y : Conv a x -> Conv b y -> Conv (prod1 a b) (prod1 x y).
Proof. intros; apply conv_pi_act; auto; constructor; auto; constructor. Qed.

Lemma cumul_pi_inv G d i n a b x y : Cumul G d i n (prod1 a b) (prod1 x y) ->
  Conv a x /\ Conv b y.
Proof. intros; apply pi_injective; eauto using cumul_to_pi. Qed.
Lemma cumul_levellt_inv G d i n u B :
  Cumul G d i n (TLevelLt [] u) B -> Conv (TLevelLt [] u) B.
Proof. intros C; inversion C; subst; auto; apply conv_uop_inj in H as [E _]; discriminate. Qed.

(** An action on levels transports inequalities by pulling valuations back. *)
Record LevelMap G d i n F e j r (f : tm -> tm) : Prop := {
  lm_wf : forall k, LvlWf G d i n k -> LvlWf F e j r (f k);
  lm_val : forall X Y, ValidVal F e j r X Y -> exists X' Y',
    ValidVal G d i n X' Y' /\
    forall k, LvlWf G d i n k -> eval_lvl X Y (f k) = eval_lvl X' Y' k
}.
Lemma level_map_ext G d i n F e j r f g :
  LevelMap G d i n F e j r f ->
  (forall k, LvlWf G d i n k -> g k = f k) -> LevelMap G d i n F e j r g.
Proof.
  intros [W V] E; constructor.
  - intros k K; rewrite E by auto; now apply W.
  - intros X Y P; destruct (V X Y P) as [A [B [Q R]]].
    exists A,B; split; auto; intros k K; rewrite E by auto; now apply R.
Qed.

Lemma map_le G d i n F e j r f k l : LevelMap G d i n F e j r f ->
  LvlLe G d i n k l -> LvlLe F e j r (f k) (f l).
Proof.
  intros [W V] [K [L P]]; split; [auto|split;auto].
  intros X Y H; destruct (V X Y H) as [A [B [R E]]]; rewrite E, E by auto; auto.
Qed.
Lemma map_lt G d i n F e j r f k l : LevelMap G d i n F e j r f ->
  LvlLt G d i n k l -> LvlLt F e j r (f k) (f l).
Proof.
  intros [W V] [K [L P]]; split; [auto|split;auto].
  intros X Y H; destruct (V X Y H) as [A [B [R E]]]; rewrite E, E by auto; auto.
Qed.
Lemma map_cumul G d i n F e j r f A B : LevelMap G d i n F e j r f ->
  (forall k, f (TU [] k) = TU [] (f k)) ->
  (forall x y, Conv x y -> Conv (f x) (f y)) ->
  Cumul G d i n A B -> Cumul F e j r (f A) (f B).
Proof.
  intros R E P C; destruct C; [auto using cum_conv|].
  eapply cum_u; [|exact (map_le _ _ _ _ _ _ _ _ _ _ _ R H0)|]; rewrite <- E; auto.
Qed.

Definition Bounded G d i n k := exists t, LvlLe G d i n k (TLim [] t).
Lemma bounded_map G d i n F e j r k f : LevelMap G d i n F e j r f ->
  (forall m, f (TLim [] m) = TLim [] m) ->
  Bounded G d i n k -> Bounded F e j r (f k).
Proof.
  intros R E [m P]; exists m; pose proof (map_le _ _ _ _ _ _ _ _ _ _ _ R P) as Q; now rewrite E in Q.
Qed.

(** Changing the outer environment without changing the terms. *)
Definition Includes G i H j := forall x a, d_lt x i -> lookup_lvl G x = Some a ->
  d_lt x j /\ lookup_lvl H x = Some a.
Lemma incl_ext G i a : Includes G i (lctx_ext G i a) (d_shift i 1).
Proof.
  intros x b X E; simpl; split.
  - unfold d_lt in *; rewrite d_diff_shift_left; lia.
  - destruct (d_eqb x i) eqn:F; auto.
    apply d_eqb_spec in F; subst; now apply d_lt_irrefl in X.
Qed.

Lemma identity_levels G d i n F e j r :
  (forall x u, d_lt x i -> lookup_lvl G x = Some (TLevelLt [] u) ->
    d_lt x j /\ lookup_lvl F x = Some (TLevelLt [] u)) ->
  (forall y u, y < n -> lookup_idx d y = Some (TLevelLt [] u) ->
    y < r /\ lookup_idx e y = Some (TLevelLt [] u)) ->
  LevelMap G d i n F e j r (fun t => t).
Proof.
  intros P Q; constructor.
  - intros t V; induction V; auto using lw_lim, lw_succ.
    + destruct (Q _ _ H H0); eauto using lw_bvar.
    + destruct (P _ _ H H0); eauto using lw_fvar.
  - intros X Y [U V]; exists X,Y; split; auto; split.
    + intros x u L K; destruct (P _ _ L K); eauto.
    + intros y u L K; destruct (Q _ _ L K); eauto.
Qed.

Lemma levels_weaken G d i n F j : Includes G i F j ->
  LevelMap G d i n F d j n (fun k => k).
Proof.
  intros E; apply identity_levels; [intros; eapply E; eauto|intros; auto].
Qed.
Lemma cumul_weaken_lvl G d i n F j A B : Includes G i F j ->
  Cumul G d i n A B -> Cumul F d j n A B.
Proof. intros E; apply (map_cumul _ _ _ _ _ _ _ _ _ _ _ (levels_weaken _ d _ n _ _ E)); auto. Qed.

(** Exact inclusion of literal bounds suffices for an identity action.
    This applies even beneath a local seal, where there is no stack slot. *)
Definition NoBound A := forall u, A <> TLevelLt [] u.

Lemma ext_bound G i A x u : NoBound A -> d_lt x (d_shift i 1) ->
  lookup_lvl (lctx_ext G i A) x = Some (TLevelLt [] u) ->
  d_lt x i /\ lookup_lvl G x = Some (TLevelLt [] u).
Proof.
  intros N L; simpl; destruct (d_eqb x i) eqn:E.
  - injection 1 as H; contradiction (N u).
  - intros; split; auto; unfold d_eqb in E; apply Z.eqb_neq in E.
    unfold d_lt in *; rewrite d_diff_shift_left in L; lia.
Qed.

Lemma ext_levels G d i n A : NoBound A ->
  LevelMap (lctx_ext G i A) d (d_shift i 1) n G d i n (fun t => t).
Proof. intros; apply identity_levels; [intros; eapply ext_bound; eauto|intros; auto]. Qed.
Lemma ext_valid G d i n A F B : NoBound A ->
  (ValidVal (lctx_ext G i A) d (d_shift i 1) n F B <-> ValidVal G d i n F B).
Proof.
  intros N; split; intros [P Q]; split; auto; intros x u L K.
  - destruct (incl_ext _ _ A _ _ L K); auto.
  - destruct (ext_bound _ _ _ _ _ N L K); auto.
Qed.
Lemma ext_LvlWf G d i n A k : NoBound A ->
  (LvlWf (lctx_ext G i A) d (d_shift i 1) n k <-> LvlWf G d i n k).
Proof.
  intros N; split.
  - apply (lm_wf _ _ _ _ _ _ _ _ _ (ext_levels G d i n A N)); auto.
  - apply (lm_wf _ _ _ _ _ _ _ _ _ (levels_weaken _ d _ n _ _ (incl_ext G i A))); auto.
Qed.
Lemma ext_LvlLe G d i n A k l : NoBound A ->
  (LvlLe (lctx_ext G i A) d (d_shift i 1) n k l <-> LvlLe G d i n k l).
Proof.
  intros N; split.
  - apply (map_le _ _ _ _ _ _ _ _ _ _ _ (ext_levels G d i n A N)); auto.
  - apply (map_le _ _ _ _ _ _ _ _ _ _ _ (levels_weaken _ d _ n _ _ (incl_ext G i A))); auto.
Qed.
Lemma ext_LvlLt G d i n A k l : NoBound A ->
  (LvlLt (lctx_ext G i A) d (d_shift i 1) n k l <-> LvlLt G d i n k l).
Proof.
  intros N; split.
  - apply (map_lt _ _ _ _ _ _ _ _ _ _ _ (ext_levels G d i n A N)); auto.
  - apply (map_lt _ _ _ _ _ _ _ _ _ _ _ (levels_weaken _ d _ n _ _ (incl_ext G i A))); auto.
Qed.
Lemma ext_Cumul G d i n A k l : NoBound A ->
  (Cumul (lctx_ext G i A) d (d_shift i 1) n k l <-> Cumul G d i n k l).
Proof.
  intros N; split.
  - apply (map_cumul _ _ _ _ _ _ _ _ _ _ _ (ext_levels G d i n A N)); auto.
  - apply (map_cumul _ _ _ _ _ _ _ _ _ _ _ (levels_weaken _ d _ n _ _ (incl_ext G i A))); auto.
Qed.

(** Renamings respect lifted lookup. *)
Lemma lift_one t : lift_idx 1 0 t = ren_idx S t.
Proof. apply ren_idx_ext; intros y; apply Nat.add_1_r. Qed.
Lemma ren_lift xi t :
  ren_idx (up_ren xi) (lift_idx 1 0 t) = lift_idx 1 0 (ren_idx xi t).
Proof. rewrite !lift_one, !ren_idx_comp; reflexivity. Qed.
Lemma ren_bind xi a b :
  ren_idx xi (bind a b) = bind (ren_idx xi a) (ren_idx (up_ren xi) b).
Proof. unfold bind; rewrite ren_idx_tconcat; reflexivity. Qed.

Definition RenCtx d e xi := forall y T, lookup_idx d y = Some T ->
  lookup_idx e (xi y) = Some (ren_idx xi T).
Lemma ren_up d e xi a : RenCtx d e xi ->
  RenCtx (a::d) (ren_idx xi a::e) (up_ren xi).
Proof.
  intros R [|y] T E; simpl in *.
  - injection E as <-; now rewrite ren_lift.
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as <-; now rewrite (R _ _ K), ren_lift.
Qed.

Lemma ren_tail d a : RenCtx d (a::d) S.
Proof. intros y T E; simpl; now rewrite E, <- lift_one. Qed.

Lemma lift_level_inv a u : lift_idx 1 0 a = TLevelLt [] u ->
  exists v, a = TLevelLt [] v /\ u = lift_idx 1 0 v.
Proof. rewrite lift_one; destruct a; simpl; try discriminate; destruct phi; simpl; try discriminate; intros E; exists a; rewrite lift_one; split; congruence. Qed.

Lemma eval_ren G d i n k : LvlWf G d i n k -> forall xi X Y,
  eval_lvl X Y (ren_idx xi k) = eval_lvl X (fun y => Y (xi y)) k.
Proof. induction 1; simpl; intros; auto; f_equal; auto. Qed.

(** Index substitution and evaluation. *)
Lemma subst_prod s a b :
  subst_idx s (prod1 a b) = prod1 (subst_idx s a) (subst_idx (up_sub s) b).
Proof. unfold prod1, pi_act; rewrite subst_idx_mk_pi; reflexivity. Qed.
Lemma subst_bind s a b :
  subst_idx s (bind a b) = bind (subst_idx s a) (subst_idx (up_sub s) b).
Proof. unfold bind; rewrite subst_idx_tconcat; reflexivity. Qed.
Lemma subst_lift s t :
  subst_idx (up_sub s) (lift_idx 1 0 t) = lift_idx 1 0 (subst_idx s t).
Proof. rewrite !lift_one, subst_ren_idx, ren_subst_idx; reflexivity. Qed.

Lemma eval_sub G d i n k : LvlWf G d i n k -> forall s X Y,
  eval_lvl X Y (subst_idx s k) = eval_lvl X (fun y => eval_lvl X Y (s y)) k.
Proof. induction 1; simpl; intros; rewrite ?tconcat_nil; auto; f_equal; auto. Qed.

Lemma subst_vars t : wf_raw t -> subst_idx (fun y => TBVar [] y) t = t.
Proof. intros W; apply subst_idx_id; [apply W|reflexivity]. Qed.

Lemma single_sub_zero p y : single_sub p 0 y = head_sub p y.
Proof. destruct y; unfold single_sub; simpl; [apply lift_idx_zero|now rewrite Nat.sub_0_r]. Qed.

(** Parallel substitution preserves lifted lookup for closed images. *)
Lemma par_lift rho t : (forall x, lc_at 0 (rho x)) ->
  subst_lvl_par rho (lift_idx 1 0 t) = lift_idx 1 0 (subst_lvl_par rho t).
Proof. intros; rewrite !lift_one, subst_lvl_par_ren_idx_comm; auto. Qed.

Lemma lookup_map d y T rho : (forall x, lc_at 0 (rho x)) ->
  lookup_idx d y = Some T ->
  lookup_idx (map (subst_lvl_par rho) d) y = Some (subst_lvl_par rho T).
Proof.
  intros C; revert T y; induction d; intros T [|y] E; simpl in *; try discriminate.
  - injection E as <-; now rewrite par_lift by auto.
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as <-; rewrite (IHd _ _ K); simpl.
    now rewrite par_lift by auto.
Qed.
Lemma par_prod rho a b : subst_lvl_par rho (prod1 a b) =
  prod1 (subst_lvl_par rho a) (subst_lvl_par rho b).
Proof. unfold prod1, pi_act; rewrite subst_lvl_par_mk_pi; reflexivity. Qed.
Lemma par_bind rho a b : subst_lvl_par rho (bind a b) =
  bind (subst_lvl_par rho a) (subst_lvl_par rho b).
Proof. unfold bind; rewrite subst_lvl_par_tconcat; reflexivity. Qed.

(** Shifting and restricting the outer context. *)
Lemma shifted_lookup G x A k : lookup_lvl G x = Some A ->
  lookup_lvl (lctx_shift k G) (d_shift x k) = Some (shift_lvl k A).
Proof.
  induction G as [|[y B] G IH]; simpl; [discriminate|].
  unfold d_eqb; rewrite d_diff_shift_both; destruct (Z.eqb _ _); [congruence|auto].
Qed.
Definition shift_var k x := TFVar [] (d_shift x k).

Lemma lctx_shift_cancel k G : lctx_shift (-k) (lctx_shift k G) = G.
Proof.
  induction G as [|[x A] G IH]; [reflexivity|].
  change ((d_shift (d_shift x k) (-k), shift_lvl (-k) (shift_lvl k A)) ::
          lctx_shift (-k) (lctx_shift k G) = (x,A)::G).
  now rewrite IH, d_shift_add, shift_lvl_add, Z.add_opp_diag_r, d_shift_zero, shift_lvl_zero.
Qed.
Lemma ictx_shift_cancel k d : map (shift_lvl (-k)) (map (shift_lvl k) d) = d.
Proof.
  induction d; [reflexivity|].
  cbn [map]; now rewrite IHd, shift_lvl_add, Z.add_opp_diag_r, shift_lvl_zero.
Qed.

Lemma par_below i rho t : (forall x, d_lt x i -> rho x = TFVar [] x) ->
  wf_raw t -> lvl_below i t -> subst_lvl_par rho t = t.
Proof.
  intros F W; generalize (pstep_refl _ W); generalize t at 2; clear W.
  intros u R; induction R; rewrite ?bind_lvl, ?prod1_lvl, ?par_bind, ?par_prod;
    simpl; intros L; try reflexivity; try (f_equal; tauto).
  all: try solve [destruct s; simpl in *; f_equal; tauto].
  now rewrite F, tconcat_nil by tauto.
Qed.

Lemma single_lvl_before p i x : d_lt x i -> single_lvl_sub p i x = TFVar [] x.
Proof. intros L; unfold single_lvl_sub; now rewrite (proj2 (d_ltb_spec _ _) L). Qed.

(** Agreement on the variables in scope suffices for level expressions. *)
Definition AgreeIdx d (f g : nat -> tm) :=
  forall y T, lookup_idx d y = Some T -> f y = g y.
Lemma agree_up d a f g : AgreeIdx d f g -> AgreeIdx (a::d) (up_sub f) (up_sub g).
Proof.
  intros E [|y] T L; [reflexivity|].
  simpl in L; destruct (lookup_idx d y) eqn:K; [|discriminate].
  simpl; now rewrite (E _ _ K).
Qed.
Lemma level_idx_support G d i n k : LvlWf G d i n k ->
  forall f g, AgreeIdx d f g -> subst_idx f k = subst_idx g k.
Proof. induction 1; intros f g E; simpl; auto; f_equal; eauto. Qed.

Definition AgreeLvl G (f g : D -> tm) :=
  forall x T, lookup_lvl G x = Some T -> f x = g x.
Lemma level_outer_support G d i n k : LvlWf G d i n k ->
  forall f g, AgreeLvl G f g -> subst_lvl_par f k = subst_lvl_par g k.
Proof. induction 1; intros f g E; simpl; auto; f_equal; eauto. Qed.

(** Opening relates lookup in two index stacks. When the distinguished
    slot is not a level bound, opening fixes every well-formed level. *)
Definition opening i k := sub_idx (TFVar [] i) k.
Lemma opening_bvar i k y : opening i k (TBVar [] y) =
  if y <? k then TBVar [] y else if y =? k then TFVar [] i else TBVar [] (y - 1).
Proof.
  unfold opening, sub_idx; simpl; rewrite tconcat_nil; unfold single_sub.
  destruct (y <? k), (y =? k); reflexivity.
Qed.
Lemma opening_bind i k a b : opening i k (bind a b) =
  bind (opening i k a) (opening i (S k) b).
Proof. unfold opening, bind; rewrite sub_idx_tconcat; reflexivity. Qed.
Lemma opening_prod i k a b : opening i k (prod1 a b) =
  prod1 (opening i k a) (opening i (S k) b).
Proof. unfold opening, prod1, pi_act; rewrite sub_idx_mk_pi; reflexivity. Qed.
Lemma opening_sub i k p b : opening i k (sub_idx p 0 b) =
  sub_idx (opening i k p) 0 (opening i (S k) b).
Proof.
  pose proof (sub_idx_sub_idx b p (TFVar [] i) k 0 I) as E.
  now rewrite Nat.add_0_r in E.
Qed.
Lemma opening_closed i k t : wf_raw t -> lc_at 0 t -> opening i k t = t.
Proof. intros R C; apply sub_idx_lc_id with (n:=0); auto using Nat.le_0_l; apply R. Qed.

Record Bridge (i : D) (A : tm) (d e : ictx) (k r : nat) (f : bool) : Prop := {
  bridge_depth : r <= S k;
  bridge_inactive : f = false -> r <= k;
  bridge_slot : f = true -> lookup_idx e k = Some A;
  bridge_lookup : forall y T, lookup_idx d y = Some T ->
    exists U, lookup_idx e y = Some U /\ opening i k U = T
}.
Lemma bridge_up i A d e k r f u : Bridge i A d e k r f -> lc_at 0 A ->
  Bridge i A (opening i k u::d) (u::e) (S k) (S r) f.
Proof.
  intros [L I0 K H] C; constructor; [lia|intros; specialize (I0 H0); lia| |].
  - intros F; simpl; rewrite K by auto; simpl; rewrite (lift_idx_lc_id _ 0) by auto; auto.
  - intros [|y] T E; simpl in *.
    + injection E as <-; exists (lift_idx 1 0 u); split; auto.
      unfold opening; symmetry; apply lift_idx_sub_idx_ge, Nat.le_0_l.
    + destruct (lookup_idx d y) eqn:Dv; [|discriminate]; injection E as <-.
      destruct (H _ _ Dv) as [U [J <-]]; rewrite J; exists (lift_idx 1 0 U); split; auto.
      unfold opening; symmetry; apply lift_idx_sub_idx_ge, Nat.le_0_l.
Qed.

Lemma bridge_fixed G i A d e k r f t : NoBound A -> Bridge i A d e k r f ->
  LvlWf G e i r t -> opening i k t = t.
Proof.
  intros N [D I0 K Q] V; induction V; auto.
  - unfold opening, sub_idx in *; simpl; congruence.
  - assert (y < k).
    { destruct f; [specialize (K eq_refl)|specialize (I0 eq_refl); lia].
      assert (y <> k) by (intros ->; apply (N u); congruence); lia. }
    rewrite opening_bvar; now rewrite (proj2 (Nat.ltb_lt _ _) H1).
Qed.
Definition Fixed G e i r k := forall t, LvlWf G e i r t -> opening i k t = t.
Lemma bridge_fix G i A d e k r f : NoBound A -> Bridge i A d e k r f -> Fixed G e i r k.
Proof. unfold Fixed; eauto using bridge_fixed. Qed.
