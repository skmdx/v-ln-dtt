From Stdlib Require Import List Arith Lia ZArith.
From VLN Require Export Reduction.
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

(** Single-binder presentation. [bind] adds one prefix to any node,
    [prod1] adds a domain and normalizes. The telescope rules follow below. *)
Inductive WfCtx : lctx -> ictx -> D -> nat -> Prop :=
| c_emp i : WfCtx lctx_emp [] i 0
| c_pad G i r : WfCtx G [] i 0 -> WfCtx G [] (d_shift i (Z.of_nat r)) 0
| c_lvl G i A l : WfCtx G [] i 0 -> HasType G [] i 0 A (TSort [] l) ->
    WfCtx (lctx_ext G i A) [] (d_shift i 1) 0
| c_idx G d i n B l : WfCtx G d i n -> HasType G d i n B (TSort [] l) ->
    WfCtx G (B::d) i (S n)
with HasType : lctx -> ictx -> D -> nat -> tm -> tm -> Prop :=
| h_bvar G d i n y T : WfCtx G d i n -> lookup_idx d y = Some T ->
    HasType G d i n (TBVar [] y) T
| h_fvar G d i n x T : WfCtx G d i n -> d_lt x i -> lookup_lvl G x = Some T ->
    HasType G d i n (TFVar [] x) T
| h_sort G d i n l : WfCtx G d i n ->
    HasType G d i n (TSort [] l) (TSort [] (S l))
| h_bind G d i n a b B l : HasType G d i n a (TSort [] l) ->
    HasType G (a::d) i (S n) b B -> HasType G d i n (bind a b) (prod1 a B)
| h_prod G d i n a b l s : HasType G d i n a (TSort [] l) ->
    HasType G (a::d) i (S n) b (TSort [] s) ->
    HasType G d i n (prod1 a b) (TSort [] (Nat.max l s))
| h_app G d i n m p a b : HasType G d i n m (prod1 a b) ->
    HasType G d i n p a -> HasType G d i n (TApp [] m p) (sub_idx p 0 b)
| h_lc G d i n m T : WfCtx G d i n -> HasType G [] i 0 m T ->
    HasType G d i n (TLc [] m) T
| h_unbox G d i n m T : WfCtx G d i n -> HasType lctx_emp [] d0 0 m T ->
    HasType G d i n (TUnbox [] m) T
| ty_conv G d i n m A B l : HasType G d i n m A -> Conv A B ->
    HasType G d i n B (TSort [] l) -> HasType G d i n m B.

Inductive WfTele G d i n : list tm -> nat -> Prop :=
| t_nil : WfCtx G d i n -> WfTele G d i n [] 0
| t_cons a phi l s : HasType G d i n a (TSort [] l) ->
    WfTele G (a::d) i (S n) phi s -> WfTele G d i n (a::phi) (Nat.max l s).

Lemma wfctx_length G d i n : WfCtx G d i n -> length d = n.
Proof. induction 1; simpl; auto. Qed.
Lemma wfctx_base G d i n : WfCtx G d i n -> WfCtx G [] i 0.
Proof. induction 1; eauto using WfCtx. Qed.
Lemma hastype_wfctx G d i n m T : HasType G d i n m T -> WfCtx G d i n.
Proof. induction 1; auto. Qed.
Lemma extend G d i n a l : HasType G d i n a (TSort [] l) -> WfCtx G (a::d) i (S n).
Proof. eauto using c_idx, hastype_wfctx. Qed.

Lemma lookup_bound d y T : lookup_idx d y = Some T -> y < length d.
Proof.
  revert y T; induction d; intros [|y] T H; simpl in *; try discriminate; try lia.
  destruct (lookup_idx d y) eqn:E; [specialize (IHd _ _ E); lia|discriminate].
Qed.

Lemma emp_free G d i n m T : HasType G d i n m T -> G = lctx_emp -> pfree m.
Proof.
  induction 1; intros E; subst; rewrite ?bind_pfree, ?prod1_pfree; simpl; auto.
  discriminate.
Qed.
Theorem hastype_emp_pfree d i n m T :
  HasType lctx_emp d i n m T -> pfree m.
Proof. eauto using emp_free. Qed.

Lemma term_scope G d i n m T : HasType G d i n m T ->
  wf_raw m /\ lc_at n m /\ lvl_below i m.
Proof.
  induction 1;
    rewrite ?wf_bind, ?bind_lc, ?bind_lvl, ?wf_prod1, ?prod1_lc, ?prod1_lvl,
            ?wf_app, ?wf_lc, ?wf_unbox; simpl.
  - rewrite <- (wfctx_length _ _ _ _ H).
    split; [apply (pstep_source _ _ (ps_bvar y))|eauto 6 using lookup_bound].
  - split; [apply (pstep_source _ _ (ps_fvar x))|auto].
  - split; [apply (pstep_source _ _ (ps_sort l))|auto].
  - tauto.
  - tauto.
  - tauto.
  - unfold wf_raw in *; tauto.
  - pose proof (hastype_emp_pfree _ _ _ _ _ H0); unfold wf_raw in *; tauto.
  - tauto.
Qed.
Theorem hastype_wf_raw G d i n m T : HasType G d i n m T -> wf_raw m.
Proof. apply term_scope. Qed.
Theorem hastype_lc_lvl G d i n m T : HasType G d i n m T -> lc_at n m /\ lvl_below i m.
Proof. apply term_scope. Qed.

Lemma level_entry G d i n : WfCtx G d i n -> forall x A, lookup_lvl G x = Some A ->
  d_lt x i /\ exists H l, HasType H [] x 0 A (TSort [] l).
Proof.
  induction 1; intros x T E; [discriminate| | |auto].
  - destruct (IHWfCtx _ _ E) as [L W]; split; [|exact W].
    unfold d_lt in *; rewrite d_diff_shift_left; lia.
  - simpl in E; destruct (d_eqb x i) eqn:Q.
    + apply d_eqb_spec in Q; subst; injection E as <-; split; [|eauto].
      unfold d_lt; rewrite d_diff_shift; reflexivity.
    + destruct (IHWfCtx _ _ E) as [L W]; split; [|exact W].
      unfold d_lt in *; rewrite d_diff_shift_left; lia.
Qed.
Lemma index_scope G d i n : WfCtx G d i n -> forall y T, lookup_idx d y = Some T ->
  wf_raw T /\ lc_at n T.
Proof.
  induction 1; intros y T E; try discriminate.
  destruct y; simpl in E.
  - injection E as <-; destruct (term_scope _ _ _ _ _ _ H0) as [W [C _]].
    split; [auto using wf_raw_lift_idx|rewrite <- Nat.add_1_r; auto using lc_at_lift_idx].
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as <-; destruct (IHWfCtx _ _ K).
    split; [auto using wf_raw_lift_idx|rewrite <- Nat.add_1_r; auto using lc_at_lift_idx].
Qed.

Lemma type_scope G d i n m T : HasType G d i n m T -> wf_raw T /\ lc_at n T.
Proof.
  induction 1.
  - eauto using index_scope.
  - destruct (level_entry _ _ _ _ H _ _ H1) as [_ [? [? W]]].
    destruct (term_scope _ _ _ _ _ _ W) as [R [C _]].
    split; eauto using lc_at_mono, Nat.le_0_l.
  - split; [apply (pstep_source _ _ (ps_sort _))|exact I].
  - rewrite wf_prod1, prod1_lc; pose proof (term_scope _ _ _ _ _ _ H); tauto.
  - split; [apply (pstep_source _ _ (ps_sort _))|exact I].
  - rewrite wf_prod1, prod1_lc in IHHasType1.
    destruct IHHasType1 as [[_ W] [_ C]].
    destruct (term_scope _ _ _ _ _ _ H0) as [R [L _]].
    split; [auto using wf_raw_sub_idx|apply lc_at_sub_idx; rewrite ?Nat.sub_0_r; auto using Nat.le_0_l].
  - destruct IHHasType; split; eauto using lc_at_mono, Nat.le_0_l.
  - destruct IHHasType; split; eauto using lc_at_mono, Nat.le_0_l.
  - pose proof (term_scope _ _ _ _ _ _ H1); tauto.
Qed.

(** Renamings respect lifted lookup. *)
Lemma lift_one t : lift_idx 1 0 t = ren_idx S t.
Proof. rewrite lift_idx_eq_ren_idx; apply ren_idx_ext; intros y; apply Nat.add_1_r. Qed.
Lemma ren_lift xi t :
  ren_idx (up_ren xi) (lift_idx 1 0 t) = lift_idx 1 0 (ren_idx xi t).
Proof. rewrite !lift_one, !ren_idx_comp; reflexivity. Qed.
Lemma ren_prod xi a b :
  ren_idx xi (prod1 a b) = prod1 (ren_idx xi a) (ren_idx (up_ren xi) b).
Proof. unfold prod1, pi_act; rewrite ren_idx_mk_pi; reflexivity. Qed.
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

Theorem Typing_ren_idx G d i n m T : HasType G d i n m T ->
  forall e r xi, WfCtx G e i r -> RenCtx d e xi ->
    HasType G e i r (ren_idx xi m) (ren_idx xi T).
Proof.
  induction 1; intros e r xi W R.
  - apply h_bvar; auto.
  - destruct (level_entry _ _ _ _ H _ _ H1) as [_ [? [? V]]].
    rewrite (ren_lc0 xi T) by apply (hastype_lc_lvl _ _ _ _ _ _ V); eauto using h_fvar.
  - apply h_sort; auto.
  - rewrite ren_bind, ren_prod; eapply h_bind; [apply IHHasType1; eauto|].
    apply IHHasType2; eauto using ren_up, extend.
  - rewrite ren_prod; eapply h_prod; [apply IHHasType1; eauto|].
    apply IHHasType2; eauto using ren_up, extend.
  - rewrite ren_idx_sub_idx0; specialize (IHHasType1 _ _ _ W R).
    rewrite ren_prod in IHHasType1; eapply h_app; eauto.
  - rewrite (ren_lc0 xi T) by apply (type_scope _ _ _ _ _ _ H0); apply h_lc; auto.
  - rewrite (ren_lc0 xi T) by apply (type_scope _ _ _ _ _ _ H0); apply h_unbox; auto.
  - eapply ty_conv; [apply IHHasType1|apply conv_ren_idx|apply IHHasType2]; eauto.
Qed.

Lemma hastype_weaken_idx G d i n m T a l :
  HasType G d i n m T -> HasType G d i n a (TSort [] l) ->
  HasType G (a::d) i (S n) (lift_idx 1 0 m) (lift_idx 1 0 T).
Proof.
  intros M A; rewrite !lift_one; eapply Typing_ren_idx; eauto using extend.
  intros y U E; simpl; now rewrite E, <- lift_one.
Qed.
Lemma weaken_closed G d i n m T :
  WfCtx G d i n -> HasType G [] i 0 m T -> HasType G d i n m T.
Proof.
  intros W M; rewrite <- (ren_idx_id m (fun y => y)), <- (ren_idx_id T (fun y => y)) by reflexivity.
  eapply Typing_ren_idx; eauto; intros y U E; discriminate.
Qed.

Lemma subst_prod s a b :
  subst_idx s (prod1 a b) = prod1 (subst_idx s a) (subst_idx (up_sub s) b).
Proof. unfold prod1, pi_act; rewrite subst_idx_mk_pi; reflexivity. Qed.
Lemma subst_bind s a b :
  subst_idx s (bind a b) = bind (subst_idx s a) (subst_idx (up_sub s) b).
Proof. unfold bind; rewrite subst_idx_tconcat; reflexivity. Qed.
Lemma subst_lift s t :
  subst_idx (up_sub s) (lift_idx 1 0 t) = lift_idx 1 0 (subst_idx s t).
Proof. rewrite !lift_one, subst_ren_idx, ren_subst_idx; reflexivity. Qed.

Definition SubCtx G d i e r s :=
  (forall y, wf_raw (s y)) /\
  forall y T, lookup_idx d y = Some T -> HasType G e i r (s y) (subst_idx s T).
Lemma sub_up G d i e r s a l :
  SubCtx G d i e r s -> HasType G e i r (subst_idx s a) (TSort [] l) ->
  SubCtx G (a::d) i (subst_idx s a::e) (S r) (up_sub s).
Proof.
  intros [W R] A; split.
  - intros [|y]; [apply (pstep_source _ _ (ps_bvar _))|apply wf_raw_ren_idx; auto].
  - intros [|y] T E; simpl in E.
    + injection E as <-; rewrite subst_lift; apply h_bvar; eauto using extend.
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as <-; rewrite subst_lift.
      pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ (R _ _ K) A) as P.
      rewrite (lift_one (s y)) in P; exact P.
Qed.

Theorem Typing_subst_idx G d i n m T : HasType G d i n m T ->
  forall e r s, WfCtx G e i r -> SubCtx G d i e r s ->
    HasType G e i r (subst_idx s m) (subst_idx s T).
Proof.
  induction 1; intros e r f W R.
  - simpl; rewrite tconcat_nil; apply R; auto.
  - destruct (level_entry _ _ _ _ H _ _ H1) as [_ [? [? V]]].
    destruct (term_scope _ _ _ _ _ _ V) as [[N _] [C _]].
    rewrite (subst_idx_lc0_id _ _ N C); eauto using h_fvar.
  - apply h_sort; auto.
  - rewrite subst_bind, subst_prod; eapply h_bind; [apply IHHasType1; eauto|].
    apply IHHasType2; eauto using sub_up, extend.
  - rewrite subst_prod; eapply h_prod; [apply IHHasType1; eauto|].
    apply IHHasType2; eauto using sub_up, extend.
  - rewrite subst_idx_sub_idx0 by (intros; apply (proj1 R)).
    specialize (IHHasType1 _ _ _ W R); rewrite subst_prod in IHHasType1; eapply h_app; eauto.
  - destruct (type_scope _ _ _ _ _ _ H0) as [[N _] C].
    rewrite (subst_idx_lc0_id _ _ N C); apply h_lc; auto.
  - destruct (type_scope _ _ _ _ _ _ H0) as [[N _] C].
    rewrite (subst_idx_lc0_id _ _ N C); apply h_unbox; auto.
  - eapply ty_conv; [apply IHHasType1|apply (conv_map (subst_idx f))|apply IHHasType2]; auto.
    intros; apply pstep_subst_idx; auto; intros; apply pstep_refl, R.
Qed.

Lemma head_morphism G d i n p a :
  HasType G d i n p a -> SubCtx G (a::d) i d n (head_sub p).
Proof.
  intros P; pose proof (hastype_wfctx _ _ _ _ _ _ P) as W.
  split.
  - intros [|y]; [eapply hastype_wf_raw; eauto|apply (pstep_source _ _ (ps_bvar _))].
  - intros [|y] T E; simpl in E; rewrite <- sub_idx_0.
    + injection E as <-; rewrite sub_idx_lift_cancel; [exact P|apply (type_scope _ _ _ _ _ _ P)].
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as <-; rewrite sub_idx_lift_cancel; [apply h_bvar; auto|apply (index_scope _ _ _ _ W _ _ K)].
Qed.
Theorem hastype_sub_idx G d i n p a m T :
  HasType G d i n p a -> HasType G (a::d) i (S n) m T ->
  HasType G d i n (sub_idx p 0 m) (sub_idx p 0 T).
Proof.
  intros; rewrite !sub_idx_0; eapply Typing_subst_idx; eauto using head_morphism, hastype_wfctx.
Qed.

(** Changing the outer environment without changing the terms. *)
Definition Includes G i H j := forall x a, d_lt x i -> lookup_lvl G x = Some a ->
  d_lt x j /\ lookup_lvl H x = Some a.
Lemma rebase G d i n m T : HasType G d i n m T ->
  forall F j, WfCtx F d j n -> Includes G i F j -> HasType F d j n m T.
Proof.
  induction 1; intros F j W E; eauto using h_bvar, h_sort, h_unbox, h_app, ty_conv.
  - destruct (E _ _ H0 H1); eauto using h_fvar.
  - eapply h_bind; [eauto|apply IHHasType2; eauto using extend].
  - eapply h_prod; [eauto|apply IHHasType2; eauto using extend].
  - apply h_lc; eauto using wfctx_base.
Qed.
Lemma rebase_ctx G d i n : WfCtx G d i n ->
  forall F j, WfCtx F [] j 0 -> Includes G i F j -> WfCtx F d j n.
Proof. induction 1; intros; eauto using c_idx, rebase. Qed.
Lemma transport_lvl G d i n m T F j : HasType G d i n m T ->
  WfCtx F [] j 0 -> Includes G i F j -> HasType F d j n m T.
Proof. eauto 6 using rebase, rebase_ctx, hastype_wfctx. Qed.
Theorem hastype_weaken_lvl G d i n m T F j : HasType G d i n m T ->
  WfCtx F [] j 0 -> d_le i j -> (forall x, d_lt x i -> lookup_lvl F x = lookup_lvl G x) ->
  HasType F d j n m T.
Proof.
  intros M W L E; eapply transport_lvl; eauto.
  intros x a X K; rewrite E by auto; eauto using d_lt_le_trans.
Qed.
Theorem basepoint_independent d i n m T : HasType lctx_emp d i n m T ->
  forall j, HasType lctx_emp d j n m T.
Proof. intros; eapply transport_lvl; eauto using c_emp; intros x a L K; discriminate. Qed.
Lemma unbox_in G d i n m T : WfCtx G d i n -> HasType lctx_emp [] d0 0 m T ->
  HasType G d i n m T.
Proof.
  intros; eapply weaken_closed; eauto; eapply transport_lvl; eauto using wfctx_base.
  intros x a L K; discriminate.
Qed.

(** Generation reads the outermost binder or domain independently of
    how many entries were packed into the syntax node. *)
Inductive Head :=
| Atom | Binder (a b : tm) | Product (a b : tm) | Application (m p : tm)
| LocalSeal (m : tm) | TotalSeal (m : tm).

Definition view t :=
  match t with
  | TBVar (a::q) y => Binder a (TBVar q y)
  | TFVar (a::q) x => Binder a (TFVar q x)
  | TApp (a::q) m p => Binder a (TApp q m p)
  | TSort (a::q) l => Binder a (TSort q l)
  | TPi (a::q) b r c => Binder a (TPi q b r c)
  | TLc (a::q) m => Binder a (TLc q m)
  | TUnbox (a::q) m => Binder a (TUnbox q m)
  | TPi [] a [] b => Product a b
  | TPi [] a (b::r) c => Product a (TPi [] b r c)
  | TApp [] m p => Application m p
  | TLc [] m => LocalSeal m
  | TUnbox [] m => TotalSeal m
  | _ => Atom
  end.
Lemma view_bind a b : view (bind a b) = Binder a b.
Proof. destruct b; reflexivity. Qed.
Lemma view_prod a b : view (prod1 a b) = Product a b.
Proof. destruct b; try reflexivity; destruct phi; reflexivity. Qed.

Definition Generated G d i n h T :=
  match h with
  | Atom => True
  | Binder a b => exists l B, HasType G d i n a (TSort [] l) /\
      HasType G (a::d) i (S n) b B /\ Conv (prod1 a B) T
  | Product a b => exists l s, HasType G d i n a (TSort [] l) /\
      HasType G (a::d) i (S n) b (TSort [] s) /\ Conv (TSort [] (Nat.max l s)) T
  | Application m p => exists a b, HasType G d i n m (prod1 a b) /\
      HasType G d i n p a /\ Conv (sub_idx p 0 b) T
  | LocalSeal m => exists U, HasType G [] i 0 m U /\ Conv U T
  | TotalSeal m => exists U, HasType lctx_emp [] d0 0 m U /\ Conv U T
  end.
Lemma generation G d i n m T : HasType G d i n m T -> Generated G d i n (view m) T.
Proof.
  intros M; assert (C := conv_refl _ (proj1 (type_scope _ _ _ _ _ _ M))).
  revert C; generalize T at 2 3; induction M; intros U C;
    rewrite ?view_bind, ?view_prod; cbn [view Generated]; eauto 7 using conv_trans.
Qed.

Lemma product_inv G d i n a b l : HasType G d i n (prod1 a b) (TSort [] l) ->
  exists r s, HasType G d i n a (TSort [] r) /\
    HasType G (a::d) i (S n) b (TSort [] s) /\ Nat.max r s = l.
Proof.
  intros H; apply generation in H; rewrite view_prod in H.
  destruct H as [r [s [A [B C]]]]; eauto 6 using conv_sort_inj.
Qed.

Lemma incl_ext G i a : Includes G i (lctx_ext G i a) (d_shift i 1).
Proof.
  intros x b X E; simpl; split.
  - unfold d_lt in *; rewrite d_diff_shift_left; lia.
  - destruct (d_eqb x i) eqn:F; auto.
    apply d_eqb_spec in F; subst; now apply d_lt_irrefl in X.
Qed.
Lemma level_valid G d i n : WfCtx G d i n -> forall x a, lookup_lvl G x = Some a ->
  exists l, HasType G d i n a (TSort [] l).
Proof.
  intros W; induction W; intros x T K; [discriminate| | |].
  - destruct (IHW _ _ K) as [l M]; exists l; eapply hastype_weaken_lvl; eauto using c_pad.
    unfold d_le; rewrite d_diff_shift; lia.
  - assert (V := c_lvl _ _ _ _ W H); simpl in K; destruct (d_eqb x i).
    + injection K as <-; exists l; eauto using transport_lvl, incl_ext.
    + destruct (IHW _ _ K) as [s M]; exists s; eauto using transport_lvl, incl_ext.
  - destruct (IHW _ _ K) as [s M]; exists s.
    pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ M H) as L.
    destruct (level_entry _ _ _ _ W _ _ K) as [_ [? [? A]]].
    rewrite (lift_idx_lc_id T 0) in L by (try reflexivity; apply (hastype_lc_lvl _ _ _ _ _ _ A)); exact L.
Qed.
Lemma index_valid G d i n : WfCtx G d i n -> forall y a, lookup_idx d y = Some a ->
  exists l, HasType G d i n a (TSort [] l).
Proof.
  induction 1; intros y T K; try discriminate.
  destruct y; simpl in K.
  - injection K as <-; exists l; exact (hastype_weaken_idx _ _ _ _ _ _ _ _ H0 H0).
  - destruct (lookup_idx d y) eqn:E; [|discriminate].
    injection K as <-; destruct (IHWfCtx _ _ E) as [s M].
    exists s; exact (hastype_weaken_idx _ _ _ _ _ _ _ _ M H0).
Qed.
Theorem type_validity G d i n m T : HasType G d i n m T ->
  exists l, HasType G d i n T (TSort [] l).
Proof.
  induction 1; eauto using index_valid, level_valid, h_sort.
  - destruct IHHasType2 as [s V]; eauto using h_prod.
  - eauto using h_sort, hastype_wfctx.
  - destruct IHHasType1 as [l V]; apply product_inv in V.
    destruct V as [r [s [_ [B _]]]]; exists s.
    exact (hastype_sub_idx _ _ _ _ _ _ _ _ H0 B).
  - destruct IHHasType; eauto using weaken_closed.
  - destruct IHHasType; eauto using unbox_in.
Qed.

Corollary hastype_type_scope G d i n m T : HasType G d i n m T ->
  wf_raw T /\ lc_at n T /\ lvl_below i T.
Proof. intros M; destruct (type_validity _ _ _ _ _ _ M); eauto using term_scope. Qed.
Corollary lookup_lvl_scope G d i n x T :
  WfCtx G d i n -> lookup_lvl G x = Some T ->
  d_lt x i /\ wf_raw T /\ lc_at 0 T /\ lvl_below x T.
Proof.
  intros W K; destruct (level_entry _ _ _ _ W _ _ K) as [L [H [s A]]].
  eauto using term_scope.
Qed.

Lemma typed_conv G d i n m u A B :
  HasType G d i n m A -> HasType G d i n u B -> Conv A B -> HasType G d i n m B.
Proof. intros M U C; destruct (type_validity _ _ _ _ _ _ U); eauto using ty_conv. Qed.
Lemma typed_raw G d i n m T : HasType G d i n m T -> Conv m m.
Proof. eauto using conv_refl, hastype_wf_raw. Qed.
Lemma pi_valid G d i n m a b : HasType G d i n m (prod1 a b) ->
  exists r s, HasType G d i n a (TSort [] r) /\ HasType G (a::d) i (S n) b (TSort [] s).
Proof.
  intros M; destruct (type_validity _ _ _ _ _ _ M) as [? U].
  apply product_inv in U; firstorder.
Qed.
Lemma pi_injective a b x y : Conv (prod1 a b) (prod1 x y) -> Conv a x /\ Conv b y.
Proof.
  intros C; destruct (conv_wf _ _ C) as [P Q]; rewrite wf_prod1 in P,Q.
  destruct P,Q; apply conv_pi_inj; auto.
Qed.
Lemma conv_prod a b x y : Conv a x -> Conv b y -> Conv (prod1 a b) (prod1 x y).
Proof. intros; apply conv_pi_act; auto; constructor; auto; constructor. Qed.

Lemma subst_vars t : wf_raw t -> subst_idx (fun y => TBVar [] y) t = t.
Proof. intros W; apply subst_idx_id; [apply W|reflexivity]. Qed.

Lemma change_domain G d i n a b m T l :
  HasType G (a::d) i (S n) m T -> HasType G d i n b (TSort [] l) ->
  Conv a b -> HasType G (b::d) i (S n) m T.
Proof.
  intros M B C; pose proof (hastype_wfctx _ _ _ _ _ _ M) as W.
  pose proof (extend _ _ _ _ _ _ B) as V.
  rewrite <- (subst_vars m (hastype_wf_raw _ _ _ _ _ _ M)),
          <- (subst_vars T (proj1 (type_scope _ _ _ _ _ _ M))).
  eapply Typing_subst_idx; eauto; split; [intros; apply (pstep_source _ _ (ps_bvar _))|].
  intros y U K; destruct (index_valid _ _ _ _ W _ _ K) as [s Srt].
  rewrite subst_vars by (eapply hastype_wf_raw; eauto).
  destruct y; simpl in K.
  - injection K as <-.
    (* The target type is formed over the new stack by ordinary weakening. *)
    inversion W; subst.
    eapply ty_conv; [apply h_bvar; [exact V|reflexivity]|apply conv_lift_idx, conv_sym, C|].
    match goal with A : HasType G d i n a (TSort [] _) |- _ =>
      exact (hastype_weaken_idx _ _ _ _ _ _ _ _ A B) end.
  - apply h_bvar; auto.
Qed.

Lemma bind_elim G d i n a u x b :
  HasType G d i n (bind a u) (prod1 x b) -> HasType G (x::d) i (S n) u b.
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [s [X B]]].
  apply generation in M; rewrite view_bind in M.
  destruct M as [l [U [A [V C]]]]; apply pi_injective in C; destruct C.
  eauto using ty_conv, change_domain.
Qed.

Lemma lc_out G d i n m T : HasType G d i n (TLc [] m) T -> HasType G d i n m T.
Proof.
  intros M; pose proof (generation _ _ _ _ _ _ M) as [U [V C]].
  eapply typed_conv; [eapply weaken_closed; [eapply hastype_wfctx; exact M|exact V]|exact M|auto].
Qed.
Lemma unbox_out G d i n m T : HasType G d i n (TUnbox [] m) T -> HasType G d i n m T.
Proof.
  intros M; pose proof (generation _ _ _ _ _ _ M) as [U [V C]].
  eapply typed_conv; [eapply unbox_in; [eapply hastype_wfctx; exact M|exact V]|exact M|auto].
Qed.
Lemma peel_typed m G d i n x b u : HasType G d i n m (prod1 x b) ->
  peel1 m = Some u -> HasType G (x::d) i (S n) u b.
Proof.
  induction m using tm_ind; destruct phi; intros M E; try discriminate;
    try (injection E as <-; eapply bind_elim; exact M).
  - apply IHm; eauto using lc_out.
  - apply IHm; eauto using unbox_out.
Qed.

Definition Pres m u := forall G d i n T, HasType G d i n m T -> HasType G d i n u T.
Lemma pres_id t : Pres t t.
Proof. unfold Pres; auto. Qed.
Lemma pres_bind a a' u u' : Pres a a' -> Pres u u' ->
  (wf_raw a -> Conv a a') -> Pres (bind a u) (bind a' u').
Proof.
  intros F K C G d i n T M; pose proof (generation _ _ _ _ _ _ M) as V.
  rewrite view_bind in V; destruct V as [l [B [A [U E]]]].
  specialize (C (hastype_wf_raw _ _ _ _ _ _ A)).
  eapply typed_conv; [eapply h_bind; [apply F, A|eapply change_domain; [apply K, U|apply F, A|auto]]|exact M|].
  eapply conv_trans; [apply conv_prod; [apply conv_sym, C|apply conv_refl, (type_scope _ _ _ _ _ _ U)]|exact E].
Qed.
Lemma pres_prod a a' b b' : Pres a a' -> Pres b b' ->
  (wf_raw a -> Conv a a') -> Pres (prod1 a b) (prod1 a' b').
Proof.
  intros F K C G d i n T M; pose proof (generation _ _ _ _ _ _ M) as V.
  rewrite view_prod in V; destruct V as [l [s [A [B E]]]].
  eapply typed_conv; [|exact M|exact E].
  eapply h_prod; [apply F, A|eapply change_domain; [apply K, B|apply F, A|apply C; eauto using hastype_wf_raw]].
Qed.
Lemma pres_app m p m' p' u : Pres m m' -> Pres p p' -> (wf_raw p -> Conv p p') ->
  (forall G d i n a b, HasType G d i n m' (prod1 a b) -> HasType G d i n p' a ->
    HasType G d i n u (sub_idx p' 0 b)) -> Pres (TApp [] m p) u.
Proof.
  intros F K C R G d i n T M; pose proof (generation _ _ _ _ _ _ M) as [a [b [N [P E]]]].
  eapply typed_conv; [eapply R; [apply F, N|apply K, P]|exact M|].
  eapply conv_trans; [apply conv_sub_idx; [apply conv_sym, C; eauto using hastype_wf_raw|]|exact E].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [? [? [_ B]]]; eauto using typed_raw.
Qed.
Lemma pres_lc m u : Pres m u -> Pres (TLc [] m) (TLc [] u).
Proof.
  intros F G d i n T M; pose proof (generation _ _ _ _ _ _ M) as [U [N E]].
  eapply typed_conv; [apply h_lc; [eapply hastype_wfctx; exact M|apply F, N]|exact M|auto].
Qed.
Lemma pres_unbox m u : Pres m u -> Pres (TUnbox [] m) (TUnbox [] u).
Proof.
  intros F G d i n T M; pose proof (generation _ _ _ _ _ _ M) as [U [N E]].
  eapply typed_conv; [apply h_unbox; [eapply hastype_wfctx; exact M|apply F, N]|exact M|auto].
Qed.

Lemma parallel_pres m u : pstep m u -> Pres m u.
Proof.
  induction 1; try apply pres_id.
  - apply pres_bind; auto using pstep_conv.
  - apply pres_prod; auto using pstep_conv.
  - eapply pres_app; eauto using pstep_conv, h_app.
  - eapply pres_app; [exact IHpstep1|exact IHpstep2|auto using pstep_conv|].
    intros; eapply hastype_sub_idx; eauto using peel_typed.
  - auto using pres_lc.
  - intros G d i n T M; apply IHpstep; auto using lc_out.
  - auto using pres_unbox.
  - intros G d i n T M; apply IHpstep; auto using unbox_out.
Qed.
Theorem subject_reduction_pstep G d i n m T u :
  HasType G d i n m T -> pstep m u -> HasType G d i n u T.
Proof. intros M E; apply (parallel_pres _ _ E), M. Qed.
Theorem subject_reduction_msteps G d i n m T u :
  HasType G d i n m T -> msteps m u -> HasType G d i n u T.
Proof. intros M E; induction E; eauto using subject_reduction_pstep. Qed.

(** A convertible product at a larger scope can be exposed by reduction
    in the original scope. This matters when folding two matching seals. *)
Lemma expose_product G d i n m T a b :
  HasType G d i n m T -> Conv T (prod1 a b) ->
  exists x y, HasType G d i n m (prod1 x y) /\ Conv x a /\ Conv y b.
Proof.
  intros M C; destruct (conv_join _ _ C) as [z [_ [R S]]].
  destruct (conv_wf _ _ C) as [W V]; apply wf_prod1 in V as [A B].
  destruct (msteps_pi_inv _ _ _ A B S) as [x [y [-> _]]].
  assert (E : Conv T (prod1 x y)) by (eapply rt_rst; eauto using pstep_preserves).
  exists x,y; split.
  - destruct (type_validity _ _ _ _ _ _ M); eauto using ty_conv, subject_reduction_msteps.
  - apply pi_injective; eauto using conv_sym, conv_trans.
Qed.
Definition Applies m := forall G d i n p a b, tm_len m > 0 ->
  HasType G d i n m (prod1 a b) -> HasType G d i n p a ->
  HasType G d i n (apply_at m p) (sub_idx p 0 b).

Lemma fold_payload G d i n m p U V a b q :
  Applies m -> tm_len m > 0 ->
  HasType G d i n m U -> Conv U (prod1 a b) ->
  HasType G d i n p V -> Conv V a -> Conv q p ->
  exists T, HasType G d i n (apply_at m p) T /\ Conv T (sub_idx q 0 b).
Proof.
  intros F L M E P C Q.
  destruct (expose_product _ _ _ _ _ _ _ _ M E) as [x [y [N [X Y]]]].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [r [s [A B]]].
  exists (sub_idx p 0 y); split.
  - eapply F; [exact L|exact N|]; eauto using ty_conv, conv_trans, conv_sym.
  - apply conv_sub_idx; auto using conv_sym.
Qed.

Lemma apply_bind a m p : apply_at (bind a m) p = sub_idx p 0 m.
Proof. destruct m; simpl; fold_all; reflexivity. Qed.
Lemma applies_bind a m : Applies (bind a m).
Proof.
  intros G d i n p x b L M P; rewrite apply_bind.
  eapply hastype_sub_idx; [exact P|eapply bind_elim; exact M].
Qed.
Lemma applies_lc m : Applies m -> Applies (TLc [] m).
Proof.
  intros F G d i n p a b L M P; cbn [apply_at]; destruct p;
    try solve [eapply F; [exact L|apply lc_out, M|exact P]].
  destruct phi; [|eapply F; [exact L|apply lc_out, M|exact P]].
  pose proof (generation _ _ _ _ _ _ M) as [U [N E]].
  pose proof (generation _ _ _ _ _ _ P) as [V [R C]].
  destruct (term_scope _ _ _ _ _ _ R) as [W [K _]].
  destruct (fold_payload _ _ _ _ _ _ _ _ _ _ _ F L N E R C (conv_lc_out _ W K))
    as [T [Z Dv]].
  eapply typed_conv; [apply h_lc; [eapply hastype_wfctx; exact M|exact Z]|exact (h_app _ _ _ _ _ _ _ _ M P)|auto].
Qed.
Lemma applies_unbox m : Applies m -> Applies (TUnbox [] m).
Proof.
  intros F G d i n p a b L M P; cbn [apply_at]; destruct p;
    try solve [eapply F; [exact L|apply unbox_out, M|exact P]].
  destruct phi; [|eapply F; [exact L|apply unbox_out, M|exact P]].
  pose proof (generation _ _ _ _ _ _ M) as [U [N E]].
  pose proof (generation _ _ _ _ _ _ P) as [V [R C]].
  destruct (term_scope _ _ _ _ _ _ R) as [W [K _]].
  destruct (fold_payload _ _ _ _ _ _ _ _ _ _ _ F L N E R C
    (conv_unbox_out _ W K (hastype_emp_pfree _ _ _ _ _ R))) as [T [Z Dv]].
  eapply typed_conv; [apply h_unbox; [eapply hastype_wfctx; exact M|exact Z]|exact (h_app _ _ _ _ _ _ _ _ M P)|auto].
Qed.
Lemma applies_all u : Applies u.
Proof.
  induction u; destruct phi as [|hd q];
    try solve [intros g e j r v s z L; inversion L].
  - exact (applies_bind hd (TBVar q y)).
  - exact (applies_bind hd (TFVar q x)).
  - exact (applies_bind hd (TApp q u1 u2)).
  - exact (applies_bind hd (TSort q l)).
  - exact (applies_bind hd (TPi q u1 psi u2)).
  - apply applies_lc; auto.
  - exact (applies_bind hd (TLc q u)).
  - apply applies_unbox; auto.
  - exact (applies_bind hd (TUnbox q u)).
Qed.
Theorem hastype_apply_at G d i n m p a b : tm_len m > 0 ->
  HasType G d i n m (pi_act [a] b) -> HasType G d i n p a ->
  HasType G d i n (apply_at m p) (sub_idx p 0 b).
Proof. exact (applies_all m G d i n p a b). Qed.
Lemma single_pres m u : step m u -> Pres m u.
Proof.
  induction 1.
  - eapply pres_app; [apply pres_id|apply pres_id|apply conv_refl|].
    intros; eauto using hastype_apply_at.
  - intros G d i n T M; auto using lc_out.
  - intros G d i n T M; auto using unbox_out.
  - apply pres_bind; eauto using pres_id, step_conv.
  - apply pres_bind; auto using pres_id, conv_refl.
  - apply pres_prod; eauto using pres_id, step_conv.
  - apply pres_prod; auto using pres_id, conv_refl.
  - eapply pres_app; [exact IHstep|apply pres_id|apply conv_refl|eauto using h_app].
  - eapply pres_app; [apply pres_id|exact IHstep|eauto using step_conv|eauto using h_app].
  - auto using pres_lc.
  - auto using pres_unbox.
Qed.
Theorem subject_reduction_step G d i n m T u :
  HasType G d i n m T -> step m u -> HasType G d i n u T.
Proof. intros M E; apply (single_pres _ _ E), M. Qed.

(** Opening only replaces a variable by a variable. In particular it
    reflects parallel reduction, including the original-redex test. *)
Definition opening i k := sub_idx (TFVar [] i) k.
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

Definition Preimage i k t h :=
  match h with
  | Atom => True
  | Binder a b => exists x y, t = bind x y /\ opening i k x = a /\ opening i (S k) y = b
  | Product a b => exists x y, t = prod1 x y /\ opening i k x = a /\ opening i (S k) y = b
  | Application a b => exists x y, t = TApp [] x y /\ opening i k x = a /\ opening i k y = b
  | LocalSeal a => t = TLc [] a /\ wf_raw a
  | TotalSeal a => t = TUnbox [] a /\ wf_raw a
  end.
Lemma opening_view i k t : wf_raw t -> Preimage i k t (view (opening i k t)).
Proof.
  intros W; generalize (pstep_refl _ W); generalize t at 2; intros u R; destruct R;
    rewrite ?opening_bind, ?opening_prod, ?view_bind, ?view_prod;
    try solve [simpl; eauto using pstep_source].
  unfold opening; simpl; destruct (y <? k), (y =? k); exact I.
Qed.
Lemma opening_peel i k t : wf_raw t ->
  peel1 (opening i k t) = option_map (opening i (S k)) (peel1 t).
Proof.
  intros W; destruct (peel1 t) eqn:E.
  - unfold opening; rewrite !sub_idx_eq_subst_idx, (peel_subst _ _ _ W E).
    simpl; f_equal; rewrite sub_idx_eq_subst_idx; apply subst_idx_ext, up_sub_single_sub.
  - clear W; induction t; destruct phi; simpl in E; try discriminate;
      try reflexivity; try exact E.
    unfold opening; simpl; destruct (y <? k), (y =? k); reflexivity.
    unfold opening; simpl; unfold mk_pi; destruct (sub_idx _ (S _) t2); try reflexivity; destruct phi; reflexivity.
Qed.

Lemma lift_parallel i m u : pstep m u -> forall t k, wf_raw t -> opening i k t = m ->
  exists v, pstep t v /\ opening i k v = u.
Proof.
  induction 1; intros t k W E; try solve [exists t; auto using pstep_refl].
  all: pose proof (opening_view i k t W) as V; rewrite E, ?view_bind, ?view_prod in V.
  - destruct V as [x [y [-> [X Y]]]]; apply wf_bind in W as [A B].
    destruct (IHpstep1 _ _ A X) as [r [R <-]], (IHpstep2 _ _ B Y) as [s [S' <-]].
    exists (bind r s); rewrite opening_bind; auto using ps_bind.
  - destruct V as [x [y [-> [X Y]]]]; apply wf_prod1 in W as [A B].
    destruct (IHpstep1 _ _ A X) as [r [R <-]], (IHpstep2 _ _ B Y) as [s [S' <-]].
    exists (prod1 r s); rewrite opening_prod; auto using ps_pi.
  - destruct V as [x [y [-> [X Y]]]]; apply wf_app in W as [A B].
    destruct (IHpstep1 _ _ A X) as [r [R <-]], (IHpstep2 _ _ B Y) as [s [S' <-]].
    exists (TApp [] r s); auto using ps_app.
  - destruct V as [x [y [-> [X Y]]]]; apply wf_app in W as [A B].
    destruct (IHpstep1 _ _ A X) as [r [R <-]], (IHpstep2 _ _ B Y) as [s [S' <-]].
    rewrite <- X, opening_peel in H1 by auto.
    rewrite opening_peel in H2 by eauto using pstep_wf_raw.
    destruct (peel1 r) eqn:Q; [|discriminate]; injection H2 as <-.
    exists (sub_idx s 0 t); rewrite opening_sub; split; [|reflexivity].
    eapply ps_beta; [exact R|exact S'|intros J; rewrite J in H1; contradiction|exact Q].
  - destruct V as [-> _]; exists (TLc [] l'); auto using ps_lc.
  - destruct V as [-> _]; exists l'; split; [auto using ps_lc_out|].
    eauto using opening_closed, pstep_wf_raw, pstep_lc_at.
  - destruct V as [-> _]; exists (TUnbox [] c'); auto using ps_unbox.
  - destruct V as [-> _]; exists c'; split; [auto using ps_unbox_out|].
    eauto using opening_closed, pstep_wf_raw, pstep_lc_at.
Qed.
Lemma lift_steps i k t u : wf_raw t -> msteps (opening i k t) u ->
  exists v, msteps t v /\ opening i k v = u.
Proof.
  intros W R; remember (opening i k t) as x; revert t W Heqx; induction R; intros t W E.
  - exists t; split; [constructor|auto].
  - destruct (lift_parallel _ _ _ H _ _ W (eq_sym E)) as [v [P F]].
    destruct (IHR _ (pstep_wf_raw _ _ P) (eq_sym F)) as [w [Q K]].
    exists w; split; [eapply rt_cons; eauto|exact K].
Qed.

Lemma below_absent i t : lvl_below i t -> fvar_not_in i t.
Proof.
  revert t; refine (tm_ind_mut
    (fun t => lvl_below i t -> fvar_not_in i t)
    (fun ts => lvl_below_tele i ts -> fvar_not_in_tele i ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try tauto.
  split; [tauto|intros ->; apply (d_lt_irrefl i); tauto].
Qed.
Lemma close_typed_image G d i r m T k : HasType G d i r m T -> r <= S k ->
  close_at i k (opening i k m) = m.
Proof.
  intros M L; destruct (term_scope _ _ _ _ _ _ M) as [[N _] [C V]].
  apply close_open_id_gen; eauto using lc_at_mono, below_absent.
Qed.

Lemma reflect_conv G d i r k x y A B : r <= S k ->
  HasType G d i r x A -> HasType G d i r y B ->
  Conv (opening i k x) (opening i k y) -> Conv x y.
Proof.
  intros L X Y C; destruct (conv_join _ _ C) as [z [_ [P Q]]].
  pose proof (hastype_wf_raw _ _ _ _ _ _ X) as U.
  pose proof (hastype_wf_raw _ _ _ _ _ _ Y) as V.
  destruct (lift_steps _ _ _ _ U P) as [u [R E]], (lift_steps _ _ _ _ V Q) as [v [S' F]].
  pose proof (subject_reduction_msteps _ _ _ _ _ _ _ X R) as M.
  pose proof (subject_reduction_msteps _ _ _ _ _ _ _ Y S') as N.
  pose proof (close_typed_image _ _ _ _ _ _ _ M L) as K.
  rewrite E, <- F, (close_typed_image _ _ _ _ _ _ _ N L) in K; subst.
  eapply conv_trans; [|apply conv_sym]; eapply rt_rst; eauto using pstep_preserves.
Qed.

Lemma opened_product G d i r k m U a b :
  HasType G d i r m U -> Conv (opening i k U) (prod1 a b) ->
  exists x y, HasType G d i r m (prod1 x y) /\
    Conv (opening i k x) a /\ Conv (opening i (S k) y) b.
Proof.
  intros M C; destruct (conv_join _ _ C) as [z [_ [R S']]].
  destruct (conv_wf _ _ C) as [_ V]; apply wf_prod1 in V as [A B].
  destruct (msteps_pi_inv _ _ _ A B S') as [x [y [-> _]]].
  destruct (type_scope _ _ _ _ _ _ M) as [W _].
  destruct (lift_steps _ _ _ _ W R) as [t [P E]].
  assert (T : HasType G d i r m t).
  { destruct (type_validity _ _ _ _ _ _ M); eapply ty_conv; [exact M| |eapply subject_reduction_msteps; eauto].
    eapply rt_rst; eauto using pstep_preserves. }
  pose proof (opening_view i k _ (proj1 (type_scope _ _ _ _ _ _ T))) as H.
  change (opening i k t = prod1 x y) in E.
  rewrite E, view_prod in H; destruct H as [v [w [-> [<- <-]]]]; exists v,w; split; auto.
  apply pi_injective, conv_sym; eapply rt_rst; eauto using pstep_preserves. apply wf_prod1; auto.
Qed.

Definition Pull G d i r k m T := exists u U,
  HasType G d i r u U /\ opening i k u = m /\ Conv (opening i k U) T.

Lemma pull_sort G d i r k m l : r <= S k -> Pull G d i r k m (TSort [] l) ->
  exists u, HasType G d i r u (TSort [] l) /\ opening i k u = m.
Proof.
  intros L [u [U [M [E C]]]]; exists u; split; auto.
  destruct (type_validity _ _ _ _ _ _ M) as [s V].
  pose proof (h_sort _ _ _ _ l (hastype_wfctx _ _ _ _ _ _ M)) as Srt.
  eapply ty_conv; [exact M| |exact Srt]; eapply reflect_conv; eauto.
Qed.

Lemma pull_app G d i r k m p a b : r <= S k ->
  Pull G d i r k m (prod1 a b) -> Pull G d i r k p a ->
  Pull G d i r k (TApp [] m p) (sub_idx p 0 b).
Proof.
  intros L [v [U [M [<- C]]]] [q [V [P [<- E]]]].
  destruct (opened_product _ _ _ _ _ _ _ _ _ M C) as [x [y [N [X Y]]]].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [l [s [A B]]].
  destruct (type_validity _ _ _ _ _ _ P) as [h W].
  assert (Q : HasType G d i r q x).
  { eapply ty_conv; [exact P| |exact A]; eapply reflect_conv; [exact L|exact W|exact A|].
    eauto using conv_trans, conv_sym. }
  exists (TApp [] v q), (sub_idx q 0 y); split; [eauto using h_app|].
  rewrite opening_sub; split; [reflexivity|].
  apply conv_sub_idx; [apply conv_refl, wf_raw_sub_idx; [apply (pstep_source _ _ (ps_fvar _))|eauto using hastype_wf_raw]|auto].
Qed.

(** In a local seal the fresh parameter must be absent. There the same
    induction runs with no extra slot, proving strengthening. *)
Definition Safe i (active : bool) t :=
  if active then no_fvar_in_lc_seal i t else lvl_below i t.
Lemma safe_bind i f a b : Safe i f (bind a b) <-> Safe i f a /\ Safe i f b.
Proof.
  destruct f; [destruct b; simpl; fold_all; rewrite ?no_fvar_in_lc_seal_tele_fold; tauto|apply bind_lvl].
Qed.
Lemma safe_prod i f a b : Safe i f (prod1 a b) <-> Safe i f a /\ Safe i f b.
Proof.
  destruct f; [|apply prod1_lvl].
  unfold Safe, prod1, pi_act, mk_pi; destruct b; simpl; fold_all;
    rewrite ?no_fvar_in_lc_seal_tele_fold; try tauto.
  destruct phi; simpl; fold_all; rewrite ?no_fvar_in_lc_seal_tele_fold; tauto.
Qed.
Record Bridge (i : D) (A : tm) (d e : ictx) (k r : nat) (f : bool) : Prop := {
  bridge_depth : r <= S k;
  bridge_slot : f = true -> lookup_idx e k = Some A;
  bridge_lookup : forall y T, lookup_idx d y = Some T ->
    exists U, lookup_idx e y = Some U /\ opening i k U = T
}.
Lemma bridge_up i A d e k r f u : Bridge i A d e k r f -> lc_at 0 A ->
  Bridge i A (opening i k u::d) (u::e) (S k) (S r) f.
Proof.
  intros [L K H] C; constructor; [lia| |].
  - intros F; simpl; rewrite K by auto; simpl; rewrite (lift_idx_lc_id _ 0) by auto; auto.
  - intros [|y] T E; simpl in *.
    + injection E as <-; exists (lift_idx 1 0 u); split; auto.
      unfold opening; symmetry; apply lift_idx_sub_idx_ge, Nat.le_0_l.
    + destruct (lookup_idx d y) eqn:Dv; [|discriminate]; injection E as <-.
      destruct (H _ _ Dv) as [U [J <-]]; rewrite J; exists (lift_idx 1 0 U); split; auto.
      unfold opening; symmetry; apply lift_idx_sub_idx_ge, Nat.le_0_l.
Qed.
Lemma pull_level G i d k x T A l e r f :
  HasType G [] i 0 A (TSort [] l) -> WfCtx G e i r -> Bridge i A d e k r f ->
  Safe i f (TFVar [] x) -> d_lt x (d_shift i 1) ->
  lookup_lvl (lctx_ext G i A) x = Some T -> Pull G e i r k (TFVar [] x) T.
Proof.
  intros V W B F L K; simpl in K; destruct (d_eqb x i) eqn:E.
  - apply d_eqb_spec in E; subst x; injection K as <-.
    assert (J : f = true).
    { destruct f; auto; simpl in F; exfalso; apply (d_lt_irrefl i); tauto. }
    exists (TBVar [] k), A; split; [apply h_bvar; auto; eapply bridge_slot; eauto|].
    destruct (term_scope _ _ _ _ _ _ V) as [R [C _]].
    rewrite (opening_closed _ _ _ R C); split; [|auto using conv_refl].
    unfold opening; simpl; now rewrite Nat.ltb_irrefl, Nat.eqb_refl.
  - destruct (level_entry _ _ _ _ W _ _ K) as [X [H [s U]]].
    destruct (term_scope _ _ _ _ _ _ U) as [R [C _]].
    exists (TFVar [] x),T; rewrite (opening_closed _ _ _ R C); auto using h_fvar, conv_refl.
Qed.

Lemma pull_typing H d j k m T : HasType H d j k m T ->
  forall G i A l e r f, H = lctx_ext G i A -> j = d_shift i 1 ->
  HasType G [] i 0 A (TSort [] l) -> WfCtx G e i r ->
  Bridge i A d e k r f -> Safe i f m -> Pull G e i r k m T.
Proof.
  induction 1; intros F z Z h e r f EH EJ V W K J; subst.
  - destruct (bridge_lookup _ _ _ _ _ _ _ K _ _ H0) as [U [R Q]].
    exists (TBVar [] y), U; split; [auto using h_bvar|]; rewrite Q; split.
    + unfold opening; simpl; apply lookup_bound in H0; rewrite (wfctx_length _ _ _ _ H) in H0.
      now rewrite (proj2 (Nat.ltb_lt _ _) H0).
    + apply conv_refl, (index_scope _ _ _ _ H _ _ H0).
  - eauto using pull_level.
  - exists (TSort [] l), (TSort [] (S l)); split; [auto using h_sort|].
    split; [reflexivity|apply pstep_conv, ps_sort].
  - apply safe_bind in J as [Ja Jb]; pose proof (bridge_depth _ _ _ _ _ _ _ K) as L.
    destruct (pull_sort _ _ _ _ _ _ _ L (IHHasType1 _ _ _ _ _ _ _ eq_refl eq_refl V W K Ja))
      as [x [X <-]].
    pose proof (bridge_up _ _ _ _ _ _ _ x K (proj1 (hastype_lc_lvl _ _ _ _ _ _ V))) as Dv.
    destruct (IHHasType2 _ _ _ _ _ _ _ eq_refl eq_refl V (extend _ _ _ _ _ _ X) Dv Jb)
      as [y [Y [N [<- C]]]].
    exists (bind x y), (prod1 x Y); rewrite opening_bind, opening_prod.
    split; [eauto using h_bind|split; [reflexivity|apply conv_prod; eauto using typed_raw]].
  - apply safe_prod in J as [Ja Jb]; pose proof (bridge_depth _ _ _ _ _ _ _ K) as L.
    destruct (pull_sort _ _ _ _ _ _ _ L (IHHasType1 _ _ _ _ _ _ _ eq_refl eq_refl V W K Ja))
      as [x [X <-]].
    pose proof (bridge_up _ _ _ _ _ _ _ x K (proj1 (hastype_lc_lvl _ _ _ _ _ _ V))) as Dv.
    destruct (pull_sort _ _ _ _ _ _ _ (bridge_depth _ _ _ _ _ _ _ Dv)
      (IHHasType2 _ _ _ _ _ _ _ eq_refl eq_refl V (extend _ _ _ _ _ _ X) Dv Jb))
      as [y [Y <-]].
    exists (prod1 x y), (TSort [] (Nat.max l s)); rewrite opening_prod.
    split; [eauto using h_prod|split; [reflexivity|apply pstep_conv, ps_sort]].
  - assert (P : Safe z f m /\ Safe z f p) by (destruct f; simpl in *; tauto).
    eapply pull_app; [exact (bridge_depth _ _ _ _ _ _ _ K)|apply (IHHasType1 F z Z h e r f)|
      apply (IHHasType2 F z Z h e r f)]; tauto.
  - assert (S0 : Safe z false m).
    { destruct f; simpl in J; [eapply lvl_below_fresh; [apply (hastype_lc_lvl _ _ _ _ _ _ H0)|tauto]|tauto]. }
    assert (K0 : Bridge z Z [] [] 0 0 false) by (constructor; intros; try discriminate; lia).
    destruct (IHHasType _ _ _ _ _ _ _ eq_refl eq_refl V (wfctx_base _ _ _ _ W) K0 S0)
      as [x [U [N [Q C]]]].
    destruct (term_scope _ _ _ _ _ _ N) as [R [L _]].
    destruct (type_scope _ _ _ _ _ _ N) as [Y B].
    rewrite (opening_closed _ _ _ R L) in Q; subst m.
    rewrite (opening_closed _ _ _ Y B) in C.
    exists (TLc [] x), U; rewrite (opening_closed _ _ _ Y B); auto using h_lc.
  - destruct (type_scope _ _ _ _ _ _ H0) as [Y B].
    exists (TUnbox [] m), T; rewrite (opening_closed _ _ _ Y B); auto using h_unbox, conv_refl.
  - destruct (IHHasType1 _ _ _ _ _ _ _ eq_refl eq_refl V W K J) as [x [U [N [Q C]]]].
    exists x,U; eauto using conv_trans.
Qed.

Lemma extension_type H d j n : WfCtx H d j n -> forall G i A,
  H = lctx_ext G i A -> exists l, HasType G [] i 0 A (TSort [] l).
Proof.
  induction 1; intros F z T E; try discriminate; eauto.
  injection E as <- <- <-; eauto.
Qed.
Theorem hastype_open G i A R B l :
  HasType G [A] i 1 R B -> HasType G [] i 0 A (TSort [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 (open_at i R) (open_at i B).
Proof.
  intros M V; assert (W := c_lvl _ _ _ _ (hastype_wfctx _ _ _ _ _ _ V) V).
  eapply hastype_sub_idx with (a:=A).
  - apply h_fvar; auto; [unfold d_lt; rewrite d_diff_shift; reflexivity|].
    simpl; rewrite (proj2 (d_eqb_spec i i) eq_refl); reflexivity.
  - eauto using transport_lvl, incl_ext.
Qed.
Theorem hastype_close G i A Q B :
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B ->
  no_fvar_in_lc_seal i Q -> no_fvar_in_lc_seal i B ->
  HasType G [A] i 1 (close_at i 0 Q) (close_at i 0 B).
Proof.
  intros M J K; destruct (extension_type _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) G i A eq_refl)
    as [l V].
  pose proof (extend _ _ _ _ _ _ V) as W.
  assert (D1 : Bridge i A [] [A] 0 1 true).
  { constructor; intros; try discriminate; [auto|].
    simpl; rewrite (lift_idx_lc_id A 0) by (try reflexivity; apply (hastype_lc_lvl _ _ _ _ _ _ V)); auto. }
  destruct (pull_typing _ _ _ _ _ _ M _ _ _ _ _ _ _ eq_refl eq_refl V W D1 J)
    as [u [U [N [<- C]]]].
  destruct (type_validity _ _ _ _ _ _ M) as [s T].
  destruct (pull_sort _ _ _ _ _ _ _ (bridge_depth _ _ _ _ _ _ _ D1)
    (pull_typing _ _ _ _ _ _ T _ _ _ _ _ _ _ eq_refl eq_refl V W D1 K)) as [v [P <-]].
  rewrite (close_typed_image _ _ _ _ _ _ _ N (le_n _)), (close_typed_image _ _ _ _ _ _ _ P (le_n _)).
  destruct (type_validity _ _ _ _ _ _ N) as [h L].
  eapply ty_conv; [exact N| |exact P]; eapply reflect_conv; [exact (le_n _)|exact L|exact P|exact C].
Qed.

Lemma opening_safe i k t : wf_raw t -> lvl_below i t -> Safe i true (opening i k t).
Proof.
  intros W; revert k; generalize (pstep_refl _ W); generalize t at 2; clear W.
  intros u R; induction R; intros k L.
  - unfold opening; simpl; destruct (y <? k), (y =? k); exact I.
  - exact I.
  - exact I.
  - rewrite opening_bind, safe_bind; apply bind_lvl in L; intuition.
  - rewrite opening_prod, safe_prod; apply prod1_lvl in L; intuition.
  - simpl in L; split; [exact I|split; [apply IHR1|apply IHR2]; tauto].
  - simpl in L; split; [exact I|split; [apply IHR1|apply IHR2]; tauto].
  - split; [exact I|apply fvar_not_in_false, below_absent; apply L].
  - split; [exact I|apply fvar_not_in_false, below_absent; apply L].
  - exact I.
  - exact I.
Qed.

Theorem open_close_typing G i A Q B :
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B ->
  no_fvar_in_lc_seal i Q -> no_fvar_in_lc_seal i B ->
  HasType G [A] i 1 (close_at i 0 Q) (close_at i 0 B) /\
  open_at i (close_at i 0 Q) = Q /\ open_at i (close_at i 0 B) = B.
Proof.
  intros M J K; destruct (term_scope _ _ _ _ _ _ M) as [[N _] [L _]].
  destruct (type_scope _ _ _ _ _ _ M) as [[R _] C].
  eauto 7 using hastype_close, open_close_id.
Qed.
Theorem close_open_typing G i A R B l :
  HasType G [A] i 1 R B -> HasType G [] i 0 A (TSort [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 (open_at i R) (open_at i B) /\
  close_at i 0 (open_at i R) = R /\ close_at i 0 (open_at i B) = B.
Proof.
  intros M V; split; [eauto using hastype_open|].
  destruct (type_validity _ _ _ _ _ _ M) as [s T].
  destruct (term_scope _ _ _ _ _ _ M) as [[N _] [L F]].
  destruct (term_scope _ _ _ _ _ _ T) as [[U _] [C J]].
  split; apply close_open_id; auto using below_absent.
Qed.

(** The graph of opening on typed pairs, with the inverse graph on
    precisely the fragment that can be closed without exposing a seal. *)
Theorem typing_isomorphism G i A l R U Q B :
  HasType G [] i 0 A (TSort [] l) ->
  (HasType G [A] i 1 R U /\ open_at i R = Q /\ open_at i U = B <->
   HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B /\
   no_fvar_in_lc_seal i Q /\ no_fvar_in_lc_seal i B /\
   close_at i 0 Q = R /\ close_at i 0 B = U).
Proof.
  intros V; split.
  - intros [M [<- <-]]; destruct (close_open_typing _ _ _ _ _ _ M V) as [N E].
    destruct (type_validity _ _ _ _ _ _ M) as [s T].
    destruct (term_scope _ _ _ _ _ _ M) as [W [_ L]].
    destruct (term_scope _ _ _ _ _ _ T) as [W' [_ L']].
    exact (conj N (conj (opening_safe _ 0 _ W L) (conj (opening_safe _ 0 _ W' L') E))).
  - intros [M [J [K [<- <-]]]]; exact (open_close_typing _ _ _ _ _ M J K).
Qed.

(** Parallel level substitution. Images live at depth zero, so they
    need no adjustment when the local context grows. *)
Definition LevelSub G F j rho :=
  (forall x, wf_raw (rho x)) /\ (forall x, lc_at 0 (rho x)) /\
  forall x T, lookup_lvl G x = Some T -> HasType F [] j 0 (rho x) (subst_lvl_par rho T).
Lemma lookup_map d y T rho : (forall x, lc_at 0 (rho x)) ->
  lookup_idx d y = Some T ->
  lookup_idx (map (subst_lvl_par rho) d) y = Some (subst_lvl_par rho T).
Proof.
  intros C; revert T y; induction d; intros T [|y] E; simpl in *; try discriminate.
  - injection E as <-; rewrite !lift_one, subst_lvl_par_ren_idx_comm by auto; auto.
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as <-; rewrite (IHd _ _ K); simpl.
    rewrite !lift_one, subst_lvl_par_ren_idx_comm by auto; auto.
Qed.
Lemma par_prod rho a b : subst_lvl_par rho (prod1 a b) =
  prod1 (subst_lvl_par rho a) (subst_lvl_par rho b).
Proof. unfold prod1, pi_act; rewrite subst_lvl_par_mk_pi; reflexivity. Qed.
Lemma par_bind rho a b : subst_lvl_par rho (bind a b) =
  bind (subst_lvl_par rho a) (subst_lvl_par rho b).
Proof. unfold bind; rewrite subst_lvl_par_tconcat; reflexivity. Qed.

Lemma level_action G d i n m T : HasType G d i n m T ->
  forall F j rho, LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n ->
  HasType F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho m) (subst_lvl_par rho T).
Proof.
  induction 1; intros F j rho R W; pose proof R as [V [C K]].
  - apply h_bvar; auto using lookup_map.
  - simpl; rewrite tconcat_nil; auto using weaken_closed.
  - apply h_sort; auto.
  - rewrite par_bind, par_prod.
    specialize (IHHasType1 _ _ _ R W).
    eapply h_bind; [exact IHHasType1|apply IHHasType2; [exact R|eauto using extend]].
  - rewrite par_prod.
    specialize (IHHasType1 _ _ _ R W).
    eapply h_prod; [exact IHHasType1|apply IHHasType2; [exact R|eauto using extend]].
  - specialize (IHHasType1 _ _ _ R W); rewrite par_prod in IHHasType1.
    rewrite subst_lvl_par_sub_idx0 by (auto; intros; apply V).
    eapply h_app; [exact IHHasType1|apply IHHasType2; auto].
  - apply h_lc; auto; apply IHHasType; [exact R|eauto using wfctx_base].
  - destruct (type_validity _ _ _ _ _ _ H0) as [s U].
    rewrite (subst_lvl_par_pfree_id T rho) by
      (try apply (type_scope _ _ _ _ _ _ H0); eauto using hastype_emp_pfree).
    apply h_unbox; auto.
  - eapply ty_conv; [apply IHHasType1|apply (conv_map (subst_lvl_par rho))|apply IHHasType2]; auto.
    intros; apply pstep_subst_lvl_par; auto using pstep_refl.
Qed.
Lemma level_ctx G d i n : WfCtx G d i n -> forall F j rho,
  WfCtx F [] j 0 -> LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n.
Proof.
  induction 1; intros; auto.
  simpl; exact (extend _ _ _ _ _ _ (level_action _ _ _ _ _ _ H0 _ _ _ H2 (IHWfCtx _ _ _ H1 H2))).
Qed.
Theorem Typing_subst_lvl_par G d i n m T F j rho :
  HasType G d i n m T -> WfCtx F [] j 0 -> LevelSub G F j rho ->
  HasType F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho m) (subst_lvl_par rho T).
Proof. eauto 6 using level_action, level_ctx, hastype_wfctx. Qed.

Lemma shifted_lookup G x A k : lookup_lvl G x = Some A ->
  lookup_lvl (lctx_shift k G) (d_shift x k) = Some (shift_lvl k A).
Proof.
  induction G as [|[y B] G IH]; simpl; [discriminate|].
  unfold d_eqb; rewrite d_diff_shift_both; destruct (Z.eqb _ _); [congruence|auto].
Qed.
Lemma shift_action G d i n m T k :
  HasType G d i n m T -> WfCtx (lctx_shift k G) [] (d_shift i k) 0 ->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof.
  intros M W; pose proof (hastype_wfctx _ _ _ _ _ _ M) as H.
  set (rho := fun x => TFVar [] (d_shift x k)).
  assert (R : LevelSub G (lctx_shift k G) (d_shift i k) rho).
  { split; [intro; apply (pstep_source _ _ (ps_fvar _))|split; [intro; exact I|]].
    intros x A E; destruct (level_entry _ _ _ _ H _ _ E) as [L [? [? U]]].
    unfold rho; rewrite <- shift_lvl_eq_subst_lvl_par by apply (hastype_wf_raw _ _ _ _ _ _ U).
    apply h_fvar; auto using shifted_lookup; now apply d_lt_shift_iff. }
  assert (K : map (shift_lvl k) d = map (subst_lvl_par rho) d).
  { clear M W R; induction H; simpl; auto.
    rewrite IHWfCtx, shift_lvl_eq_subst_lvl_par by apply (hastype_wf_raw _ _ _ _ _ _ H0); reflexivity. }
  rewrite K, (shift_lvl_eq_subst_lvl_par k m), (shift_lvl_eq_subst_lvl_par k T).
  - exact (Typing_subst_lvl_par _ _ _ _ _ _ _ _ _ M W R).
  - apply (type_scope _ _ _ _ _ _ M).
  - apply (hastype_wf_raw _ _ _ _ _ _ M).
Qed.
Lemma shift_base G d i n k : WfCtx G d i n ->
  WfCtx (lctx_shift k G) [] (d_shift i k) 0.
Proof.
  induction 1; [apply c_emp| | |auto].
  - rewrite d_shift_add, Z.add_comm, <- d_shift_add; apply c_pad; auto.
  - rewrite d_shift_add, Z.add_comm, <- d_shift_add; exact (c_lvl _ _ _ _ IHWfCtx (shift_action _ _ _ _ _ _ k H0 IHWfCtx)).
Qed.
Theorem hastype_shift_lvl G d i n m T k :
  HasType G d i n m T ->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof. eauto using shift_action, shift_base, hastype_wfctx. Qed.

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
Theorem hastype_shift_iff G d i n m T k :
  HasType G d i n m T <->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof.
  split; [apply hastype_shift_lvl|intros M].
  pose proof (hastype_shift_lvl _ _ _ _ _ _ (-k) M) as N.
  now rewrite lctx_shift_cancel, ictx_shift_cancel, d_shift_add, !shift_lvl_add,
    Z.add_opp_diag_r, d_shift_zero, !shift_lvl_zero in N.
Qed.

Lemma par_below i rho t : (forall x, d_lt x i -> rho x = TFVar [] x) ->
  wf_raw t -> lvl_below i t -> subst_lvl_par rho t = t.
Proof.
  intros F W; generalize (pstep_refl _ W); generalize t at 2; clear W.
  intros u R; induction R; rewrite ?bind_lvl, ?prod1_lvl, ?par_bind, ?par_prod;
    simpl; intros L; try reflexivity; try (f_equal; tauto).
  now rewrite F, tconcat_nil by tauto.
Qed.
Lemma trunc_after G d i n : WfCtx G d i n ->
  forall j, d_le i j -> lctx_trunc j G = G.
Proof.
  induction 1; intros j L; auto.
  - apply IHWfCtx; unfold d_le in *; rewrite d_diff_shift_right in L; lia.
  - assert (K : d_lt i j) by (unfold d_le in L; rewrite d_diff_shift_right in L; unfold d_lt; lia).
    simpl; rewrite (proj2 (d_ltb_spec _ _) K), IHWfCtx by auto using d_lt_le_incl; reflexivity.
Qed.
Lemma single_lvl_before p i x : d_lt x i -> single_lvl_sub p i x = TFVar [] x.
Proof. intros L; unfold single_lvl_sub; now rewrite (proj2 (d_ltb_spec _ _) L). Qed.
Lemma sub_at_end G i a p : WfCtx G [] i 0 -> HasType G [] i 0 p a ->
  LevelSub (lctx_ext G i a) G i (single_lvl_sub p i).
Proof.
  intros W P; destruct (term_scope _ _ _ _ _ _ P) as [R [C _]].
  pose (F := single_lvl_before p i).
  split; [|split].
  - intros x; unfold single_lvl_sub; destruct (d_ltb x i), (d_eqb x i);
      auto; apply (pstep_source _ _ (ps_fvar _)).
  - intros x; unfold single_lvl_sub; destruct (d_ltb x i), (d_eqb x i); auto; exact I.
  - intros x T E; simpl in E; destruct (d_eqb x i) eqn:K.
    + apply d_eqb_spec in K; subst; injection E as <-.
      destruct (type_validity _ _ _ _ _ _ P) as [? M].
      destruct (term_scope _ _ _ _ _ _ M) as [V [_ L]].
      rewrite (par_below _ _ _ F V L); unfold single_lvl_sub.
      rewrite (proj2 (d_eqb_spec _ _) eq_refl).
      destruct (d_ltb i i) eqn:Q; auto; apply d_ltb_spec in Q; now apply d_lt_irrefl in Q.
    + destruct (level_entry _ _ _ _ W _ _ E) as [L [H [s V]]].
      destruct (term_scope _ _ _ _ _ _ V) as [U [_ J]].
      rewrite F by auto; rewrite (par_below _ _ _ F U) by eauto using lvl_below_mono, d_lt_le_incl.
      auto using h_fvar.
Qed.
Lemma sub_environment G d i n : WfCtx G d i n -> forall x a p,
  lookup_lvl G x = Some a -> HasType (lctx_trunc x G) [] x 0 p a ->
  WfCtx (lctx_sub_lvl p x G) [] (d_shift i (-1)) 0 /\
  LevelSub G (lctx_sub_lvl p x G) (d_shift i (-1)) (single_lvl_sub p x).
Proof.
  induction 1; intros x T p E P; [discriminate| | |eauto].
  - destruct (IHWfCtx _ _ _ E P) as [W [R [C M]]].
    rewrite d_shift_add, Z.add_comm, <- d_shift_add.
    split; [auto using c_pad|split; [auto|split; [auto|]]].
    intros y U K; eapply hastype_weaken_lvl; [exact (M _ _ K)|auto using c_pad| |auto].
    unfold d_le; rewrite d_diff_shift; lia.
  - simpl in E,P |- *; destruct (d_eqb x i) eqn:Q.
    + apply d_eqb_spec in Q; subst; injection E as <-.
      rewrite (proj2 (d_eqb_spec i i) eq_refl), d_shift_add, d_shift_zero.
      destruct (d_ltb i i) eqn:L; [apply d_ltb_spec in L; now apply d_lt_irrefl in L|].
      rewrite (trunc_after _ _ _ _ H _ (d_le_refl i)) in P; auto using sub_at_end.
    + destruct (level_entry _ _ _ _ H _ _ E) as [L _].
      assert (J : d_ltb i x = false).
      { destruct (d_ltb i x) eqn:K; auto; apply d_ltb_spec in K.
        exfalso; exact (d_lt_not_le _ _ L (d_lt_le_incl _ _ K)). }
      assert (K : d_eqb i x = false).
      { destruct (d_eqb i x) eqn:F; auto; apply d_eqb_spec in F; subst; now apply d_lt_irrefl in L. }
      rewrite J in P; rewrite J,K, d_shift_add, Z.add_comm, <- d_shift_add.
      destruct (IHWfCtx _ _ _ E P) as [W M].
      pose proof (Typing_subst_lvl_par _ _ _ _ _ _ _ _ _ H0 W M) as V.
      rewrite sub_lvl_eq_subst_lvl_par.
      pose proof (c_lvl _ _ _ l W V) as W'.
      destruct M as [R [C M]]; split; [exact W'|split; [auto|split; [auto|]]].
      intros y U B; simpl in B; destruct (d_eqb y i) eqn:Y.
      * apply d_eqb_spec in Y; subst; injection B as <-.
        unfold single_lvl_sub at 2; rewrite J,K; apply h_fvar; [exact W'| |].
        -- unfold d_lt; rewrite d_diff_shift; reflexivity.
        -- simpl; rewrite (proj2 (d_eqb_spec _ _) eq_refl); auto.
      * eapply transport_lvl; [exact (M _ _ B)|exact W'|apply incl_ext].
Qed.

Theorem hastype_sub_lvl G d i n m T p x a :
  HasType G d i n m T -> d_lt x i -> lookup_lvl G x = Some a ->
  HasType (lctx_trunc x G) [] x 0 p a ->
  HasType (lctx_sub_lvl p x G) (map (sub_lvl p x) d) (d_shift i (-1)) n
    (sub_lvl p x m) (sub_lvl p x T).
Proof.
  intros M L K P; destruct (sub_environment _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) _ _ _ K P)
    as [W R].
  assert (E : map (sub_lvl p x) d = map (subst_lvl_par (single_lvl_sub p x)) d).
  { apply map_ext; auto using sub_lvl_eq_subst_lvl_par. }
  rewrite E, !sub_lvl_eq_subst_lvl_par; eauto using Typing_subst_lvl_par.
Qed.

(** Telescope rules and arbitrary cutoffs. *)
Lemma tele_ctx G d i n phi l : WfTele G d i n phi l ->
  WfCtx G (tele_ext d phi) i (n + length phi).
Proof.
  induction 1; simpl; [now rewrite Nat.add_0_r|now rewrite Nat.add_succ_r].
Qed.
Lemma tele_base G d i n phi l : WfTele G d i n phi l -> WfCtx G d i n.
Proof. inversion 1; eauto using hastype_wfctx. Qed.
Lemma tele_drop G d i n phi : WfCtx G (tele_ext d phi) i (n + length phi) -> WfCtx G d i n.
Proof.
  revert d n; induction phi; intros d n W; simpl in W; [now rewrite Nat.add_0_r in W|].
  rewrite Nat.add_succ_r in W; apply (IHphi _ (S n)) in W; inversion W; auto.
Qed.
Lemma tele_first G d i n a phi :
  WfCtx G (tele_ext (a::d) phi) i (S n + length phi) ->
  exists l, HasType G d i n a (TSort [] l).
Proof. intros W; apply tele_drop in W; inversion W; eauto. Qed.

Definition hastype_bind := h_bind.
Definition hastype_prod1 := h_prod.

Theorem hastype_tconcat G d i n phi l m T : WfTele G d i n phi l ->
  HasType G (tele_ext d phi) i (n + length phi) m T ->
  HasType G d i n (tconcat phi m) (pi_act phi T).
Proof.
  induction 1; cbn [tele_ext length].
  - now rewrite Nat.add_0_r, tconcat_nil, pi_act_nil.
  - change (a::phi) with ([a] ++ phi); rewrite tconcat_assoc, pi_act_app, Nat.add_succ_r.
    intros; eauto using h_bind.
Qed.
Theorem hastype_pi_act G d i n psi l b s : WfTele G d i n psi l ->
  HasType G (tele_ext d psi) i (n + length psi) b (TSort [] s) ->
  HasType G d i n (pi_act psi b) (TSort [] (Nat.max l s)).
Proof.
  induction 1; cbn [tele_ext length].
  - now rewrite Nat.add_0_r, pi_act_nil.
  - change (a::phi) with ([a] ++ phi); rewrite pi_act_app, Nat.add_succ_r, <- Nat.max_assoc.
    intros; eauto using h_prod.
Qed.
Theorem hastype_mk_pi G d i n phi psi b l r s :
  WfTele G d i n phi l ->
  WfTele G (tele_ext d phi) i (n + length phi) psi r ->
  HasType G (tele_ext (tele_ext d phi) psi) i (n + length phi + length psi) b (TSort [] s) ->
  HasType G d i n (mk_pi phi psi b) (pi_act phi (TSort [] (Nat.max r s))).
Proof. rewrite mk_pi_as_action; eauto using hastype_tconcat, hastype_pi_act. Qed.
Definition ty_pi := hastype_mk_pi.

Lemma ty_bvar G d i n phi l y T : WfTele G d i n phi l ->
  lookup_idx (tele_ext d phi) y = Some T ->
  HasType G d i n (TBVar phi y) (pi_act phi T).
Proof.
  intros W E; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W
    (h_bvar _ _ _ _ _ _ (tele_ctx _ _ _ _ _ _ W) E)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_fvar G d i n phi l x T : WfTele G d i n phi l ->
  d_lt x i -> lookup_lvl G x = Some T ->
  HasType G d i n (TFVar phi x) (pi_act phi T).
Proof.
  intros W L E; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W
    (h_fvar _ _ _ _ _ _ (tele_ctx _ _ _ _ _ _ W) L E)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_sort G d i n phi l s : WfTele G d i n phi l ->
  HasType G d i n (TSort phi s) (pi_act phi (TSort [] (S s))).
Proof.
  intros W; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W
    (h_sort _ _ _ _ s (tele_ctx _ _ _ _ _ _ W))) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_app G d i n phi l m p a b : WfTele G d i n phi l ->
  HasType G (tele_ext d phi) i (n + length phi) m (pi_act [a] b) ->
  HasType G (tele_ext d phi) i (n + length phi) p a ->
  HasType G d i n (TApp phi m p) (pi_act phi (sub_idx p 0 b)).
Proof.
  intros W N P; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W (h_app _ _ _ _ _ _ _ _ N P)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_lc G d i n phi l m T : HasType G [] i 0 m T -> WfTele G d i n phi l ->
  HasType G d i n (TLc phi m) (pi_act phi T).
Proof.
  intros N W; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W
    (h_lc _ _ _ _ _ _ (tele_ctx _ _ _ _ _ _ W) N)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_unbox G d i n phi l m T : HasType lctx_emp [] d0 0 m T -> WfTele G d i n phi l ->
  HasType G d i n (TUnbox phi m) (pi_act phi T).
Proof.
  intros N W; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W
    (h_unbox _ _ _ _ _ _ (tele_ctx _ _ _ _ _ _ W) N)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.

Lemma insert_base G d i n xi l : WfTele G d i n xi l ->
  RenCtx d (tele_ext d xi) (lift_ren (length xi) 0).
Proof.
  induction 1; intros y T E; unfold lift_ren; simpl.
  - rewrite Nat.add_0_r, ren_idx_id by apply Nat.add_0_r; exact E.
  - assert (K : lookup_idx (a::d) (S y) = Some (lift_idx 1 0 T)) by (simpl; now rewrite E).
    specialize (IHWfTele _ _ K); unfold lift_ren in IHWfTele; simpl in IHWfTele.
    rewrite lift_one, ren_idx_comp in IHWfTele.
    rewrite Nat.add_succ_r, (ren_idx_ext T _ (fun y => S y + length phi)); [exact IHWfTele|].
    intros; apply Nat.add_succ_r.
Qed.

Lemma insert_under G d e i n r m k phi : WfCtx G e i r -> RenCtx d e (lift_ren m k) ->
  WfCtx G (tele_ext d phi) i (n + length phi) ->
  WfCtx G (tele_ext e (lift_idx_tele m k phi)) i (r + length phi) /\
  RenCtx (tele_ext d phi) (tele_ext e (lift_idx_tele m k phi)) (lift_ren m (length phi + k)).
Proof.
  revert d e n r k; induction phi; intros d e n r k W R V; simpl in *.
  - now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r in V |- *; destruct (tele_first _ _ _ _ _ _ V) as [s A].
    rewrite lift_idx_eq_ren_idx, <- (Nat.add_succ_r (length phi) k).
    apply (IHphi _ _ (S n) (S r)); auto.
    + exact (extend _ _ _ _ _ _ (Typing_ren_idx _ _ _ _ _ _ A _ _ _ W R)).
    + intros y T E; rewrite <- up_ren_lift_ren, <- (ren_idx_ext _ _ _ (up_ren_lift_ren m k)).
      eapply ren_up; eauto.
Qed.
Theorem hastype_weaken_idx_tele G d i n xi l phi u T :
  WfTele G d i n xi l -> HasType G (tele_ext d phi) i (n + length phi) u T ->
  HasType G (tele_ext (tele_ext d xi) (lift_idx_tele (length xi) 0 phi))
    i (n + length xi + length phi) (lift_idx (length xi) (length phi) u)
    (lift_idx (length xi) (length phi) T).
Proof.
  intros X M; destruct (insert_under _ _ _ _ _ _ _ _ _ (tele_ctx _ _ _ _ _ _ X)
    (insert_base _ _ _ _ _ _ X) (hastype_wfctx _ _ _ _ _ _ M)) as [W R].
  rewrite Nat.add_0_r in R; rewrite !lift_idx_eq_ren_idx; eauto using Typing_ren_idx.
Qed.

Lemma substitute_under G d e i n r p k phi : WfCtx G e i r -> SubCtx G d i e r (single_sub p k) ->
  WfCtx G (tele_ext d phi) i (n + length phi) ->
  WfCtx G (tele_ext e (sub_idx_tele p k phi)) i (r + length phi) /\
  SubCtx G (tele_ext d phi) i (tele_ext e (sub_idx_tele p k phi)) (r + length phi)
    (single_sub p (length phi + k)).
Proof.
  revert d e n r k; induction phi; intros d e n r k W R V; simpl in *.
  - now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r in V |- *; destruct (tele_first _ _ _ _ _ _ V) as [s A].
    rewrite sub_idx_eq_subst_idx, <- (Nat.add_succ_r (length phi) k).
    pose proof (Typing_subst_idx _ _ _ _ _ _ A _ _ _ W R) as B.
    apply (IHphi _ _ (S n) (S r)); auto.
    + exact (extend _ _ _ _ _ _ B).
    + destruct (sub_up _ _ _ _ _ _ _ s R B) as [U K]; split.
      * intros y; rewrite <- up_sub_single_sub; auto.
      * intros y T E; rewrite <- up_sub_single_sub, <- (subst_idx_ext _ _ _ (up_sub_single_sub p k)).
        auto.
Qed.
Lemma single_sub_zero p y : single_sub p 0 y = head_sub p y.
Proof. destruct y; unfold single_sub; simpl; [apply lift_idx_zero|now rewrite Nat.sub_0_r]. Qed.
Theorem hastype_sub_idx_tele G d i n a p phi u T :
  HasType G d i n p a -> HasType G (tele_ext (a::d) phi) i (S n + length phi) u T ->
  HasType G (tele_ext d (sub_idx_tele p 0 phi)) i (n + length phi)
    (sub_idx p (length phi) u) (sub_idx p (length phi) T).
Proof.
  intros P M; pose proof (hastype_wfctx _ _ _ _ _ _ P) as W.
  assert (R : SubCtx G (a::d) i d n (single_sub p 0)).
  { destruct (head_morphism _ _ _ _ _ _ P) as [U K].
    split; [intros y; rewrite single_sub_zero; auto|].
    intros y B L; rewrite single_sub_zero, (subst_idx_ext _ _ _ (single_sub_zero p)); auto. }
  destruct (substitute_under _ _ _ _ _ _ _ _ _ W R (hastype_wfctx _ _ _ _ _ _ M)) as [V K].
  rewrite Nat.add_0_r in K; rewrite !sub_idx_eq_subst_idx; eauto using Typing_subst_idx.
Qed.

(** Finite-domain versions of the morphism theorems. Arbitrary values
    of a substitution outside the source context are unobservable. *)
Definition AgreeIdx d (f g : nat -> tm) :=
  forall y T, lookup_idx d y = Some T -> f y = g y.
Lemma agree_up d a f g : AgreeIdx d f g -> AgreeIdx (a::d) (up_sub f) (up_sub g).
Proof.
  intros E [|y] T L; [reflexivity|].
  simpl in L; destruct (lookup_idx d y) eqn:K; [|discriminate].
  simpl; now rewrite (E _ _ K).
Qed.
Lemma idx_support G d i n m T : HasType G d i n m T ->
  forall f g, AgreeIdx d f g -> subst_idx f m = subst_idx g m.
Proof.
  induction 1; intros f g E; rewrite ?subst_bind, ?subst_prod; simpl;
    try reflexivity; try solve [f_equal; eauto using agree_up].
  auto.
Qed.

Theorem Typing_subst_idx_finite G d i n m T e r f :
  HasType G d i n m T -> WfCtx G e i r ->
  (forall y A, lookup_idx d y = Some A -> HasType G e i r (f y) (subst_idx f A)) ->
  HasType G e i r (subst_idx f m) (subst_idx f T).
Proof.
  intros M W R; set (g := fun y => match lookup_idx d y with
    | Some _ => f y | None => TBVar [] y end).
  assert (E : AgreeIdx d f g) by (intros y A K; unfold g; now rewrite K).
  destruct (type_validity _ _ _ _ _ _ M) as [s V].
  rewrite (idx_support _ _ _ _ _ _ M _ _ E), (idx_support _ _ _ _ _ _ V _ _ E).
  eapply Typing_subst_idx; eauto; split.
  - intros y; unfold g; destruct (lookup_idx d y) eqn:K.
    + exact (hastype_wf_raw _ _ _ _ _ _ (R _ _ K)).
    + apply (pstep_source _ _ (ps_bvar _)).
  - intros y A K; destruct (index_valid _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) _ _ K) as [l U].
    rewrite <- (E _ _ K), <- (idx_support _ _ _ _ _ _ U _ _ E); auto.
Qed.

Definition AgreeLvl G (f g : D -> tm) :=
  forall x T, lookup_lvl G x = Some T -> f x = g x.
Lemma lvl_support G d i n m T : HasType G d i n m T ->
  forall f g, AgreeLvl G f g -> subst_lvl_par f m = subst_lvl_par g m.
Proof.
  induction 1; intros f g E; rewrite ?par_bind, ?par_prod; cbn [subst_lvl_par];
    try reflexivity; try solve [f_equal; auto].
  - now rewrite (E _ _ H1).
  - auto.
Qed.
Lemma stack_support G d i n : WfCtx G d i n -> forall f g, AgreeLvl G f g ->
  map (subst_lvl_par f) d = map (subst_lvl_par g) d.
Proof. induction 1; intros; simpl; auto; f_equal; eauto using lvl_support. Qed.

Theorem Typing_subst_lvl_finite G d i n m T F j f :
  HasType G d i n m T -> WfCtx F [] j 0 ->
  (forall x A, lookup_lvl G x = Some A -> HasType F [] j 0 (f x) (subst_lvl_par f A)) ->
  HasType F (map (subst_lvl_par f) d) j n (subst_lvl_par f m) (subst_lvl_par f T).
Proof.
  intros M W R; set (g := fun x => match lookup_lvl G x with
    | Some _ => f x | None => TFVar [] x end).
  assert (E : AgreeLvl G f g) by (intros x A K; unfold g; now rewrite K).
  pose proof (hastype_wfctx _ _ _ _ _ _ M) as H.
  destruct (type_validity _ _ _ _ _ _ M) as [s V].
  rewrite (stack_support _ _ _ _ H _ _ E), (lvl_support _ _ _ _ _ _ M _ _ E),
    (lvl_support _ _ _ _ _ _ V _ _ E).
  eapply Typing_subst_lvl_par; eauto; split; [|split].
  - intros x; unfold g; destruct (lookup_lvl G x) eqn:K.
    + exact (hastype_wf_raw _ _ _ _ _ _ (R _ _ K)).
    + apply (pstep_source _ _ (ps_fvar _)).
  - intros x; unfold g; destruct (lookup_lvl G x) eqn:K; [apply (hastype_lc_lvl _ _ _ _ _ _ (R _ _ K))|exact I].
  - intros x A K; destruct (level_valid _ _ _ _ H _ _ K) as [l U].
    rewrite <- (E _ _ K), <- (lvl_support _ _ _ _ _ _ U _ _ E); auto.
Qed.

(** Dependent eta and its depth-zero specialization. *)
Theorem hastype_eta G d i n m a b : HasType G d i n m (pi_act [a] b) ->
  HasType G d i n (TApp [a] (lift_idx 1 0 m) (TBVar [] 0)) (pi_act [a] b).
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [s [A B]]].
  pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ M A) as N.
  unfold pi_act in N; rewrite lift_idx_mk_pi in N.
  change (HasType G (a::d) i (S n) (lift_idx 1 0 m)
    (prod1 (lift_idx 1 0 a) (lift_idx 1 1 b))) in N.
  pose proof (h_app _ _ _ _ _ _ _ _ N (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ A) eq_refl)) as R.
  rewrite sub_idx_bvar0_lift1 in R by apply (hastype_wf_raw _ _ _ _ _ _ B).
  exact (h_bind _ _ _ _ _ _ _ _ A R).
Qed.
Theorem eta_lift_zero G i m a b : HasType G [] i 0 m (pi_act [a] b) -> lift_idx 1 0 m = m.
Proof. intros M; apply (lift_idx_lc_id _ 0); [apply (hastype_lc_lvl _ _ _ _ _ _ M)|auto]. Qed.
Theorem hastype_eta_zero G i m a b : HasType G [] i 0 m (pi_act [a] b) ->
  HasType G [] i 0 (TApp [a] m (TBVar [] 0)) (pi_act [a] b).
Proof.
  intros M; pose proof (hastype_eta _ _ _ _ _ _ _ M) as N.
  now rewrite (eta_lift_zero _ _ _ _ _ M) in N.
Qed.
Theorem eta_codomain_zero G i m a b : HasType G [] i 0 m (pi_act [a] b) ->
  lift_idx 1 1 b = b /\ sub_idx (TBVar [] 0) 0 b = b.
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [s [A B]]].
  destruct (term_scope _ _ _ _ _ _ B) as [[N _] [C _]].
  pose proof (sub_idx_bvar0_lift1 _ 0 N) as E.
  rewrite (lift_idx_lc_id _ _ _ _ C (le_n _)) in E; split; [apply (lift_idx_lc_id _ _ _ _ C (le_n _))|exact E].
Qed.

(** Equalities are typed at both endpoints. The right-hand typing in
    dependent congruences accounts for changes of domain or argument
    by eta, which need not belong to computational conversion. *)
Inductive DefEq : lctx -> ictx -> D -> nat -> tm -> tm -> tm -> Prop :=
| eq_refl_t G d i n m T : HasType G d i n m T -> DefEq G d i n m m T
| eq_sym_t G d i n m u T : DefEq G d i n m u T -> DefEq G d i n u m T
| eq_trans_t G d i n m u v T : DefEq G d i n m u T -> DefEq G d i n u v T ->
    DefEq G d i n m v T
| eq_conv G d i n m u A B l : DefEq G d i n m u A -> Conv A B ->
    HasType G d i n B (TSort [] l) -> DefEq G d i n m u B
| eq_compute G d i n m u T : HasType G d i n m T -> step m u -> DefEq G d i n m u T
| eq_eta G d i n m a b : HasType G d i n m (pi_act [a] b) ->
    DefEq G d i n (TApp [a] (lift_idx 1 0 m) (TBVar [] 0)) m (pi_act [a] b)
| eq_bind G d i n a a' u u' B l :
    DefEq G d i n a a' (TSort [] l) -> DefEq G (a::d) i (S n) u u' B ->
    HasType G d i n (bind a' u') (prod1 a B) ->
    DefEq G d i n (bind a u) (bind a' u') (prod1 a B)
| eq_prod G d i n a a' b b' l s :
    DefEq G d i n a a' (TSort [] l) -> DefEq G (a::d) i (S n) b b' (TSort [] s) ->
    HasType G d i n (prod1 a' b') (TSort [] (Nat.max l s)) ->
    DefEq G d i n (prod1 a b) (prod1 a' b') (TSort [] (Nat.max l s))
| eq_app G d i n m m' p p' a b :
    DefEq G d i n m m' (prod1 a b) -> DefEq G d i n p p' a ->
    HasType G d i n (TApp [] m' p') (sub_idx p 0 b) ->
    DefEq G d i n (TApp [] m p) (TApp [] m' p') (sub_idx p 0 b)
| eq_lc G d i n m m' T : WfCtx G d i n -> DefEq G [] i 0 m m' T ->
    DefEq G d i n (TLc [] m) (TLc [] m') T
| eq_unbox G d i n m m' T : WfCtx G d i n -> DefEq lctx_emp [] d0 0 m m' T ->
    DefEq G d i n (TUnbox [] m) (TUnbox [] m') T.

Theorem defeq_typed G d i n m u T : DefEq G d i n m u T ->
  HasType G d i n m T /\ HasType G d i n u T.
Proof.
  induction 1; intuition eauto using ty_conv, subject_reduction_step, hastype_eta,
    h_bind, h_prod, h_app, h_lc, h_unbox.
Qed.
Theorem defeq_beta G d i n phi l m p a b : WfTele G d i n phi l ->
  HasType G (tele_ext d phi) i (n + length phi) m (pi_act [a] b) ->
  HasType G (tele_ext d phi) i (n + length phi) p a -> tm_len m > 0 ->
  DefEq G d i n (TApp phi m p) (tconcat phi (apply_at m p)) (pi_act phi (sub_idx p 0 b)).
Proof. eauto using eq_compute, ty_app, step_beta. Qed.
Theorem defeq_lc_epsilon G d i n phi l m T :
  HasType G [] i 0 m T -> WfTele G d i n phi l ->
  DefEq G d i n (TLc phi m) (tconcat phi m) (pi_act phi T).
Proof. eauto using eq_compute, ty_lc, step_lc_out. Qed.
Theorem defeq_unbox_epsilon G d i n phi l m T :
  HasType lctx_emp [] d0 0 m T -> WfTele G d i n phi l ->
  DefEq G d i n (TUnbox phi m) (tconcat phi m) (pi_act phi T).
Proof. eauto using eq_compute, ty_unbox, step_unbox_out. Qed.
Theorem defeq_eta_zero G i m a b : HasType G [] i 0 m (pi_act [a] b) ->
  DefEq G [] i 0 (TApp [a] m (TBVar [] 0)) m (pi_act [a] b).
Proof.
  intros M; pose proof (eq_eta _ _ _ _ _ _ _ M) as E.
  now rewrite (eta_lift_zero _ _ _ _ _ M) in E.
Qed.

Definition I_poly := TBVar [TSort [] 0; TBVar [] 0] 0.
Definition Endo := TPi [TSort [] 0] (TBVar [] 0) [] (TBVar [] 1).

Theorem I_poly_typed G i : WfCtx G [] i 0 ->
  HasType G [] i 0 I_poly (TPi [] (TSort [] 0) [TBVar [] 0] (TBVar [] 1)).
Proof.
  intros W; pose proof (h_sort _ _ _ _ 0 W) as U.
  pose proof (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ U) eq_refl) as X.
  exact (h_bind _ _ _ _ _ _ _ _ U (h_bind _ _ _ _ _ _ _ _ X
    (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ X) eq_refl))).
Qed.
Theorem Endo_typed G d i n : WfCtx G d i n ->
  HasType G d i n Endo (pi_act [TSort [] 0] (TSort [] 0)).
Proof.
  intros W; pose proof (h_sort _ _ _ _ 0 W) as U.
  pose proof (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ U) eq_refl) as X.
  exact (h_bind _ _ _ _ _ _ _ _ U (h_prod _ _ _ _ _ _ 0 0 X
    (h_bvar _ _ _ _ 1 _ (extend _ _ _ _ _ _ X) eq_refl))).
Qed.
Theorem Endo_twice G i x : WfCtx G [] i 0 -> d_lt x i -> lookup_lvl G x = Some (TSort [] 0) ->
  let X := TFVar [] x in let F := TPi [] X [] X in
  apply_at Endo (apply_at Endo X) = TPi [] F [X] X /\
  HasType G [] i 0 (apply_at Endo (apply_at Endo X)) (TSort [] 0).
Proof.
  intros W L E X F; split; [reflexivity|].
  pose proof (Endo_typed _ _ _ _ W) as N.
  assert (P : tm_len Endo > 0) by (simpl; auto).
  exact (hastype_apply_at _ _ _ _ _ _ _ _ P N
    (hastype_apply_at _ _ _ _ _ _ _ _ P N (h_fvar _ _ _ _ _ _ W L E))).
Qed.
