From Stdlib Require Import List Arith Lia ZArith.
From VLN Require Export Levels.
Import ListNotations.

(** Single-binder presentation. [bind] adds one prefix to any node,
    [prod1] adds a domain and normalizes. The telescope rules follow below. *)
Inductive WfCtx : lctx -> ictx -> D -> nat -> Prop :=
| c_emp i : WfCtx lctx_emp [] i 0
| c_pad G i r : WfCtx G [] i 0 -> WfCtx G [] (d_shift i (Z.of_nat r)) 0
| c_lvl G i A k : WfCtx G [] i 0 -> WfDomAt G [] i 0 A k ->
    WfCtx (lctx_ext G i A) [] (d_shift i 1) 0
| c_idx G d i n B k : WfCtx G d i n -> WfDomAt G d i n B k ->
    WfCtx G (B::d) i (S n)
with HasType : lctx -> ictx -> D -> nat -> tm -> tm -> Prop :=
| h_bvar G d i n y T : WfCtx G d i n -> lookup_idx d y = Some T ->
    HasType G d i n (TBVar [] y) T
| h_fvar G d i n x T : WfCtx G d i n -> d_lt x i -> lookup_lvl G x = Some T ->
    HasType G d i n (TFVar [] x) T
| h_lvl G d i n k u : WfCtx G d i n -> LvlLt G d i n k u ->
    HasType G d i n k (TLevelLt [] u)
| h_univ G d i n k l : WfCtx G d i n -> LvlLt G d i n k l ->
    HasType G d i n (TU [] k) (TU [] l)
| h_bind G d i n a b B ka kb : WfDomAt G d i n a ka ->
    HasType G (a::d) i (S n) B (TU [] kb) -> HasType G (a::d) i (S n) b B ->
    HasType G d i n (bind a b) (prod1 a B)
| h_prod G d i n a b k : WfDomAt G d i n a k ->
    HasType G (a::d) i (S n) b (TU [] (lift_idx 1 0 k)) ->
    HasType G d i n (prod1 a b) (TU [] k)
| h_app G d i n m p a b : HasType G d i n m (prod1 a b) ->
    HasType G d i n p a -> HasType G d i n (TApp [] m p) (sub_idx p 0 b)
| h_seal G d i n s m T k : WfCtx G d i n ->
    HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 T (TU [] k) ->
    HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m T ->
    HasType G d i n (TSeal s [] m) T
| ty_cumul G d i n m A B k : HasType G d i n m A -> Cumul G d i n A B ->
    HasType G d i n B (TU [] k) -> HasType G d i n m B
with WfDomAt : lctx -> ictx -> D -> nat -> tm -> tm -> Prop :=
| dom_at_ty G d i n a k : HasType G d i n a (TU [] k) -> WfDomAt G d i n a k
| dom_at_lvl G d i n u k : WfCtx G d i n -> LvlLt G d i n (TZero []) u ->
    LvlWf G d i n k -> WfDomAt G d i n (TLevelLt [] u) k.

Definition WfDom G d i n a := exists k, WfDomAt G d i n a k.
Inductive WfTele G d i n : list tm -> Prop :=
| t_nil : WfCtx G d i n -> WfTele G d i n []
| t_cons a phi k : WfDomAt G d i n a k ->
    WfTele G (a::d) i (S n) phi -> WfTele G d i n (a::phi).

Scheme typing_ind := Induction for HasType Sort Prop
with domain_ind := Induction for WfDomAt Sort Prop.
Lemma wfctx_length G d i n : WfCtx G d i n -> length d = n.
Proof. induction 1; simpl; auto. Qed.
Lemma wfctx_base G d i n : WfCtx G d i n -> WfCtx G [] i 0.
Proof. induction 1; eauto using WfCtx. Qed.
Lemma hastype_wfctx G d i n m T : HasType G d i n m T -> WfCtx G d i n.
Proof. induction 1 using typing_ind with (P0:=fun G d i n _ _ _ => WfCtx G d i n); auto. Qed.
Lemma dom_ctx G d i n a k : WfDomAt G d i n a k -> WfCtx G d i n.
Proof. destruct 1; eauto using hastype_wfctx. Qed.
Lemma extend G d i n a k : WfDomAt G d i n a k -> WfCtx G (a::d) i (S n).
Proof. eauto using c_idx, dom_ctx. Qed.

Lemma emp_free G d i n m T : HasType G d i n m T -> G = lctx_emp -> pfree m.
Proof.
  induction 1 using typing_ind with (P0:=fun G _ _ _ a _ _ => G = lctx_emp -> pfree a);
    intros E; rewrite ?bind_pfree, ?prod1_pfree; simpl; auto; subst;
    try discriminate; unfold LvlLt in *; try solve [intuition eauto using lvl_free].
  destruct s; simpl in *; auto.
Qed.
Theorem hastype_emp_pfree d i n m T :
  HasType lctx_emp d i n m T -> pfree m.
Proof. eauto using emp_free. Qed.

Lemma term_scope G d i n m T : HasType G d i n m T ->
  wf_raw m /\ lc_at n m /\ lvl_below i m.
Proof.
  induction 1 using typing_ind with
    (P0:=fun _ _ i n a _ _ => wf_raw a /\ lc_at n a /\ lvl_below i a);
    rewrite ?wf_bind, ?bind_lc, ?bind_lvl, ?wf_prod1, ?prod1_lc, ?prod1_lvl,
            ?wf_app, ?wf_seal, ?wf_uop; simpl; try tauto.
  - rewrite <- (wfctx_length _ _ _ _ w).
    split; [apply (pstep_source _ _ (ps_bvar y))|eauto 6 using lookup_bound].
  - split; [apply (pstep_source _ _ (ps_fvar x))|auto].
  - apply (lvl_scope _ _ _ _ _ (proj1 l)).
  - pose proof (lvl_scope _ _ _ _ _ (proj1 l0)); tauto.
  - destruct s; simpl in *; unfold wf_raw in *; [tauto|].
    specialize (hastype_emp_pfree _ _ _ _ _ H0) as F; tauto.
  - pose proof (lvl_scope _ _ _ _ _ (proj1 (proj2 l))); tauto.
Qed.
Theorem hastype_wf_raw G d i n m T : HasType G d i n m T -> wf_raw m.
Proof. apply term_scope. Qed.
Theorem hastype_lc_lvl G d i n m T : HasType G d i n m T -> lc_at n m /\ lvl_below i m.
Proof. apply term_scope. Qed.

Lemma dom_scope G d i n a k : WfDomAt G d i n a k -> wf_raw a /\ lc_at n a /\ lvl_below i a.
Proof.
  destruct 1; [eauto using term_scope|].
  rewrite wf_uop; simpl; pose proof (lvl_scope _ _ _ _ _ (proj1 (proj2 H0))); tauto.
Qed.
Lemma level_entry G d i n : WfCtx G d i n -> forall x A, lookup_lvl G x = Some A ->
  d_lt x i /\ exists H l, WfDomAt H [] x 0 A l.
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
Corollary lookup_lvl_scope G d i n x T :
  WfCtx G d i n -> lookup_lvl G x = Some T ->
  d_lt x i /\ wf_raw T /\ lc_at 0 T /\ lvl_below x T.
Proof.
  intros W K; destruct (level_entry _ _ _ _ W _ _ K) as [L [H [s A]]].
  eauto using dom_scope.
Qed.

Lemma index_scope G d i n : WfCtx G d i n -> forall y T, lookup_idx d y = Some T ->
  wf_raw T /\ lc_at n T.
Proof.
  induction 1; intros y T E; try discriminate.
  destruct y; simpl in E.
  - injection E as <-; destruct (dom_scope _ _ _ _ _ _ H0) as [W [C _]].
    split; [auto using wf_raw_lift_idx|rewrite <- Nat.add_1_r; auto using lc_at_lift_idx].
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as <-; destruct (IHWfCtx _ _ K).
    split; [auto using wf_raw_lift_idx|rewrite <- Nat.add_1_r; auto using lc_at_lift_idx].
Qed.

Lemma type_scope G d i n m T : HasType G d i n m T -> wf_raw T /\ lc_at n T.
Proof.
  induction 1 using typing_ind with
    (P0:=fun _ _ _ n _ k _ => wf_raw (TU [] k) /\ lc_at n (TU [] k)); auto.
  - eauto using index_scope.
  - destruct (lookup_lvl_scope _ _ _ _ _ _ w e) as [_ [R [C _]]].
    split; eauto using lc_at_mono, Nat.le_0_l.
  - eapply raw_uop; exact (proj1 (proj2 l)).
  - eapply raw_uop; exact (proj1 (proj2 l0)).
  - rewrite wf_prod1, prod1_lc; pose proof (dom_scope _ _ _ _ _ _ w); tauto.
  - rewrite wf_prod1, prod1_lc in IHHasType1.
    destruct IHHasType1 as [[_ W] [_ C]].
    destruct (term_scope _ _ _ _ _ _ H0) as [R [L _]].
    split; [auto using wf_raw_sub_idx|apply lc_at_sub_idx; rewrite ?Nat.sub_0_r; auto using Nat.le_0_l].
  - destruct IHHasType2; split; eauto using lc_at_mono, Nat.le_0_l.
  - pose proof (term_scope _ _ _ _ _ _ H0); tauto.
  - eauto using raw_uop.
Qed.
(** Generation reads the outermost binder or domain independently of
    how many entries were packed into the syntax node. *)
Inductive Head :=
| Atom | Unary (op : uop) (k : tm) | Binder (a b : tm) | Product (a b : tm) | Application (m p : tm)
| Seal (s : seal_mode) (m : tm).

Definition view t :=
  match t with
  | TBVar (a::q) y => Binder a (TBVar q y)
  | TFVar (a::q) x => Binder a (TFVar q x)
  | TApp (a::q) m p => Binder a (TApp q m p)
  | TLvl (a::q) l => Binder a (TLvl q l)
  | TUOp (a::q) op k => Binder a (TUOp q op k)
  | TUOp [] op k => Unary op k
  | TPi (a::q) b r c => Binder a (TPi q b r c)
  | TSeal s (a::q) m => Binder a (TSeal s q m)
  | TPi [] a [] b => Product a b
  | TPi [] a (b::r) c => Product a (TPi [] b r c)
  | TApp [] m p => Application m p
  | TSeal s [] m => Seal s m
  | _ => Atom
  end.
Lemma view_bind a b : view (bind a b) = Binder a b.
Proof. destruct b; reflexivity. Qed.
Lemma view_prod a b : view (prod1 a b) = Product a b.
Proof. destruct b; try reflexivity; destruct phi; reflexivity. Qed.

Definition Generated G d i n h T :=
  match h with
  | Atom => True
  | Unary ULevelLt _ => False
  | Unary UUniv k => exists l, LvlLt G d i n k l /\ Cumul G d i n (TU [] l) T
  | Unary USucc k => LvlWf G d i n k
  | Binder a b => exists l B s, WfDomAt G d i n a l /\ HasType G (a::d) i (S n) B (TU [] s) /\
      HasType G (a::d) i (S n) b B /\ Cumul G d i n (prod1 a B) T
  | Product a b => exists k, WfDomAt G d i n a k /\
      HasType G (a::d) i (S n) b (TU [] (lift_idx 1 0 k)) /\ Cumul G d i n (TU [] k) T
  | Application m p => exists a b, HasType G d i n m (prod1 a b) /\
      HasType G d i n p a /\ Cumul G d i n (sub_idx p 0 b) T
  | Seal s m => exists U k,
      HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 U (TU [] k) /\
      HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m U /\ Cumul G d i n U T
  end.
Lemma generation G d i n m T : HasType G d i n m T -> Generated G d i n (view m) T.
Proof.
  intros M; assert (C := cum_conv G d i n _ _ (conv_refl _ (proj1 (type_scope _ _ _ _ _ _ M)))).
  revert C; generalize T at 2 3; induction M; intros U C;
    rewrite ?view_bind, ?view_prod; cbn [view Generated]; eauto 8 using cumul_trans.
  destruct H0 as [K _]; inversion K; subst; simpl; auto.
Qed.
Theorem nonfibrant_levellt G d i n u k : ~ HasType G d i n (TLevelLt [] u) (TU [] k).
Proof. intros M; exact (generation _ _ _ _ _ _ M). Qed.
Lemma univ_wf G d i n k T : HasType G d i n (TU [] k) T -> LvlWf G d i n k.
Proof. intros M; destruct (generation _ _ _ _ _ _ M) as [l [[K _] _]]; auto. Qed.
Lemma product_inv G d i n a b T : HasType G d i n (prod1 a b) T ->
  exists k, WfDomAt G d i n a k /\ HasType G (a::d) i (S n) b (TU [] (lift_idx 1 0 k)).
Proof. intros H; apply generation in H; rewrite view_prod in H; destruct H as [k [A [B _]]]; eauto. Qed.

Lemma dom_level G d i n u k : WfDomAt G d i n (TLevelLt [] u) k ->
  LvlLt G d i n (TZero []) u.
Proof. inversion 1; subst; auto; exfalso; eapply nonfibrant_levellt; eauto. Qed.
Lemma dom_univ G d i n a k : WfDomAt G d i n a k ->
  (forall u, a <> TLevelLt [] u) -> HasType G d i n a (TU [] k).
Proof. destruct 1; auto; intros E; exfalso; apply (E u); auto. Qed.

(** A state acts on terms. Its validity is indexed by both contexts so
    the same action can be restricted to the empty stack under a seal. *)
Definition MorScope (X : Type) :=
  X -> lctx -> ictx -> D -> nat -> lctx -> ictx -> D -> nat -> Prop.

Section Morphisms.
Local Set Implicit Arguments.

Record CtxMor {X : Type} (f : X -> tm -> tm) (up : X -> tm -> X)
    (ok : MorScope X) (s : X) G d i n F e j r : Prop := {
  mor_ctx : WfCtx F e j r;
  mor_up : forall a k, WfDomAt F e j r (f s a) k ->
    ok (up s a) G (a::d) i (S n) F (f s a::e) j (S r);
  mor_seal_env : forall mode,
    ok s (fst (seal_env mode G i)) [] (snd (seal_env mode G i)) 0
         (fst (seal_env mode F j)) [] (snd (seal_env mode F j)) 0;
  mor_bvar : forall y T, lookup_idx d y = Some T ->
    HasType F e j r (f s (TBVar [] y)) (f s T);
  mor_fvar : forall x T, WfCtx G d i n -> d_lt x i -> lookup_lvl G x = Some T ->
    HasType F e j r (f s (TFVar [] x)) (f s T);
  mor_levels : WfCtx G d i n -> LevelMap G d i n F e j r (f s);
  mor_conv : forall t u, Conv t u -> Conv (f s t) (f s u);
  mor_bind : forall a b, f s (bind a b) = bind (f s a) (f (up s a) b);
  mor_prod : forall a b, f s (prod1 a b) = prod1 (f s a) (f (up s a) b);
  mor_lift : forall a t, f (up s a) (lift_idx 1 0 t) = lift_idx 1 0 (f s t);
  mor_sub : forall a p b, f s (sub_idx p 0 b) = sub_idx (f s p) 0 (f (up s a) b);
  mor_app : forall m p, f s (TApp [] m p) = TApp [] (f s m) (f s p);
  mor_lvl : forall t, f s (TLvl [] t) = TLvl [] t;
  mor_uop : forall op k, f s (TUOp [] op k) = TUOp [] op (f s k);
  mor_seal : forall mode m, wf_raw (TSeal mode [] m) ->
    f s (TSeal mode [] m) = TSeal mode [] (f s m)
}.

Record CtxMorFamily {X : Type} f up (ok : MorScope X) : Prop := {
  mor_at : forall {s G d i n F e j r}, ok s G d i n F e j r -> CtxMor f up ok s G d i n F e j r
}.

Lemma mor_cumul {X : Type} {f up} {ok : MorScope X} (M : CtxMorFamily f up ok)
    {s G d i n F e j r A B} : WfCtx G d i n -> ok s G d i n F e j r ->
    Cumul G d i n A B -> Cumul F e j r (f s A) (f s B).
Proof.
  intros W R; specialize (mor_at M R) as N.
  apply map_cumul; [exact (mor_levels N W)|apply (mor_uop N)|apply (mor_conv N)].
Qed.

Local Arguments map_lt {G d i n F e j r f k l}.
Local Arguments h_bind {G d i n a b B ka kb}.
Local Arguments h_prod {G d i n a b k}.
Local Arguments h_app {G d i n m p a b}.
Local Arguments h_seal {G d i n s m T k}.

(** Both conclusions use the same induction clauses. In particular the
    transported domain witnesses validity of the state under a binder. *)
Combined Scheme typing_dom_ind from typing_ind, domain_ind.

Theorem Typing_mor {X : Type} {f up} {ok : MorScope X} (M : CtxMorFamily f up ok) :
  (forall G d i n m T, HasType G d i n m T ->
    forall s F e j r, ok s G d i n F e j r -> HasType F e j r (f s m) (f s T)) /\
  (forall G d i n a k, WfDomAt G d i n a k ->
    forall s F e j r, ok s G d i n F e j r -> WfDomAt F e j r (f s a) (f s k)).
Proof.
  apply typing_dom_ind; intros G d i n;
    [ intros y T W K | intros x T W L K | intros k u W L | intros k l W L
    | intros a b B ka kb A Ia U IB H Ib | intros a b k A Ia H Ib
    | intros m p a b H Im P Ip | intros mode m T k W U IT H Im
    | intros m A B k H Im C U IB | intros a k H Ia | intros u k W L K ];
    intros s F e j r R; specialize (mor_at M R) as N.
  - exact (mor_bvar N y K).
  - exact (mor_fvar N W L K).
  - rewrite (mor_uop N); apply h_lvl; [exact (mor_ctx N)|].
    exact (map_lt (mor_levels N W) L).
  - rewrite !(mor_uop N); apply h_univ; [exact (mor_ctx N)|].
    exact (map_lt (mor_levels N W) L).
  - rewrite (mor_bind N), (mor_prod N).
    specialize (Ia _ _ _ _ _ R); specialize (mor_up N a Ia) as V.
    specialize (IB _ _ _ _ _ V); rewrite (mor_uop (mor_at M V)) in IB.
    exact (h_bind Ia IB (Ib _ _ _ _ _ V)).
  - rewrite (mor_prod N), (mor_uop N).
    specialize (Ia _ _ _ _ _ R); specialize (mor_up N a Ia) as V.
    specialize (Ib _ _ _ _ _ V); rewrite (mor_uop (mor_at M V)), (mor_lift N) in Ib.
    exact (h_prod Ia Ib).
  - rewrite (mor_app N), (mor_sub N a).
    specialize (Im _ _ _ _ _ R); rewrite (mor_prod N) in Im.
    exact (h_app Im (Ip _ _ _ _ _ R)).
  - rewrite (mor_seal N) by exact (hastype_wf_raw _ _ _ _ _ _ (h_seal W U H)).
    specialize (mor_seal_env N mode) as V.
    specialize (IT _ _ _ _ _ V); rewrite (mor_uop N) in IT.
    exact (h_seal (mor_ctx N) IT (Im _ _ _ _ _ V)).
  - specialize (IB _ _ _ _ _ R); rewrite (mor_uop N) in IB.
    eapply ty_cumul; [exact (Im _ _ _ _ _ R)| |exact IB].
    exact (mor_cumul M (hastype_wfctx _ _ _ _ _ _ H) R C).
  - specialize (Ia _ _ _ _ _ R); rewrite (mor_uop N) in Ia; now apply dom_at_ty.
  - rewrite (mor_uop N); apply dom_at_lvl; [exact (mor_ctx N)| |apply (mor_levels N W); auto].
    rewrite <- (mor_lvl N 0); exact (map_lt (mor_levels N W) L).
Qed.
End Morphisms.

Lemma ren_wf G d i n k : LvlWf G d i n k -> forall e r xi, WfCtx G e i r ->
  RenCtx d e xi -> LvlWf G e i r (ren_idx xi k).
Proof.
  induction 1; intros e r xi W R; simpl; eauto using LvlWf.
  eapply lw_bvar; [rewrite <- (wfctx_length _ _ _ _ W); eapply lookup_bound|]; exact (R _ _ H0).
Qed.
Lemma lift_wf G d i n k a : WfCtx G (a::d) i (S n) -> LvlWf G d i n k ->
  LvlWf G (a::d) i (S n) (lift_idx 1 0 k).
Proof. rewrite lift_one; eauto using ren_wf, ren_tail. Qed.
Lemma index_lwf G d i n : WfCtx G d i n -> forall y u,
  lookup_idx d y = Some (TLevelLt [] u) -> LvlWf G d i n u.
Proof.
  induction 1; intros y u E; try discriminate.
  assert (V := extend _ _ _ _ _ _ H0).
  destruct y; simpl in E.
  - injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
    apply lift_wf; auto; apply (dom_level _ _ _ _ _ _ H0).
  - destruct (lookup_idx d y) eqn:K; [|discriminate].
    injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
    eauto using lift_wf.
Qed.
Lemma levels_ren G d i n e r xi : WfCtx G d i n -> WfCtx G e i r -> RenCtx d e xi ->
  LevelMap G d i n G e i r (ren_idx xi).
Proof.
  intros W V R; constructor; [eauto using ren_wf|].
  intros X Y [P Q]; exists X, (fun y => Y (xi y)); split; [split; auto|eauto using eval_ren].
  intros y u L K; specialize (R _ _ K).
  rewrite <- (eval_ren _ _ _ _ _ (index_lwf _ _ _ _ W _ _ K) xi).
  eapply Q; [rewrite <- (wfctx_length _ _ _ _ V); eapply lookup_bound|]; exact R.
Qed.
(** Index actions ignore both kinds of seals. The empty stack admits
    every renaming and every substitution with well-formed images. *)
Lemma seal_ctx G d i n mode : WfCtx G d i n ->
  WfCtx (fst (seal_env mode G i)) [] (snd (seal_env mode G i)) 0.
Proof. destruct mode; simpl; eauto using wfctx_base, c_emp. Qed.

Inductive RenOK : MorScope (nat -> nat) :=
| ren_ok xi G d i n e r : WfCtx G e i r -> RenCtx d e xi ->
    RenOK xi G d i n G e i r.

Lemma ren_mor : CtxMorFamily ren_idx (fun xi _ => up_ren xi) RenOK.
Proof.
  constructor; intros * H; destruct H as [xi G d i n e r W R].
  refine {| mor_ctx := W;
            mor_levels := fun V => levels_ren _ _ _ _ _ _ _ V W R;
            mor_conv := conv_ren_idx xi;
            mor_bind := ren_bind xi;
            mor_prod := ren_prod xi;
            mor_lift := fun _ => ren_lift xi;
            mor_sub := fun _ => ren_idx_sub_idx0 xi |}; try reflexivity.
  - intros a k A; constructor; eauto using extend, ren_up.
  - intros mode; constructor; [eauto using seal_ctx|intros y T K; discriminate].
  - intros; apply h_bvar; auto.
  - intros x T V L K; destruct (lookup_lvl_scope _ _ _ _ _ _ V K) as [_ [_ [C _]]].
    rewrite (ren_lc0 _ _ C); apply h_fvar; auto.
  - intros mode m P; apply wf_seal in P as [_ [C _]].
    simpl; now rewrite (ren_lc0 _ _ C).
Qed.

Lemma cumul_ren_idx G d i n A B e r xi : WfCtx G d i n -> WfCtx G e i r -> RenCtx d e xi ->
  Cumul G d i n A B -> Cumul G e i r (ren_idx xi A) (ren_idx xi B).
Proof. intros W V R C; eapply (mor_cumul ren_mor); [exact W|constructor; eauto|exact C]. Qed.
Theorem Typing_ren_idx G d i n m T : HasType G d i n m T ->
  forall e r xi, WfCtx G e i r -> RenCtx d e xi ->
    HasType G e i r (ren_idx xi m) (ren_idx xi T).
Proof. intros H e r xi W R; eapply (proj1 (Typing_mor ren_mor)); [exact H|constructor; auto]. Qed.
Lemma dom_ren_idx G d i n a k e r xi : WfDomAt G d i n a k ->
  WfCtx G e i r -> RenCtx d e xi -> WfDomAt G e i r (ren_idx xi a) (ren_idx xi k).
Proof. intros H W R; eapply (proj2 (Typing_mor ren_mor)); [exact H|constructor; auto]. Qed.
Lemma hastype_weaken_idx G d i n m T a l :
  HasType G d i n m T -> WfDomAt G d i n a l ->
  HasType G (a::d) i (S n) (lift_idx 1 0 m) (lift_idx 1 0 T).
Proof.
  intros M A; rewrite !lift_one; eapply Typing_ren_idx; eauto using extend, ren_tail.
Qed.
Lemma weaken_closed G d i n m T :
  WfCtx G d i n -> HasType G [] i 0 m T -> HasType G d i n m T.
Proof.
  intros W M; rewrite <- (ren_idx_id m (fun y => y)), <- (ren_idx_id T (fun y => y)) by reflexivity.
  eapply Typing_ren_idx; eauto; intros y U E; discriminate.
Qed.

Lemma index_valid G d i n : WfCtx G d i n -> forall y a, lookup_idx d y = Some a ->
  WfDom G d i n a.
Proof.
  induction 1; intros y T K; try discriminate.
  pose proof (extend _ _ _ _ _ _ H0) as V.
  destruct y; simpl in K.
  - injection K as <-; rewrite lift_one; eexists; eapply dom_ren_idx; eauto using ren_tail.
  - destruct (lookup_idx d y) eqn:E; [|discriminate].
    injection K as <-; destruct (IHWfCtx _ _ E) as [s M].
    rewrite lift_one; eexists; eapply dom_ren_idx; eauto using ren_tail.
Qed.
Lemma lvl_index G d i n y u : WfCtx G d i n -> lookup_idx d y = Some (TLevelLt [] u) ->
  LvlLt G d i n (TBVar [] y) u.
Proof.
  intros W K; assert (L : y < n) by (rewrite <- (wfctx_length _ _ _ _ W); eauto using lookup_bound).
  split; [eauto using lw_bvar|split; [eauto using index_lwf|]].
  intros F B [_ P]; apply P; auto.
Qed.
Lemma levels_lift G d i n a : WfCtx G d i n -> WfCtx G (a::d) i (S n) ->
  LevelMap G d i n G (a::d) i (S n) (lift_idx 1 0).
Proof.
  intros W V; eapply level_map_ext; [exact (levels_ren _ _ _ _ _ _ _ W V (ren_tail d a))|].
  intros; apply lift_one.
Qed.

(** The extra clause is needed while deriving validity. It is discharged
    for arbitrary typed substitutions once validity has been proved. *)
Definition SubCtx G d i e r s :=
  (forall y, wf_raw (s y)) /\
  (forall y T, lookup_idx d y = Some T -> HasType G e i r (s y) (subst_idx s T)) /\
  forall y u, lookup_idx d y = Some (TLevelLt [] u) -> LvlLt G e i r (s y) (subst_idx s u).
Lemma levels_subst G d i n e r s : WfCtx G d i n -> WfCtx G e i r -> SubCtx G d i e r s ->
  LevelMap G d i n G e i r (subst_idx s).
Proof.
  intros W V [_ [_ R]]; constructor.
  - intros k K; induction K; simpl; rewrite ?tconcat_nil; eauto using LvlWf.
    apply (R _ _ H0).
  - intros X Y P; exists X, (fun y => eval_lvl X Y (s y)); split; [|eauto using eval_sub].
    split; [apply P|]; intros y u L K.
    rewrite <- (eval_sub _ _ _ _ _ (index_lwf _ _ _ _ W _ _ K) s).
    apply (R _ _ K); auto.
Qed.
Lemma sub_up G d i e r s a l :
  SubCtx G d i e r s -> WfDomAt G e i r (subst_idx s a) l ->
  SubCtx G (a::d) i (subst_idx s a::e) (S r) (up_sub s).
Proof.
  intros [W [R Q]] A; split; [|split].
  - intros [|y]; [apply (pstep_source _ _ (ps_bvar _))|apply wf_raw_ren_idx; auto].
  - intros [|y] T E; simpl in E.
    + injection E as <-; rewrite subst_lift; apply h_bvar; eauto using extend.
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as <-; rewrite subst_lift.
      pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ (R _ _ K) A) as P.
      rewrite (lift_one (s y)) in P; exact P.
  - intros [|y] u E; simpl in E.
    + injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
      rewrite subst_lift; eapply lvl_index; [eauto using extend|reflexivity].
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
      rewrite subst_lift; change (up_sub s (S y)) with (ren_idx S (s y)).
      rewrite <- lift_one; eapply map_lt; [eapply levels_lift; eauto using dom_ctx, extend|auto].
Qed.

Inductive SubOK : MorScope (nat -> tm) :=
| sub_ok sigma G d i n e r : WfCtx G e i r -> SubCtx G d i e r sigma ->
    SubOK sigma G d i n G e i r.

Lemma subst_mor : CtxMorFamily subst_idx (fun sigma _ => up_sub sigma) SubOK.
Proof.
  constructor; intros * H; destruct H as [sigma G d i n e r W R].
  refine {| mor_ctx := W;
            mor_levels := fun V => levels_subst _ _ _ _ _ _ _ V W R;
            mor_bind := subst_bind sigma;
            mor_prod := subst_prod sigma;
            mor_lift := fun _ => subst_lift sigma |}; try reflexivity.
  - intros a k A; constructor; eauto using extend, sub_up.
  - intros mode; constructor; [eauto using seal_ctx|].
    split; [apply R|split; intros y T K; discriminate].
  - intros y T K; simpl; rewrite tconcat_nil; exact (proj1 (proj2 R) _ _ K).
  - intros x T V L K; destruct (lookup_lvl_scope _ _ _ _ _ _ V K) as [_ [[N _] [C _]]].
    rewrite (subst_idx_lc0_id _ _ N C); apply h_fvar; auto.
  - apply conv_map; intros; apply pstep_subst_idx; auto; intros; apply pstep_refl, R.
  - intros; apply subst_idx_sub_idx0; intros; apply R.
  - intros mode m P; apply wf_seal in P as [N [C _]].
    simpl; now rewrite (subst_idx_lc0_id _ _ N C).
Qed.

Lemma cumul_subst_idx G d i n A B e r s : WfCtx G d i n -> WfCtx G e i r -> SubCtx G d i e r s ->
  Cumul G d i n A B -> Cumul G e i r (subst_idx s A) (subst_idx s B).
Proof. intros W V R C; eapply (mor_cumul subst_mor); [exact W|constructor; auto|exact C]. Qed.
Theorem Typing_subst_idx G d i n m T : HasType G d i n m T ->
  forall e r s, WfCtx G e i r -> SubCtx G d i e r s ->
    HasType G e i r (subst_idx s m) (subst_idx s T).
Proof. intros H e r s W R; eapply (proj1 (Typing_mor subst_mor)); [exact H|constructor; auto]. Qed.
Lemma dom_subst_idx G d i n a k e r s : WfDomAt G d i n a k ->
  WfCtx G e i r -> SubCtx G d i e r s -> WfDomAt G e i r (subst_idx s a) (subst_idx s k).
Proof. intros H W R; eapply (proj2 (Typing_mor subst_mor)); [exact H|constructor; auto]. Qed.

Lemma head_morphism_aux G d i n p a :
  HasType G d i n p a -> (forall u, a = TLevelLt [] u -> LvlLt G d i n p u) ->
  SubCtx G (a::d) i d n (head_sub p).
Proof.
  intros P D; pose proof (hastype_wfctx _ _ _ _ _ _ P) as W.
  split; [|split].
  - intros [|y]; [eapply hastype_wf_raw; eauto|apply (pstep_source _ _ (ps_bvar _))].
  - intros [|y] T E; simpl in E; rewrite <- sub_idx_0.
    + injection E as <-; rewrite sub_idx_lift_cancel; [exact P|apply (type_scope _ _ _ _ _ _ P)].
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as <-; rewrite sub_idx_lift_cancel; [apply h_bvar; auto|apply (index_scope _ _ _ _ W _ _ K)].
  - intros [|y] u E; simpl in E; rewrite <- sub_idx_0.
    + injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
      rewrite sub_idx_lift_cancel; [apply D; auto|apply (lvl_scope _ _ _ _ _ (proj1 (proj2 (D v eq_refl))))].
    + destruct (lookup_idx d y) eqn:K; [|discriminate].
      injection E as E; destruct (lift_level_inv _ _ E) as [v [-> ->]].
      rewrite sub_idx_lift_cancel; [eapply lvl_index; eauto|apply (lvl_scope _ _ _ _ _ (index_lwf _ _ _ _ W _ _ K))].
Qed.

(** Inclusion leaves terms and the index stack unchanged. *)
Inductive RebaseOK : MorScope unit :=
| rebase_ok G d i n F j : WfCtx F d j n -> Includes G i F j ->
    RebaseOK tt G d i n F d j n.

Lemma rebase_mor : CtxMorFamily (fun _ t => t) (fun _ _ => tt) RebaseOK.
Proof.
  constructor; intros * H; destruct H as [G d i n F j W E].
  refine {| mor_ctx := W;
            mor_levels := fun _ => levels_weaken _ d _ n _ _ E;
            mor_conv := fun _ _ C => C |}; try reflexivity.
  - intros a k A; constructor; eauto using extend.
  - intros []; constructor; simpl; eauto using wfctx_base, c_emp.
    intros x T L K; discriminate.
  - intros; apply h_bvar; auto.
  - intros x T V L K; destruct (E _ _ L K); auto using h_fvar.
Qed.

Lemma rebase G d i n m T : HasType G d i n m T ->
  forall F j, WfCtx F d j n -> Includes G i F j -> HasType F d j n m T.
Proof. intros H F j W R; eapply (proj1 (Typing_mor rebase_mor)); [exact H|constructor; auto]. Qed.
Lemma dom_rebase G d i n a k F j : WfDomAt G d i n a k ->
  WfCtx F d j n -> Includes G i F j -> WfDomAt F d j n a k.
Proof. intros H W R; eapply (proj2 (Typing_mor rebase_mor)); [exact H|constructor; auto]. Qed.
Lemma rebase_ctx G d i n : WfCtx G d i n ->
  forall F j, WfCtx F [] j 0 -> Includes G i F j -> WfCtx F d j n.
Proof. induction 1; intros; eauto using c_idx, dom_rebase. Qed.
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


Lemma level_valid G d i n : WfCtx G d i n -> forall x a, lookup_lvl G x = Some a ->
  WfDom G d i n a.
Proof.
  intros W; induction W; intros x T K; [discriminate| | |].
  - destruct (IHW _ _ K) as [l M]; exists l; eapply dom_rebase; [exact M|auto using c_pad|].
    intros y a L Q; split; auto; unfold d_lt in *; rewrite d_diff_shift_left; lia.
  - assert (V := c_lvl _ _ _ _ W H); simpl in K; destruct (d_eqb x i).
    + injection K as <-; eexists; eauto using dom_rebase, incl_ext.
    + destruct (IHW _ _ K) as [s M]; exists s; eauto using dom_rebase, incl_ext.
  - destruct (IHW _ _ K) as [s M].
    destruct (lookup_lvl_scope _ _ _ _ _ _ W K) as [_ [_ [C _]]].
    specialize (dom_ren_idx _ _ _ _ _ _ _ _ _ M (extend _ _ _ _ _ _ H) (ren_tail d B)) as L.
    rewrite (ren_lc0 S T C) in L; eexists; exact L.
Qed.
Lemma lvl_outer G d i n x u : WfCtx G d i n -> lookup_lvl G x = Some (TLevelLt [] u) ->
  LvlLt G d i n (TFVar [] x) u.
Proof.
  intros W K; pose proof (wfctx_base _ _ _ _ W) as V.
  destruct (level_valid _ _ _ _ V _ _ K) as [k M].
  pose proof (proj1 (proj2 (dom_level _ _ _ _ _ _ M))) as U.
  destruct (level_entry _ _ _ _ W _ _ K) as [L _].
  split; [eauto using lw_fvar|split].
  - rewrite <- (ren_idx_id u (fun y => y)) by reflexivity; eapply ren_wf; eauto; intros y T E; discriminate.
  - intros F B [P _]; rewrite (eval_closed _ _ _ U F B (fun _ => ord_zero)); eauto.
Qed.

(** Extending an assignment by zero uses positivity at precisely the
    new entry. This also lets us restrict cumulativity at local seals. *)
Lemma valid_zero_idx G d i n : WfCtx G d i n -> forall F,
  (forall x u, d_lt x i -> lookup_lvl G x = Some (TLevelLt [] u) ->
     ord_lt (F x) (eval_lvl F (fun _ => ord_zero) u)) ->
  ValidVal G d i n F (fun _ => ord_zero).
Proof.
  induction 1; intros F P; try solve [split; auto; intros; discriminate].
  destruct (IHWfCtx F P) as [Q R]; split; auto.
  intros [|y] u L K; simpl in K.
  - injection K as K; destruct (lift_level_inv _ _ K) as [v [-> ->]].
    destruct (dom_level _ _ _ _ _ _ H0) as [_ [V Dv]].
    rewrite lift_one, (eval_ren _ _ _ _ _ V); apply Dv; split; auto.
  - destruct (lookup_idx d y) eqn:E; [|discriminate].
    injection K as K; destruct (lift_level_inv _ _ K) as [v [-> ->]].
    rewrite lift_one, (eval_ren _ _ _ _ _ (index_lwf _ _ _ _ H _ _ E)).
    eapply R; eauto; lia.
Qed.
Lemma valid_zero G d i n : WfCtx G d i n ->
  ValidVal G d i n (fun _ => ord_zero) (fun _ => ord_zero).
Proof.
  induction 1; apply valid_zero_idx; eauto using WfCtx;
    intros x u L E; try discriminate.
  - apply (proj1 IHWfCtx x u); [eapply level_entry; eauto|auto].
  - simpl in E; destruct (d_eqb x i).
    + injection E as ->; apply (dom_level _ _ _ _ _ _ H0); auto.
    + apply (proj1 IHWfCtx x u); [eapply level_entry; eauto|auto].
  - apply (proj1 IHWfCtx x u); auto.
Qed.
Theorem lvl_lt_irrefl G d i n k : WfCtx G d i n -> ~ LvlLt G d i n k k.
Proof.
  intros W [_ [_ P]]; specialize (P _ _ (valid_zero _ _ _ _ W)).
  unfold ord_lt, ord_le, ord_succ in P; simpl in P; lia.
Qed.

Theorem lim_lt_lim G d i n t1 t2 : WfCtx G d i n -> t1 < t2 ->
  LvlLt G d i n (TLim [] t1) (TLim [] t2).
Proof. intros; split; [constructor|split; [constructor|]]; intros; left; assumption. Qed.
Theorem lim_plus_lt_next G d i n t m : WfCtx G d i n ->
  LvlLt G d i n (lim_plus t m) (TLim [] (S t)).
Proof.
  intros; split; [apply lim_plus_wf|split; [constructor|]].
  intros; rewrite eval_lim_plus; left; apply Nat.lt_succ_diag_r.
Qed.

Lemma bounded_vars G d i n : WfCtx G d i n ->
  (forall y u, y < n -> lookup_idx d y = Some (TLevelLt [] u) -> Bounded G d i n (TBVar [] y)) ->
  (forall x u, d_lt x i -> lookup_lvl G x = Some (TLevelLt [] u) -> Bounded G d i n (TFVar [] x)) ->
  forall k, LvlWf G d i n k -> Bounded G d i n k.
Proof.
  intros W P Q k K; induction K; eauto.
  - exists t; apply lvl_le_refl, lw_lim.
  - destruct IHK as [t R]; exists (S t).
    eapply lvl_le_trans; [apply lvl_le_succ_mono, R|].
    apply lvl_lt_le, (lim_plus_lt_next _ _ _ _ t 1 W).
Qed.
Lemma lvl_upper_bound G d i n : WfCtx G d i n -> forall k, LvlWf G d i n k -> Bounded G d i n k.
Proof.
  intros W; induction W; apply bounded_vars; try solve [eauto using WfCtx];
    intros z u L K; try discriminate.
  - assert (E : Includes G i G (d_shift i (Z.of_nat r))).
    { intros x a X A; split; auto; unfold d_lt in *; rewrite d_diff_shift_left; lia. }
    apply (bounded_map _ _ _ _ _ _ _ _ _ _ (levels_weaken _ [] _ 0 _ _ E)); auto.
    eapply IHW, lw_fvar; [eapply level_entry; eauto|eauto].
  - pose proof (levels_weaken _ [] _ 0 _ _ (incl_ext G i A)) as R.
    pose proof (lvl_outer _ _ _ _ _ _ (c_lvl _ _ _ _ W H) K) as U.
    simpl in K; destruct (d_eqb z i).
    + injection K as ->; destruct (IHW u (proj1 (proj2 (dom_level _ _ _ _ _ _ H)))) as [m P].
      exists m; eapply lvl_le_trans; [apply lvl_lt_le, U|exact (map_le _ _ _ _ _ _ _ _ _ _ _ R P)].
    + apply (bounded_map _ _ _ _ _ _ _ _ _ _ R); auto.
      eapply IHW, lw_fvar; [eapply level_entry; eauto|eauto].
  - pose proof (extend _ _ _ _ _ _ H) as V.
    pose proof (levels_lift _ _ _ _ _ W V) as R.
    pose proof (lvl_index _ _ _ _ _ _ V K) as U.
    destruct z; simpl in K.
    + injection K as K; destruct (lift_level_inv _ _ K) as [v [-> ->]].
      destruct (IHW v (proj1 (proj2 (dom_level _ _ _ _ _ _ H)))) as [m P].
      exists m; eapply lvl_le_trans; [apply lvl_lt_le, U|].
      exact (map_le _ _ _ _ _ _ _ _ _ _ _ R P).
    + destruct (lookup_idx d z) eqn:E; [|discriminate].
      injection K as K; destruct (lift_level_inv _ _ K) as [v [-> ->]].
      destruct (IHW _ (index_lwf _ _ _ _ W _ _ E)) as [m P].
      exists m; eapply lvl_le_trans; [apply lvl_lt_le, U|].
      exact (map_le _ _ _ _ _ _ _ _ _ _ _ R P).
  - exact (bounded_map _ _ _ _ _ _ _ _ _ _ (levels_lift _ _ _ _ _ W (extend _ _ _ _ _ _ H))
      (fun _ => eq_refl) (IHW _ (lw_fvar G d i n z u L K))).
Qed.
Lemma lvl_common G d i n k l : WfCtx G d i n -> LvlWf G d i n k -> LvlWf G d i n l ->
  exists m, LvlLe G d i n k (TLim [] m) /\ LvlLe G d i n l (TLim [] m).
Proof.
  intros W K L; destruct (lvl_upper_bound _ _ _ _ W _ K) as [x X],
    (lvl_upper_bound _ _ _ _ W _ L) as [y Y].
  exists (Nat.max x y); split; eauto using lvl_le_trans, lim_le, Nat.le_max_l, Nat.le_max_r.
Qed.
Lemma lvl_outer_bound G d i n a k : WfCtx G (a::d) i (S n) -> LvlWf G (a::d) i (S n) k ->
  exists l, LvlWf G d i n l /\ LvlLe G (a::d) i (S n) k (lift_idx 1 0 l).
Proof.
  intros W K; destruct (lvl_upper_bound _ _ _ _ W _ K) as [m P].
  exists (TLim [] m); split; [constructor|exact P].
Qed.

Lemma universe_type G d i n k : WfCtx G d i n -> LvlWf G d i n k ->
  HasType G d i n (TU [] k) (TU [] (TSucc [] k)).
Proof. auto using h_univ, lvl_lt_succ. Qed.
Lemma universe_dom G d i n k : WfCtx G d i n -> LvlWf G d i n k -> WfDom G d i n (TU [] k).
Proof. intros; eexists; eauto using dom_at_ty, universe_type. Qed.
Lemma cumul_le G d i n a k l : HasType G d i n a (TU [] k) -> LvlLe G d i n k l ->
  HasType G d i n a (TU [] l).
Proof.
  intros M R; pose proof (hastype_wfctx _ _ _ _ _ _ M) as W.
  pose proof (universe_type _ _ _ _ _ W (proj1 (proj2 R))) as U.
  eapply ty_cumul; [exact M|eapply cum_u; [|exact R|]|exact U];
    apply conv_refl; eauto using hastype_wf_raw; apply (type_scope _ _ _ _ _ _ M).
Qed.
Lemma dom_raise G d i n a k l : WfDomAt G d i n a k -> LvlLe G d i n k l -> WfDomAt G d i n a l.
Proof. destruct 1; intros R; [eauto using dom_at_ty, cumul_le|apply dom_at_lvl; auto; apply R]. Qed.
Lemma product_form G d i n a b k l : WfDomAt G d i n a k -> LvlWf G d i n k ->
  HasType G (a::d) i (S n) b (TU [] l) -> LvlWf G (a::d) i (S n) l ->
  exists s, HasType G d i n (prod1 a b) (TU [] s).
Proof.
  intros A K B L; pose proof (extend _ _ _ _ _ _ A) as V.
  destruct (lvl_outer_bound _ _ _ _ _ _ V L) as [p [P Q]].
  pose proof (dom_ctx _ _ _ _ _ _ A) as W.
  destruct (lvl_common _ _ _ _ _ _ W K P) as [m [R S]].
  exists (TLim [] m); apply h_prod; [eauto using dom_raise|].
  eapply cumul_le; [exact B|eapply lvl_le_trans; [exact Q|]].
  exact (map_le _ _ _ _ _ _ _ _ _ _ _ (levels_lift _ _ _ _ _ W V) S).
Qed.
Lemma valid_univ G d i n k : WfDom G d i n (TU [] k) -> LvlWf G d i n k.
Proof. intros [s A]; inversion A; subst; eauto using univ_wf. Qed.
Lemma valid_pi G d i n a b : WfDom G d i n (prod1 a b) ->
  exists k, WfDomAt G d i n a k /\ HasType G (a::d) i (S n) b (TU [] (lift_idx 1 0 k)).
Proof.
  intros [s A]; eapply product_inv, dom_univ; [exact A|].
  unfold prod1, pi_act, mk_pi; intros; destruct b; try discriminate; destruct phi; discriminate.
Qed.
Definition ValidTyping G d i n m T := WfDom G d i n T /\
  (forall u, T = TLevelLt [] u -> LvlLt G d i n m u).
Lemma valid_ty G d i n m T k : HasType G d i n T (TU [] k) -> ValidTyping G d i n m T.
Proof.
  intros H; split; [exists k; auto using dom_at_ty|].
  intros u E; subst; exfalso; eapply nonfibrant_levellt; eauto.
Qed.
Lemma validity G d i n m T : HasType G d i n m T -> ValidTyping G d i n m T.
Proof.
  induction 1 using typing_ind with (P:=fun G d i n m T _ => ValidTyping G d i n m T)
    (P0:=fun G d i n _ k _ => LvlWf G d i n k).
  - split; [eauto using index_valid|intros u ->; eauto using lvl_index].
  - split; [eauto using level_valid|intros u ->; eauto using lvl_outer].
  - split; [|intros v E; injection E as ->; auto].
    exists k; apply dom_at_lvl; [exact w|eapply lvl_le_lt_trans; [apply lvl_zero_le; exact (proj1 l)|exact l]|apply l].
  - eapply valid_ty, universe_type; [auto|apply l0].
  - destruct (product_form _ _ _ _ _ _ _ _ w IHHasType1 H
      (valid_univ _ _ _ _ _ (proj1 IHHasType2))) as [s S]; eauto using valid_ty.
  - eapply valid_ty, universe_type; eauto using dom_ctx.
  - destruct (valid_pi _ _ _ _ _ _ (proj1 IHHasType1)) as [s [A B]].
    pose proof (Typing_subst_idx _ _ _ _ _ _ B _ _ _ (hastype_wfctx _ _ _ _ _ _ H0)
      (head_morphism_aux _ _ _ _ _ _ H0 (proj2 IHHasType2))) as U.
    rewrite sub_idx_0; exact (valid_ty _ _ _ _ _ _ _ U).
  - destruct s; simpl in *; eauto using valid_ty, weaken_closed, unbox_in.
  - eauto using valid_ty.
  - apply valid_univ, IHHasType.
  - auto.
Qed.
Theorem type_validity G d i n m T : HasType G d i n m T -> WfDom G d i n T.
Proof. apply validity. Qed.
Theorem hastype_levellt_iff G d i n p u :
  HasType G d i n p (TLevelLt [] u) <-> WfCtx G d i n /\ LvlLt G d i n p u.
Proof.
  split; [intros M; split; [eauto using hastype_wfctx|apply (proj2 (validity _ _ _ _ _ _ M)); auto]|].
  intros []; auto using h_lvl.
Qed.
Corollary inhabited_levellt G d i n u : WfDom G d i n (TLevelLt [] u) ->
  HasType G d i n (TZero []) (TLevelLt [] u).
Proof. intros [s V]; apply h_lvl; eauto using dom_ctx, dom_level. Qed.
Corollary no_level_codomain G d i n f a u : ~ HasType G d i n f (prod1 a (TLevelLt [] u)).
Proof.
  intros M; destruct (valid_pi _ _ _ _ _ _ (type_validity _ _ _ _ _ _ M)) as [k [_ B]].
  eapply nonfibrant_levellt; exact B.
Qed.
Lemma dom_wf G d i n a k : WfDomAt G d i n a k -> LvlWf G d i n k.
Proof. destruct 1; eauto using valid_univ, type_validity. Qed.
Lemma form_product G d i n a b k l : WfDomAt G d i n a k ->
  HasType G (a::d) i (S n) b (TU [] l) -> exists s, HasType G d i n (prod1 a b) (TU [] s).
Proof. intros; eapply product_form; eauto using dom_wf, valid_univ, type_validity. Qed.
Lemma head_morphism G d i n p a : HasType G d i n p a -> SubCtx G (a::d) i d n (head_sub p).
Proof. intros H; eapply head_morphism_aux; [auto|apply (validity _ _ _ _ _ _ H)]. Qed.
Theorem hastype_sub_idx G d i n p a m T :
  HasType G d i n p a -> HasType G (a::d) i (S n) m T ->
  HasType G d i n (sub_idx p 0 m) (sub_idx p 0 T).
Proof.
  intros; rewrite !sub_idx_0; eapply Typing_subst_idx; eauto using head_morphism, hastype_wfctx.
Qed.
Corollary hastype_type_scope G d i n m T : HasType G d i n m T ->
  wf_raw T /\ lc_at n T /\ lvl_below i T.
Proof. intros M; destruct (type_validity _ _ _ _ _ _ M); eauto using dom_scope. Qed.

Lemma typed_raw G d i n m T : HasType G d i n m T -> Conv m m.
Proof. eauto using conv_refl, hastype_wf_raw. Qed.
Lemma pi_valid G d i n m a b : HasType G d i n m (prod1 a b) ->
  exists k, WfDomAt G d i n a k /\ HasType G (a::d) i (S n) b (TU [] (lift_idx 1 0 k)).
Proof. eauto using valid_pi, type_validity. Qed.

(** A bound may occur as a domain, but cannot be exposed by computation
    of a typed term. This invariant breaks the dependency between domain
    conversion in beta and preservation. Prefixes do not affect it. *)
Fixpoint admissible t : Prop :=
  match t with
  | TUOp _ op _ => op <> ULevelLt
  | TApp _ m p => admissible m /\ admissible p
  | TSeal _ _ m => admissible m
  | _ => True
  end.
Lemma adm_bind a b : admissible (bind a b) = admissible b.
Proof. destruct b; reflexivity. Qed.
Lemma adm_prod a b : admissible (prod1 a b).
Proof. destruct b; simpl; auto; destruct phi; exact I. Qed.
Lemma typed_adm G d i n m T : HasType G d i n m T -> admissible m.
Proof.
  induction 1; rewrite ?adm_bind; simpl; auto using adm_prod; try discriminate.
  destruct H0 as [K _]; inversion K; simpl; auto; discriminate.
Qed.
Lemma adm_peel t b : peel1 t = Some b -> admissible t -> admissible b.
Proof.
  revert b; induction t; destruct phi; simpl; intros z E; try discriminate;
    try solve [injection E as <-; auto]; eauto.
Qed.
Lemma adm_prefix phi t : admissible (tconcat phi t) = admissible t.
Proof. destruct t; auto. Qed.
Lemma adm_lift t : admissible t -> forall m k, admissible (lift_idx m k t).
Proof.
  unfold lift_idx; intros A m k; generalize (lift_ren m k); revert A.
  induction t; simpl; intros; auto.
  split; [apply IHt1|apply IHt2]; tauto.
Qed.
Lemma adm_sub p : admissible p -> forall t k, admissible t -> admissible (sub_idx p k t).
Proof.
  intros P t; induction t; intros j; unfold sub_idx; simpl; auto; try tauto.
  - rewrite adm_prefix, upn_sub_single_sub; unfold single_sub.
    destruct (y <? length phi + j), (y =? length phi + j); simpl; auto using adm_lift.
  - rewrite !sub_idx_under; intros []; split; auto.
  - unfold mk_pi; destruct (subst_idx _ t2); simpl; auto; destruct phi0; auto.
Qed.
Lemma adm_pres : preserves pstep admissible.
Proof.
  intros t u P R; revert P; induction R; rewrite ?adm_bind; simpl in *; auto using adm_prod;
    try tauto.
  intros [M P]; apply adm_sub; eauto using adm_peel.
Qed.

Lemma dom_bound_eq G d i n A u : WfDom G d i n A -> LvlWf G d i n u ->
  Conv A (TLevelLt [] u) -> A = TLevelLt [] u.
Proof.
  intros [k Dv] U C; destruct (conv_join _ _ C) as [w [_ [P Q]]].
  rewrite (normal_steps _ (bound_normal _ _ _ _ _ U) _ Q) in P.
  destruct Dv.
  - pose proof (rt_preserves adm_pres _ _ (typed_adm _ _ _ _ _ _ H) P) as E.
    exfalso; apply E; auto.
  - symmetry; exact (normal_steps _ (bound_normal _ _ _ _ _ (proj1 (proj2 H0))) _ P).
Qed.
Lemma convert_dom G d i n m A B k :
  HasType G d i n m A -> Cumul G d i n A B -> WfDomAt G d i n B k -> HasType G d i n m B.
Proof.
  intros M C V; destruct V; [eauto using ty_cumul|].
  replace (TLevelLt [] u) with A; auto.
  eapply dom_bound_eq; [eauto using type_validity|exact (proj1 (proj2 H0))|].
  inversion C; subst; auto; apply conv_uop_inj in H4 as [Q _]; discriminate.
Qed.
Lemma typed_cumul G d i n m u A B :
  HasType G d i n m A -> HasType G d i n u B -> Cumul G d i n A B -> HasType G d i n m B.
Proof. intros M U C; destruct (type_validity _ _ _ _ _ _ U); eauto using convert_dom. Qed.
Lemma typed_conv G d i n m u A B :
  HasType G d i n m A -> HasType G d i n u B -> Conv A B -> HasType G d i n m B.
Proof. eauto using typed_cumul, cum_conv. Qed.
Lemma sub_ctx G d i e r s : (forall y, wf_raw (s y)) ->
  (forall y T, lookup_idx d y = Some T -> HasType G e i r (s y) (subst_idx s T)) ->
  SubCtx G d i e r s.
Proof.
  intros W R; split; [auto|split; auto]; intros y u L.
  apply (proj1 (hastype_levellt_iff _ _ _ _ _ _) (R _ _ L)).
Qed.
Lemma change_domain G d i n a b m T l :
  HasType G (a::d) i (S n) m T -> WfDomAt G d i n b l ->
  Conv a b -> HasType G (b::d) i (S n) m T.
Proof.
  intros M B C; pose proof (hastype_wfctx _ _ _ _ _ _ M) as W.
  pose proof (extend _ _ _ _ _ _ B) as V.
  rewrite <- (subst_vars m (hastype_wf_raw _ _ _ _ _ _ M)),
          <- (subst_vars T (proj1 (type_scope _ _ _ _ _ _ M))).
  eapply Typing_subst_idx; eauto; apply sub_ctx; [intros; apply (pstep_source _ _ (ps_bvar _))|].
  intros y U K; rewrite subst_vars by apply (index_scope _ _ _ _ W _ _ K).
  destruct y; simpl in K; [injection K as <-|apply h_bvar; auto].
  inversion W; subst.
  eapply convert_dom; [apply h_bvar; [exact V|reflexivity]|apply cum_conv, conv_lift_idx, conv_sym, C|].
  rewrite lift_one; eapply dom_ren_idx; eauto using ren_tail.
Qed.
Lemma bind_elim G d i n a u x b :
  HasType G d i n (bind a u) (prod1 x b) -> HasType G (x::d) i (S n) u b.
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [X B]].
  apply generation in M; rewrite view_bind in M.
  destruct M as [l [U [s [A [_ [V C]]]]]]; apply cumul_pi_inv in C; destruct C.
  eapply ty_cumul; [eapply change_domain; eauto|apply cum_conv; eauto|exact B].
Qed.

Lemma seal_payload s G d i n m T : WfCtx G d i n ->
  HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m T -> HasType G d i n m T.
Proof. destruct s; [apply weaken_closed|apply unbox_in]. Qed.

Lemma seal_out G d i n s m T : HasType G d i n (TSeal s [] m) T -> HasType G d i n m T.
Proof.
  intros M; destruct (generation _ _ _ _ _ _ M) as [U [k [_ [V C]]]].
  eapply typed_cumul; [eapply (seal_payload s); [eapply hastype_wfctx; exact M|exact V]|exact M|auto].
Qed.
Lemma peel_typed m G d i n x b u : HasType G d i n m (prod1 x b) ->
  peel1 m = Some u -> HasType G (x::d) i (S n) u b.
Proof.
  induction m using tm_ind; destruct phi; intros M E; try discriminate;
    try (injection E as <-; eapply bind_elim; exact M).
  apply IHm; eauto using seal_out.
Qed.
Definition Pres m u := forall G d i n T, HasType G d i n m T -> HasType G d i n u T.
Lemma pres_id t : Pres t t.
Proof. unfold Pres; auto. Qed.

Lemma pres_uop op k l :
  (forall G d i n, LvlWf G d i n k -> l = k) -> Pres (TUOp [] op k) (TUOp [] op l).
Proof.
  intros Dv G d i n T M; pose proof (generation _ _ _ _ _ _ M) as V.
  destruct op; simpl in V; [|destruct V as [u [[K _] _]]|contradiction];
    replace l with k; auto; symmetry; eauto.
Qed.
Lemma pres_domain a b : Pres a b -> Stable a b ->
  forall G d i n k, WfDomAt G d i n a k -> WfDomAt G d i n b k.
Proof.
  intros P R G d i n k A; destruct A; [apply dom_at_ty; auto|].
  rewrite (R _ _ _ _ _ (proj1 (proj2 H0)) eq_refl); auto using dom_at_lvl.
Qed.
Lemma pres_bind a a' u u' : Pres a a' -> Pres u u' -> Stable a a' ->
  (wf_raw a -> Conv a a') -> Pres (bind a u) (bind a' u').
Proof.
  intros F K Dv C G d i n T M; pose proof (generation _ _ _ _ _ _ M) as V.
  rewrite view_bind in V; destruct V as [l [B [s [A [R [U E]]]]]].
  specialize (C (proj1 (dom_scope _ _ _ _ _ _ A))).
  pose proof (pres_domain _ _ F Dv _ _ _ _ _ A) as A'.
  eapply typed_cumul; [|exact M|eapply cumul_conv_l; [|exact E]].
  - eapply h_bind; [exact A'|eapply change_domain; [exact R|exact A'|auto]|].
    eapply change_domain; [apply K, U|exact A'|auto].
  - apply conv_prod; auto using conv_sym; eauto using typed_raw.
Qed.
Lemma pres_prod a a' b b' : Pres a a' -> Pres b b' -> Stable a a' ->
  (wf_raw a -> Conv a a') -> Pres (prod1 a b) (prod1 a' b').
Proof.
  intros F K Dv C G d i n T M; pose proof (generation _ _ _ _ _ _ M) as V.
  rewrite view_prod in V; destruct V as [l [A [B E]]].
  pose proof (pres_domain _ _ F Dv _ _ _ _ _ A) as A'.
  eapply typed_cumul; [|exact M|exact E].
  apply h_prod; [exact A'|eapply change_domain; [apply K, B|exact A'|apply C, (dom_scope _ _ _ _ _ _ A)]].
Qed.
Lemma pres_app m p m' p' u : Pres m m' -> Pres p p' -> (wf_raw p -> Conv p p') ->
  (forall G d i n a b, HasType G d i n m' (prod1 a b) -> HasType G d i n p' a ->
    HasType G d i n u (sub_idx p' 0 b)) -> Pres (TApp [] m p) u.
Proof.
  intros F K C R G d i n T M; pose proof (generation _ _ _ _ _ _ M) as [a [b [N [P E]]]].
  eapply typed_cumul; [eapply R; [apply F, N|apply K, P]|exact M|].
  eapply cumul_conv_l; [apply conv_sub_idx; [apply conv_sym, C; eauto using hastype_wf_raw|]|exact E].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [? [_ B]]; eauto using typed_raw.
Qed.
Lemma pres_seal s m u : Pres m u -> Pres (TSeal s [] m) (TSeal s [] u).
Proof.
  intros F G d i n T M; destruct (generation _ _ _ _ _ _ M) as [U [k [S [N E]]]].
  eapply typed_cumul; [eapply h_seal; [eapply hastype_wfctx; exact M|exact S|apply F, N]|exact M|auto].
Qed.

Lemma parallel_pres m u : pstep m u -> Pres m u.
Proof.
  induction 1; try apply pres_id.
  - apply pres_uop; eauto using lvl_normal.
  - apply pres_bind; auto using pstep_conv, stable_par.
  - apply pres_prod; auto using pstep_conv, stable_par.
  - eapply pres_app; eauto using pstep_conv, h_app.
  - eapply pres_app; [exact IHpstep1|exact IHpstep2|auto using pstep_conv|].
    intros; eapply hastype_sub_idx; eauto using peel_typed.
  - auto using pres_seal.
  - intros G d i n T M; apply IHpstep; eauto using seal_out.
Qed.
Theorem subject_reduction_pstep G d i n m T u :
  HasType G d i n m T -> pstep m u -> HasType G d i n u T.
Proof. intros M E; apply (parallel_pres _ _ E), M. Qed.
Theorem subject_reduction_msteps G d i n m T u :
  HasType G d i n m T -> msteps m u -> HasType G d i n u T.
Proof. intros M E; induction E; eauto using subject_reduction_pstep. Qed.

Lemma dom_steps G d i n a k b : WfDomAt G d i n a k -> msteps a b -> WfDomAt G d i n b k.
Proof.
  destruct 1; intros P; [eauto using dom_at_ty, subject_reduction_msteps|].
  rewrite (normal_steps _ (bound_normal _ _ _ _ _ (proj1 (proj2 H0))) _ P); auto using dom_at_lvl.
Qed.
Lemma reduce_type G d i n m T U : HasType G d i n m T -> msteps T U -> HasType G d i n m U.
Proof.
  intros M R; destruct (type_validity _ _ _ _ _ _ M) as [s V].
  eapply convert_dom; [exact M|apply cum_conv|eapply dom_steps; eauto].
  eapply rt_rst; [apply pstep_preserves|apply (type_scope _ _ _ _ _ _ M)|exact R].
Qed.
Lemma exposed_level G d i n F e j r T k : WfDom F e j r T -> LvlWf G d i n k ->
  Conv T (TU [] k) -> LvlWf F e j r k.
Proof.
  intros [s V] K C; pose proof (dom_steps _ _ _ _ _ _ _ V (to_universe _ _ _ _ _ _ K C)).
  eapply valid_univ; eexists; eauto.
Qed.
Lemma restrict_le G d i n F j k l : WfCtx G d i n ->
  ((F = G /\ j = i) \/ (F = lctx_emp /\ j = d0)) ->
  LvlWf F [] j 0 k -> LvlWf F [] j 0 l -> LvlLe G d i n k l -> LvlLe F [] j 0 k l.
Proof.
  intros W E K L [_ [_ P]]; split; [auto|split; auto].
  intros X Y [V _]; destruct E as [[-> ->]|[-> ->]].
  - rewrite (eval_closed _ _ _ K X Y (fun _ => ord_zero)), (eval_closed _ _ _ L X Y (fun _ => ord_zero)).
    apply P; auto using valid_zero_idx.
  - specialize (P _ _ (valid_zero _ _ _ _ W)).
    rewrite (eval_empty _ K X Y (fun _ => ord_zero) (fun _ => ord_zero)), (eval_empty _ L X Y (fun _ => ord_zero) (fun _ => ord_zero)); exact P.
Qed.
Lemma restrict_cumul G d i n F j A B : WfCtx G d i n ->
  ((F = G /\ j = i) \/ (F = lctx_emp /\ j = d0)) ->
  WfDom F [] j 0 A -> WfDom F [] j 0 B ->
  Cumul G d i n A B -> Cumul F [] j 0 A B.
Proof.
  intros W E V U R; destruct R; [auto using cum_conv|].
  eapply cum_u; [exact H| |exact H1].
  destruct H0 as [K [L P]]; eapply restrict_le; [exact W|exact E| | |repeat split; auto];
    eauto using exposed_level, conv_sym.
Qed.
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
  - eauto using reduce_type.
  - apply pi_injective; eauto using conv_sym, conv_trans.
Qed.
Definition Applies m := forall G d i n p a b, tm_len m > 0 ->
  HasType G d i n m (prod1 a b) -> HasType G d i n p a ->
  HasType G d i n (apply_at m p) (sub_idx p 0 b).

Lemma fold_payload G d i n F j m p U V a b q :
  WfCtx G d i n -> ((F = G /\ j = i) \/ (F = lctx_emp /\ j = d0)) ->
  Applies m -> tm_len m > 0 ->
  HasType F [] j 0 m U -> Cumul G d i n U (prod1 a b) ->
  HasType F [] j 0 p V -> Cumul G d i n V a -> Conv q p ->
  exists T s, HasType F [] j 0 T (TU [] s) /\ HasType F [] j 0 (apply_at m p) T /\ Conv T (sub_idx q 0 b).
Proof.
  intros W J Dv L M E P C Q; apply cumul_to_pi in E.
  destruct (expose_product _ _ _ _ _ _ _ _ M E) as [x [y [N [X Y]]]].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [r [A B]].
  assert (Z : HasType F [] j 0 p x).
  { eapply convert_dom; [exact P| |exact A].
    eapply restrict_cumul; [exact W|auto|eauto using type_validity|eexists; exact A|].
    eauto using cumul_conv_r, conv_sym. }
  exists (sub_idx p 0 y), (sub_idx p 0 (lift_idx 1 0 r)); split.
  - exact (hastype_sub_idx _ _ _ _ _ _ _ _ Z B).
  - split; [eapply Dv; eauto|apply conv_sub_idx; auto using conv_sym].
Qed.
Lemma apply_bind a m p : apply_at (bind a m) p = sub_idx p 0 m.
Proof. destruct m; simpl; fold_all; reflexivity. Qed.
Lemma applies_bind a m : Applies (bind a m).
Proof.
  intros G d i n p x b L M P; rewrite apply_bind.
  eapply hastype_sub_idx; [exact P|eapply bind_elim; exact M].
Qed.
Lemma applies_seal s m : Applies m -> Applies (TSeal s [] m).
Proof.
  intros F G d i n p a b L M P.
  specialize (F G d i n p a b L (seal_out _ _ _ _ _ _ _ M) P) as U.
  cbn [apply_at]; destruct p; try exact U.
  destruct phi; [|exact U].
  destruct (seal_mode_eqb s m0) eqn:E; [|exact U].
  apply seal_mode_eqb_eq in E; subst m0.
  destruct (generation _ _ _ _ _ _ M) as [X [r [_ [N Dv]]]].
  destruct (generation _ _ _ _ _ _ P) as [Y [t [_ [R C]]]].
  destruct (proj1 (wf_seal s p) (hastype_wf_raw _ _ _ _ _ _ P)) as [B [K J]].
  destruct (fold_payload _ _ _ _ _ _ _ _ _ _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M)
    (seal_env_cases s G i) F L N Dv R C (conv_seal_out s _ (wf_closed _ B K) K J))
    as [T [k [A [Z Q]]]].
  eapply typed_conv; [eapply h_seal; [eapply hastype_wfctx; exact M|exact A|exact Z]|exact (h_app _ _ _ _ _ _ _ _ M P)|auto].
Qed.
Lemma applies_all u : Applies u.
Proof.
  induction u; destruct phi as [|hd q];
    try solve [intros g e j r v s z L; inversion L].
  - exact (applies_bind hd (TBVar q y)).
  - exact (applies_bind hd (TFVar q x)).
  - exact (applies_bind hd (TApp q u1 u2)).
  - exact (applies_bind hd (TLvl q l)).
  - exact (applies_bind hd (TUOp q op u)).
  - exact (applies_bind hd (TPi q u1 psi u2)).
  - apply applies_seal; auto.
  - exact (applies_bind hd (TSeal m q u)).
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
  - intros G d i n T M; eauto using seal_out.
  - apply pres_bind; eauto using pres_id, step_conv, stable_step.
  - apply pres_bind; auto using pres_id, conv_refl, stable_id.
  - apply pres_prod; eauto using pres_id, step_conv, stable_step.
  - apply pres_prod; auto using pres_id, conv_refl, stable_id.
  - eapply pres_app; [exact IHstep|apply pres_id|apply conv_refl|eauto using h_app].
  - eapply pres_app; [apply pres_id|exact IHstep|eauto using step_conv|eauto using h_app].
  - apply pres_uop; intros; exfalso; eapply lvl_no_step; eauto.
  - auto using pres_seal.
Qed.
Theorem subject_reduction_step G d i n m T u :
  HasType G d i n m T -> step m u -> HasType G d i n u T.
Proof. intros M E; apply (single_pres _ _ E), M. Qed.

(** Opening only replaces a variable by a variable. In particular it
    reflects parallel reduction, including the original-redex test. *)
Definition Preimage i k t h :=
  match h with
  | Atom => True
  | Unary op a => exists x, t = TUOp [] op x /\ opening i k x = a
  | Binder a b => exists x y, t = bind x y /\ opening i k x = a /\ opening i (S k) y = b
  | Product a b => exists x y, t = prod1 x y /\ opening i k x = a /\ opening i (S k) y = b
  | Application a b => exists x y, t = TApp [] x y /\ opening i k x = a /\ opening i k y = b
  | Seal s a => t = TSeal s [] a /\ wf_raw a
  end.
Lemma opening_view i k t : wf_raw t -> Preimage i k t (view (opening i k t)).
Proof.
  intros W; generalize (pstep_refl _ W); generalize t at 2; intros u R; destruct R;
    rewrite ?opening_bind, ?opening_prod, ?view_bind, ?view_prod;
    try solve [simpl; eauto using pstep_source].
  rewrite opening_bvar; destruct (y <? k), (y =? k); exact I.
Qed.
Lemma opening_peel i k t : wf_raw t ->
  peel1 (opening i k t) = option_map (opening i (S k)) (peel1 t).
Proof.
  intros W; destruct (peel1 t) eqn:E.
  - unfold opening, sub_idx; rewrite (peel_subst _ _ _ W E).
    simpl; f_equal; apply subst_idx_ext, up_sub_single_sub.
  - clear W; induction t; destruct phi; simpl in E; try discriminate;
      try reflexivity; try exact E.
    rewrite opening_bvar; destruct (y <? k), (y =? k); reflexivity.
    unfold opening, sub_idx; simpl; unfold mk_pi; destruct (subst_idx _ t2); try reflexivity; destruct phi; reflexivity.
Qed.

Lemma lift_parallel i m u : pstep m u -> forall t k, wf_raw t -> opening i k t = m ->
  exists v, pstep t v /\ opening i k v = u.
Proof.
  induction 1; intros t j W E; try solve [exists t; auto using pstep_refl].
  all: pose proof (opening_view i j t W) as V; rewrite E, ?view_bind, ?view_prod in V.
  - destruct V as [x [-> X]]; rewrite wf_uop in W.
    destruct (IHpstep _ _ W X) as [v [R <-]]; exists (TUOp [] op v); auto using ps_uop.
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
  - destruct V as [-> _]; exists (TSeal s [] e'); auto using ps_seal.
  - destruct V as [-> _]; exists e'; split; [auto using ps_seal_out|].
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
    _ _ _ _ _ _ _ _ _); [.. | intros []]; intros; simpl in *; fold_all; try tauto.
  split; [tauto|intros ->; apply (d_lt_irrefl i); tauto].
Qed.
Lemma close_typed_image G d i r m T k : HasType G d i r m T -> r <= S k ->
  close_at i k (opening i k m) = m.
Proof.
  intros M L; destruct (term_scope _ _ _ _ _ _ M) as [[N _] [C V]].
  apply close_open_id_gen; eauto using lc_at_mono, below_absent.
Qed.

Lemma close_dom_image G d i r m T k : WfDomAt G d i r m T -> r <= S k ->
  close_at i k (opening i k m) = m.
Proof.
  intros M L; destruct (dom_scope _ _ _ _ _ _ M) as [[N _] [C V]].
  apply close_open_id_gen; eauto using lc_at_mono, below_absent.
Qed.
Lemma reflect_conv G d i r k x y A B : r <= S k ->
  WfDomAt G d i r x A -> WfDomAt G d i r y B ->
  Conv (opening i k x) (opening i k y) -> Conv x y.
Proof.
  intros L X Y C; destruct (conv_join _ _ C) as [z [_ [P Q]]].
  pose proof (proj1 (dom_scope _ _ _ _ _ _ X)) as U.
  pose proof (proj1 (dom_scope _ _ _ _ _ _ Y)) as V.
  destruct (lift_steps _ _ _ _ U P) as [u [R E]], (lift_steps _ _ _ _ V Q) as [v [S' F]].
  pose proof (dom_steps _ _ _ _ _ _ _ X R) as M.
  pose proof (dom_steps _ _ _ _ _ _ _ Y S') as N.
  pose proof (close_dom_image _ _ _ _ _ _ _ M L) as K.
  rewrite E, <- F, (close_dom_image _ _ _ _ _ _ _ N L) in K; subst.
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
  { eauto using reduce_type. }
  pose proof (opening_view i k _ (proj1 (type_scope _ _ _ _ _ _ T))) as H.
  change (opening i k t = prod1 x y) in E.
  rewrite E, view_prod in H; destruct H as [v [w [-> [<- <-]]]]; exists v,w; split; auto.
  apply pi_injective, conv_sym; eapply rt_rst; eauto using pstep_preserves. apply wf_prod1; auto.
Qed.

Definition Safe i (active : bool) t :=
  if active then no_fvar_in_lc_seal i t else lvl_below i t.
Lemma safe_bind i f a b : Safe i f (bind a b) <-> Safe i f a /\ Safe i f b.
Proof.
  destruct f; [|apply bind_lvl].
  destruct b; simpl; fold_all; rewrite ?no_fvar_in_lc_seal_tele_fold; try tauto.
  destruct m; tauto.
Qed.
Lemma safe_prod i f a b : Safe i f (prod1 a b) <-> Safe i f a /\ Safe i f b.
Proof.
  destruct f; [|apply prod1_lvl].
  unfold Safe, prod1, pi_act, mk_pi; destruct b; simpl; fold_all;
    rewrite ?no_fvar_in_lc_seal_tele_fold; try tauto.
  destruct phi; simpl; fold_all; rewrite ?no_fvar_in_lc_seal_tele_fold; tauto.
Qed.
Lemma fibrant G d i n A s : HasType G d i n A (TU [] s) -> NoBound A.
Proof. intros V u E; subst; eapply nonfibrant_levellt; eauto. Qed.
Lemma bridge_levels G i A d e k r f : NoBound A -> WfCtx G e i r -> Bridge i A d e k r f ->
  LevelMap (lctx_ext G i A) d (d_shift i 1) k G e i r (fun t => t).
Proof.
  intros N W B; apply identity_levels; [intros; eapply ext_bound; eauto|].
  intros y u L E; destruct (bridge_lookup _ _ _ _ _ _ _ B _ _ E) as [U [J Q]].
  split; [rewrite <- (wfctx_length _ _ _ _ W); eauto using lookup_bound|].
  pose proof (opening_view i k U (proj1 (index_scope _ _ _ _ W _ _ J))) as V.
  rewrite Q in V; destruct V as [v [-> X]].
  rewrite (bridge_fixed _ _ _ _ _ _ _ _ _ N B (index_lwf _ _ _ _ W _ _ J)) in X; congruence.
Qed.

Lemma reflect_cumul G e i r k A B : r <= S k -> Fixed G e i r k ->
  WfDom G e i r A -> WfDom G e i r B ->
  Cumul G e i r (opening i k A) (opening i k B) -> Cumul G e i r A B.
Proof.
  intros L P [s U] [t V] C; inversion C; subst.
  - apply cum_conv; eapply reflect_conv; eauto.
  - destruct H0 as [K [J R]].
    assert (W := dom_ctx _ _ _ _ _ _ U).
    eapply cum_u; [|repeat split; [exact K|exact J|exact R]|].
    + eapply reflect_conv; [exact L|exact U|apply dom_at_ty; exact (universe_type _ _ _ _ _ W K)|].
      change (Conv (opening i k A) (TU [] (opening i k k0))); now rewrite (P _ K).
    + eapply reflect_conv; [exact L|apply dom_at_ty; exact (universe_type _ _ _ _ _ W J)|exact V|].
      change (Conv (TU [] (opening i k l)) (opening i k B)); now rewrite (P _ J).
Qed.

Definition Pull G d i r k m T := exists u U,
  HasType G d i r u U /\ opening i k u = m /\ Cumul G d i r (opening i k U) T.

Lemma pull_sort G d i r k m l : r <= S k -> Fixed G d i r k -> LvlWf G d i r l ->
  Pull G d i r k m (TU [] l) ->
  exists u, HasType G d i r u (TU [] l) /\ opening i k u = m.
Proof.
  intros L F J [u [U [M [E C]]]]; exists u; split; auto.
  pose proof (hastype_wfctx _ _ _ _ _ _ M) as W.
  eapply ty_cumul; [exact M| |exact (universe_type _ _ _ _ _ W J)].
  eapply reflect_cumul; [exact L|exact F|eauto using type_validity|eauto using universe_dom|].
  change (Cumul G d i r (opening i k U) (TU [] (opening i k l))); now rewrite (F _ J).
Qed.
Lemma pull_fibrant G d i r k m T : r <= S k -> Fixed G d i r k -> admissible T ->
  Pull G d i r k m T -> exists u U s, HasType G d i r U (TU [] s) /\
    HasType G d i r u U /\ opening i k u = m /\ Conv (opening i k U) T.
Proof.
  intros L F A [u [U [M [E C]]]]; inversion C; subst.
  - destruct (type_validity _ _ _ _ _ _ M) as [s V]; inversion V; subst; [eauto 8|].
    exfalso; apply (cumul_levellt_inv _ _ _ _ _ _ ) in C.
    change (Conv (TLevelLt [] (opening i k u0)) T) in C; rewrite F in C by apply H1.
    destruct (conv_join _ _ C) as [w [_ [P Q]]].
    rewrite (normal_steps _ (bound_normal _ _ _ _ _ (proj1 (proj2 H1))) _ P) in Q.
    apply (rt_preserves adm_pres _ _ A Q); auto.
  - pose proof (proj1 (proj2 H0)) as J.
    pose proof (universe_type _ _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) J) as B.
    exists u, (TU [] l), (TSucc [] l); split; [auto|split].
    + eapply ty_cumul; [exact M| |exact B].
      eapply reflect_cumul; [exact L|exact F|eauto using type_validity|exact (universe_dom _ _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) J)|].
      change (Cumul G d i r (opening i k U) (TU [] (opening i k l))); rewrite (F _ J).
      eapply cum_u; [exact H|exact H0|eauto using typed_raw].
    + split; auto; change (Conv (TU [] (opening i k l)) T); now rewrite (F _ J).
Qed.

Lemma pull_app G d i r k m p a b : r <= S k -> Fixed G d i r k ->
  Pull G d i r k m (prod1 a b) -> Pull G d i r k p a ->
  Pull G d i r k (TApp [] m p) (sub_idx p 0 b).
Proof.
  intros L F [v [U [M [<- C]]]] [q [V [P [<- E]]]].
  apply cumul_to_pi in C.
  destruct (opened_product _ _ _ _ _ _ _ _ _ M C) as [x [y [N [X Y]]]].
  destruct (pi_valid _ _ _ _ _ _ _ N) as [l [A B]].
  destruct (type_validity _ _ _ _ _ _ P) as [h W].
  assert (Q : HasType G d i r q x).
  { eapply convert_dom; [exact P| |exact A].
    eapply reflect_cumul; [exact L|exact F|exists h; exact W|exists l; exact A|].
    eauto using cumul_conv_r, conv_sym. }
  exists (TApp [] v q), (sub_idx q 0 y); split; [eauto using h_app|].
  rewrite opening_sub; split; [reflexivity|].
  apply cum_conv, conv_sub_idx; [apply conv_refl, wf_raw_sub_idx; [apply (pstep_source _ _ (ps_fvar _))|eauto using hastype_wf_raw]|auto].
Qed.

Lemma pull_level G i d k x T A l e r f :
  HasType G [] i 0 A (TU [] l) -> WfCtx G e i r -> Bridge i A d e k r f ->
  Safe i f (TFVar [] x) -> d_lt x (d_shift i 1) ->
  lookup_lvl (lctx_ext G i A) x = Some T -> Pull G e i r k (TFVar [] x) T.
Proof.
  intros V W B F L K; simpl in K; destruct (d_eqb x i) eqn:E.
  - apply d_eqb_spec in E; subst x; injection K as <-.
    assert (J : f = true).
    { destruct f; auto; simpl in F; exfalso; apply (d_lt_irrefl i); tauto. }
    exists (TBVar [] k), A; split; [apply h_bvar; auto; eapply bridge_slot; eauto|].
    destruct (term_scope _ _ _ _ _ _ V) as [R [C _]].
    rewrite (opening_closed _ _ _ R C); split; [|auto using conv_refl, cum_conv].
    rewrite opening_bvar; now rewrite Nat.ltb_irrefl, Nat.eqb_refl.
  - destruct (level_entry _ _ _ _ W _ _ K) as [X [H [s U]]].
    destruct (dom_scope _ _ _ _ _ _ U) as [R [C _]].
    exists (TFVar [] x),T; rewrite (opening_closed _ _ _ R C); auto using h_fvar, conv_refl, cum_conv.
Qed.


Lemma pull_same G e i r k m T : HasType G e i r m T ->
  opening i k m = m -> opening i k T = T -> Pull G e i r k m T.
Proof.
  intros M P Q; exists m,T; rewrite Q; split; [auto|split; auto].
  apply cum_conv, conv_refl, (type_scope _ _ _ _ _ _ M).
Qed.
Definition PullDom G e i r k a s := exists x, WfDomAt G e i r x s /\ opening i k x = a.
Lemma pull_domain_ty G e i r k a s : r <= S k -> Fixed G e i r k -> LvlWf G e i r s ->
  Pull G e i r k a (TU [] s) -> PullDom G e i r k a s.
Proof.
  intros L P S R; destruct (pull_sort _ _ _ _ _ _ _ L P S R) as [u [U E]].
  exists u; auto using dom_at_ty.
Qed.
Lemma pull_domain_lvl G e i r k u s : WfCtx G e i r -> Fixed G e i r k ->
  LvlLt G e i r (TZero []) u -> LvlWf G e i r s -> PullDom G e i r k (TLevelLt [] u) s.
Proof.
  intros W F Q S; exists (TLevelLt [] u); split; [auto using dom_at_lvl|].
  change (TLevelLt [] (opening i k u) = TLevelLt [] u); now rewrite (F _ (proj1 (proj2 Q))).
Qed.
Lemma pull_typing G0 d j k m T : HasType G0 d j k m T ->
  forall G i A l e r f, G0 = lctx_ext G i A -> j = d_shift i 1 ->
  HasType G [] i 0 A (TU [] l) -> WfCtx G e i r ->
  Bridge i A d e k r f -> Safe i f m -> Pull G e i r k m T.
Proof.
  induction 1 using typing_ind with (P0:=fun H d j k a s _ =>
    forall G i A l e r f, H = lctx_ext G i A -> j = d_shift i 1 ->
    HasType G [] i 0 A (TU [] l) -> WfCtx G e i r ->
    Bridge i A d e k r f -> Safe i f a -> PullDom G e i r k a s);
    intros F z Z h g r f EH EJ V W K J; subst;
    pose proof (fibrant _ _ _ _ _ _ V) as Nv;
    pose proof (bridge_levels _ _ _ _ _ _ _ _ Nv W K) as R;
    pose proof (bridge_fix F _ _ _ _ _ _ _ Nv K) as Dv;
    pose proof (bridge_depth _ _ _ _ _ _ _ K) as L.
  - destruct (bridge_lookup _ _ _ _ _ _ _ K _ _ e) as [U [P Q]].
    exists (TBVar [] y), U; split; [auto using h_bvar|]; rewrite Q; split.
    + rewrite opening_bvar; apply lookup_bound in e; rewrite (wfctx_length _ _ _ _ w) in e.
      now rewrite (proj2 (Nat.ltb_lt _ _) e).
    + apply cum_conv, conv_refl, (index_scope _ _ _ _ w _ _ e).
  - eauto using pull_level.
  - pose proof (map_lt _ _ _ _ _ _ _ _ _ _ _ R l) as P.
    apply pull_same; [auto using h_lvl|apply Dv, P|].
    change (TLevelLt [] (opening z n u) = TLevelLt [] u); now rewrite (Dv _ (proj1 (proj2 P))).
  - pose proof (map_lt _ _ _ _ _ _ _ _ _ _ _ R l0) as P.
    apply pull_same; [auto using h_univ| |]; [change (TU [] (opening z n k) = TU [] k); now rewrite (Dv _ (proj1 P))|
       change (TU [] (opening z n l) = TU [] l); now rewrite (Dv _ (proj1 (proj2 P)))].
  - apply safe_bind in J as [Ja Jb].
    destruct (IHHasType1 _ _ _ _ _ _ _ eq_refl eq_refl V W K Ja) as [x [X <-]].
    pose proof (bridge_up _ _ _ _ _ _ _ x K (proj1 (hastype_lc_lvl _ _ _ _ _ _ V))) as D.
    pose proof (IHHasType3 _ _ _ _ _ _ _ eq_refl eq_refl V (extend _ _ _ _ _ _ X) D Jb) as M.
    destruct (pull_fibrant _ _ _ _ _ _ _ (bridge_depth _ _ _ _ _ _ _ D)
      (bridge_fix F _ _ _ _ _ _ _ Nv D) (typed_adm _ _ _ _ _ _ H) M)
      as [y [Y [s [S0 [N [<- C]]]]]].
    exists (bind x y), (prod1 x Y); rewrite opening_bind, opening_prod.
    split; [eauto using h_bind|split; [reflexivity|apply cum_conv, conv_prod; [apply conv_refl, (dom_scope _ _ _ _ _ _ w)|auto]]].
  - apply safe_prod in J as [Ja Jb].
    destruct (IHHasType _ _ _ _ _ _ _ eq_refl eq_refl V W K Ja) as [x [X <-]].
    pose proof (bridge_up _ _ _ _ _ _ _ x K (proj1 (hastype_lc_lvl _ _ _ _ _ _ V))) as D.
    pose proof (extend _ _ _ _ _ _ X) as W'.
    pose proof (dom_wf _ _ _ _ _ _ X) as U.
    destruct (pull_sort _ _ _ _ _ _ _ (bridge_depth _ _ _ _ _ _ _ D)
      (bridge_fix F _ _ _ _ _ _ _ Nv D) (lift_wf _ _ _ _ _ _ W' U)
      (IHHasType0 _ _ _ _ _ _ _ eq_refl eq_refl V W' D Jb)) as [y [Y <-]].
    exists (prod1 x y), (TU [] k); rewrite opening_prod.
    split; [auto using h_prod|split; [reflexivity|apply cum_conv]].
    change (Conv (TU [] (opening z n k)) (TU [] k)); rewrite (Dv _ U); eauto using typed_raw, universe_type.
  - assert (P : Safe z f m /\ Safe z f p) by (destruct f; simpl in J; tauto).
    eapply pull_app; [exact L|exact Dv|apply (IHHasType1 F z Z h g r f)|
      apply (IHHasType2 F z Z h g r f)]; tauto.
  - destruct s; simpl in *.
    + assert (S0 : Safe z false m).
      { destruct f; simpl in J; [eapply lvl_below_fresh; [apply (hastype_lc_lvl _ _ _ _ _ _ H0)|tauto]|tauto]. }
      assert (K0 : Bridge z Z [] [] 0 0 false) by (constructor; intros; try discriminate; lia).
      pose proof (IHHasType2 _ _ _ _ _ _ _ eq_refl eq_refl V (wfctx_base _ _ _ _ W) K0 S0) as M.
      destruct (pull_fibrant _ _ _ _ _ _ _ (bridge_depth _ _ _ _ _ _ _ K0)
        (bridge_fix F _ _ _ _ _ _ _ Nv K0) (typed_adm _ _ _ _ _ _ H) M)
        as [x [U [s [S1 [N [Q C]]]]]].
      destruct (term_scope _ _ _ _ _ _ N) as [Y [B _]].
      rewrite (opening_closed _ _ _ Y B) in Q; subst m.
      destruct (type_scope _ _ _ _ _ _ N) as [Y' B'].
      rewrite (opening_closed _ _ _ Y' B') in C.
      exists (TLc [] x), U; rewrite (opening_closed _ _ _ Y' B'); eauto using h_seal, cum_conv.
    + destruct (type_scope _ _ _ _ _ _ H0) as [Y B].
      apply pull_same; [eauto using h_seal|reflexivity|auto using opening_closed].
  - destruct (IHHasType1 _ _ _ _ _ _ _ eq_refl eq_refl V W K J) as [x [U [N [Q C]]]].
    exists x,U; split; [auto|split; auto].
    eapply cumul_trans; [exact C|eapply (map_cumul _ _ _ _ _ _ _ _ _ _ _ R); eauto].
  - eapply pull_domain_ty; [exact L|exact Dv|apply R; eauto using valid_univ, type_validity|].
    eapply IHHasType; eauto.
  - apply pull_domain_lvl; [auto|auto|exact (map_lt _ _ _ _ _ _ _ _ _ _ _ R l)|apply R; auto].
Qed.

Lemma extension_type H d j n : WfCtx H d j n -> forall G i A,
  H = lctx_ext G i A -> WfDom G [] i 0 A.
Proof.
  induction 1; intros F z T E; try discriminate; eauto.
  injection E as <- <- <-; eexists; eauto.
Qed.

Theorem open_domain G i A R B l :
  HasType G [A] i 1 R B -> WfDomAt G [] i 0 A l ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 (open_at i R) (open_at i B).
Proof.
  intros M V; assert (W := c_lvl _ _ _ _ (dom_ctx _ _ _ _ _ _ V) V).
  eapply hastype_sub_idx with (a:=A).
  - apply h_fvar; auto; [unfold d_lt; rewrite d_diff_shift; reflexivity|].
    simpl; rewrite (proj2 (d_eqb_spec i i) eq_refl); reflexivity.
  - eauto using transport_lvl, incl_ext.
Qed.
Theorem hastype_open G i A R B l :
  HasType G [A] i 1 R B -> HasType G [] i 0 A (TU [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 (open_at i R) (open_at i B).
Proof. eauto using open_domain, dom_at_ty. Qed.
Theorem hastype_open_lvl G i u R B :
  HasType G [TLevelLt [] u] i 1 R B -> LvlLt G [] i 0 (TZero []) u ->
  HasType (lctx_ext G i (TLevelLt [] u)) [] (d_shift i 1) 0 (open_at i R) (open_at i B).
Proof.
  intros M U; eapply open_domain; [exact M|eapply dom_at_lvl; [|exact U|exact (lw_lim _ _ _ _ 0)]].
  eauto using wfctx_base, hastype_wfctx.
Qed.
Lemma outer_bridge G i A s : HasType G [] i 0 A (TU [] s) -> Bridge i A [] [A] 0 1 true.
Proof.
  intros V; constructor; intros; try discriminate; [auto|].
  simpl; rewrite (lift_idx_lc_id A 0) by (try reflexivity; apply (hastype_lc_lvl _ _ _ _ _ _ V)); auto.
Qed.
Lemma pull_outer_dom G i A h T s : HasType G [] i 0 A (TU [] h) ->
  WfDomAt (lctx_ext G i A) [] (d_shift i 1) 0 T s -> Safe i true T ->
  PullDom G [A] i 1 0 T s.
Proof.
  intros V U J; pose proof (extend _ _ _ _ _ _ (dom_at_ty _ _ _ _ _ _ V)) as W.
  pose proof (outer_bridge _ _ _ _ V) as B.
  pose proof (fibrant _ _ _ _ _ _ V) as N.
  pose proof (bridge_levels _ _ _ _ _ _ _ _ N W B) as R.
  pose proof (bridge_fix G _ _ _ _ _ _ _ N B) as F.
  pose proof (lm_wf _ _ _ _ _ _ _ _ _ R _ (dom_wf _ _ _ _ _ _ U)) as S0.
  inversion U; subst.
  - eapply pull_domain_ty; [auto|exact F|exact S0|eapply pull_typing; eauto].
  - apply pull_domain_lvl; [auto|auto|exact (map_lt _ _ _ _ _ _ _ _ _ _ _ R H0)|auto].
Qed.
Theorem hastype_close G i A Q B l :
  HasType G [] i 0 A (TU [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B ->
  no_fvar_in_lc_seal i Q -> no_fvar_in_lc_seal i B ->
  HasType G [A] i 1 (close_at i 0 Q) (close_at i 0 B).
Proof.
  intros V M J K; pose proof (extend _ _ _ _ _ _ (dom_at_ty _ _ _ _ _ _ V)) as W.
  pose proof (outer_bridge _ _ _ _ V) as D1.
  destruct (pull_typing _ _ _ _ _ _ M _ _ _ _ _ _ _ eq_refl eq_refl V W D1 J)
    as [u [U [N [<- C]]]].
  destruct (type_validity _ _ _ _ _ _ M) as [s T].
  destruct (pull_outer_dom _ _ _ _ _ _ V T K) as [v [P <-]].
  rewrite (close_dom_image _ _ _ _ _ _ _ P (le_n _)).
  rewrite (close_typed_image _ _ _ _ _ _ _ N (le_n _)).
  eapply convert_dom; [exact N| |exact P]; eapply reflect_cumul;
    [exact (le_n _)|eapply bridge_fix; [eauto using fibrant|exact D1]|eauto using type_validity|exists s; exact P|exact C].
Qed.
Lemma opening_safe i k t : wf_raw t -> lvl_below i t -> Safe i true (opening i k t).
Proof.
  intros W; revert k; generalize (pstep_refl _ W); generalize t at 2; clear W.
  intros u R; induction R; intros j L;
    try solve [destruct s; [split; [exact I|apply fvar_not_in_false, below_absent; apply L]|exact I]].
  - rewrite opening_bvar; destruct (y <? j), (y =? j); exact I.
  - exact I.
  - exact I.
  - simpl in L; split; [exact I|apply IHR; tauto].
  - rewrite opening_bind, safe_bind; apply bind_lvl in L; intuition.
  - rewrite opening_prod, safe_prod; apply prod1_lvl in L; intuition.
  - simpl in L; split; [exact I|split; [apply IHR1|apply IHR2]; tauto].
  - simpl in L; split; [exact I|split; [apply IHR1|apply IHR2]; tauto].
Qed.

Theorem open_close_typing G i A Q B l :
  HasType G [] i 0 A (TU [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B ->
  no_fvar_in_lc_seal i Q -> no_fvar_in_lc_seal i B ->
  HasType G [A] i 1 (close_at i 0 Q) (close_at i 0 B) /\
  open_at i (close_at i 0 Q) = Q /\ open_at i (close_at i 0 B) = B.
Proof.
  intros V M J K; destruct (term_scope _ _ _ _ _ _ M) as [[N _] [L _]].
  destruct (type_scope _ _ _ _ _ _ M) as [[R _] C].
  eauto 7 using hastype_close, open_close_id.
Qed.
Theorem close_open_typing G i A R B l :
  HasType G [A] i 1 R B -> HasType G [] i 0 A (TU [] l) ->
  HasType (lctx_ext G i A) [] (d_shift i 1) 0 (open_at i R) (open_at i B) /\
  close_at i 0 (open_at i R) = R /\ close_at i 0 (open_at i B) = B.
Proof.
  intros M V; split; [eauto using hastype_open|].
  destruct (type_validity _ _ _ _ _ _ M) as [s T].
  destruct (term_scope _ _ _ _ _ _ M) as [[N _] [L F]].
  destruct (dom_scope _ _ _ _ _ _ T) as [[U _] [C J]].
  split; apply close_open_id; auto using below_absent.
Qed.

(** The graph of opening on typed pairs, with the inverse graph on
    precisely the fragment that can be closed without exposing a seal. *)
Theorem typing_isomorphism G i A l R U Q B :
  HasType G [] i 0 A (TU [] l) ->
  (HasType G [A] i 1 R U /\ open_at i R = Q /\ open_at i U = B <->
   HasType (lctx_ext G i A) [] (d_shift i 1) 0 Q B /\
   no_fvar_in_lc_seal i Q /\ no_fvar_in_lc_seal i B /\
   close_at i 0 Q = R /\ close_at i 0 B = U).
Proof.
  intros V; split.
  - intros [M [<- <-]]; destruct (close_open_typing _ _ _ _ _ _ M V) as [N E].
    destruct (type_validity _ _ _ _ _ _ M) as [s T].
    destruct (term_scope _ _ _ _ _ _ M) as [W [_ L]].
    destruct (dom_scope _ _ _ _ _ _ T) as [W' [_ L']].
    exact (conj N (conj (opening_safe _ 0 _ W L) (conj (opening_safe _ 0 _ W' L') E))).
  - intros [M [J [K [<- <-]]]]; exact (open_close_typing _ _ _ _ _ _ V M J K).
Qed.

(** Parallel level substitution. Images live at depth zero, so they
    need no adjustment when the local context grows. *)
Definition LevelSub G F j rho :=
  (forall x, wf_raw (rho x)) /\ (forall x, lc_at 0 (rho x)) /\
  forall x T, lookup_lvl G x = Some T -> HasType F [] j 0 (rho x) (subst_lvl_par rho T).
Lemma outer_image G F j rho x u : LevelSub G F j rho ->
  lookup_lvl G x = Some (TLevelLt [] u) ->
  LvlLt F [] j 0 (rho x) (subst_lvl_par rho u).
Proof. intros [_ [_ R]] K; apply (proj1 (hastype_levellt_iff _ _ _ _ _ _) (R _ _ K)). Qed.
Lemma eval_par G d i n k F j rho : LevelSub G F j rho -> LvlWf G d i n k -> forall X Y,
  eval_lvl X Y (subst_lvl_par rho k) =
  eval_lvl (fun x => eval_lvl X (fun _ => ord_zero) (rho x)) Y k.
Proof.
  intros R K; induction K; intros; simpl; rewrite ?tconcat_nil; auto.
  - f_equal; auto.
  - exact (eval_closed _ _ _ (proj1 (outer_image _ _ _ _ _ _ R H0)) _ _ _).
Qed.
Lemma levels_par G d i n F j rho : WfCtx G d i n -> LevelSub G F j rho ->
  WfCtx F (map (subst_lvl_par rho) d) j n ->
  LevelMap G d i n F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho).
Proof.
  intros W R V; constructor.
  - intros k K; induction K; simpl; rewrite ?tconcat_nil; auto using lw_lim, lw_succ.
    + eapply lw_bvar; [auto|exact (lookup_map _ _ _ rho (proj1 (proj2 R)) H0)].
    + rewrite <- (ren_idx_id (rho x) (fun y => y)) by reflexivity.
      eapply ren_wf; [exact (proj1 (outer_image _ _ _ _ _ _ R H0))|auto|intros y T E; discriminate].
  - intros X Y P; exists (fun x => eval_lvl X (fun _ => ord_zero) (rho x)),Y.
    split; [split|eauto using eval_par].
    + intros x u L K; pose proof (lvl_outer _ _ _ _ _ _ (wfctx_base _ _ _ _ W) K) as U.
      rewrite <- (eval_par _ _ _ _ _ _ _ _ R (proj1 (proj2 U))).
      apply (outer_image _ _ _ _ _ _ R K); split; [apply P|intros; discriminate].
    + intros y u L K; rewrite <- (eval_par _ _ _ _ _ _ _ _ R (index_lwf _ _ _ _ W _ _ K)).
      eapply (proj2 P); [auto|exact (lookup_map _ _ _ rho (proj1 (proj2 R)) K)].
Qed.

Inductive ParOK : MorScope (D -> tm) :=
| par_ok rho G d i n F j : LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n ->
    ParOK rho G d i n F (map (subst_lvl_par rho) d) j n.

Lemma par_mor : CtxMorFamily subst_lvl_par (fun rho _ => rho) ParOK.
Proof.
  constructor; intros * H; destruct H as [rho G d i n F j R W].
  refine {| mor_ctx := W;
            mor_levels := fun V => levels_par _ _ _ _ _ _ _ V R W;
            mor_bind := par_bind rho;
            mor_prod := par_prod rho;
            mor_lift := fun _ t => par_lift rho t (proj1 (proj2 R)) |}; try reflexivity.
  - intros a k A; constructor; simpl; eauto using extend.
  - intros []; constructor; simpl; eauto using wfctx_base, c_emp.
    split; [apply R|split; [apply R|intros x T K; discriminate]].
  - intros y T K; apply h_bvar; [exact W|apply lookup_map; [apply R|exact K]].
  - intros x T V L K; simpl; rewrite tconcat_nil.
    exact (weaken_closed _ _ _ _ _ _ W (proj2 (proj2 R) _ _ K)).
  - destruct R as [P [Q _]]; apply conv_map; intros; apply pstep_subst_lvl_par; auto using pstep_refl.
  - intros; apply subst_lvl_par_sub_idx0; intros; apply R.
  - intros [] m P; [reflexivity|]; apply wf_seal in P as [N [_ C]].
    simpl; now rewrite (subst_lvl_par_pfree_id m rho N C).
Qed.

Lemma cumul_subst_lvl_par G d i n F j rho A B :
  WfCtx G d i n -> LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n ->
  Cumul G d i n A B ->
  Cumul F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho A) (subst_lvl_par rho B).
Proof. intros W R V C; eapply (mor_cumul par_mor); [exact W|constructor; auto|exact C]. Qed.
Lemma level_action G d i n m T : HasType G d i n m T ->
  forall F j rho, LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n ->
  HasType F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho m) (subst_lvl_par rho T).
Proof. intros H F j rho R W; eapply (proj1 (Typing_mor par_mor)); [exact H|constructor; auto]. Qed.
Lemma dom_par G d i n a k F j rho : WfDomAt G d i n a k -> LevelSub G F j rho ->
  WfCtx F (map (subst_lvl_par rho) d) j n ->
  WfDomAt F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho a) (subst_lvl_par rho k).
Proof. intros H R W; eapply (proj2 (Typing_mor par_mor)); [exact H|constructor; auto]. Qed.
Lemma level_ctx G d i n : WfCtx G d i n -> forall F j rho,
  WfCtx F [] j 0 -> LevelSub G F j rho -> WfCtx F (map (subst_lvl_par rho) d) j n.
Proof.
  induction 1; intros; auto.
  simpl; exact (extend _ _ _ _ _ _ (dom_par _ _ _ _ _ _ _ _ _ H0 H2 (IHWfCtx _ _ _ H1 H2))).
Qed.
Theorem Typing_subst_lvl_par G d i n m T F j rho :
  HasType G d i n m T -> WfCtx F [] j 0 -> LevelSub G F j rho ->
  HasType F (map (subst_lvl_par rho) d) j n (subst_lvl_par rho m) (subst_lvl_par rho T).
Proof. eauto 6 using level_action, level_ctx, hastype_wfctx. Qed.

Lemma shift_sub G d i n k : WfCtx G d i n -> WfCtx (lctx_shift k G) [] (d_shift i k) 0 ->
  LevelSub G (lctx_shift k G) (d_shift i k) (shift_var k).
Proof.
  intros H W; split; [intro; apply (pstep_source _ _ (ps_fvar _))|split; [intro; exact I|]].
  intros x A E; destruct (lookup_lvl_scope _ _ _ _ _ _ H E) as [L [U _]].
  unfold shift_var; rewrite <- ren_lvl_substitution by apply U.
  apply h_fvar; [auto|now apply d_lt_shift_iff|apply shifted_lookup; auto].
Qed.
Lemma shift_stack G d i n k : WfCtx G d i n ->
  map (shift_lvl k) d = map (subst_lvl_par (shift_var k)) d.
Proof.
  induction 1; simpl; auto.
  rewrite IHWfCtx; unfold shift_lvl at 1; rewrite ren_lvl_substitution by apply (dom_scope _ _ _ _ _ _ H0); reflexivity.
Qed.
Lemma shift_action G d i n m T k :
  HasType G d i n m T -> WfCtx (lctx_shift k G) [] (d_shift i k) 0 ->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof.
  intros M W; pose proof (hastype_wfctx _ _ _ _ _ _ M) as H.
  pose proof (shift_sub _ _ _ _ k H W) as R.
  rewrite (shift_stack _ _ _ _ k H); unfold shift_lvl; rewrite !ren_lvl_substitution.
  - exact (Typing_subst_lvl_par _ _ _ _ _ _ _ _ _ M W R).
  - apply (type_scope _ _ _ _ _ _ M).
  - apply (hastype_wf_raw _ _ _ _ _ _ M).
Qed.
Lemma dom_shift_base G i a s k : WfDomAt G [] i 0 a s ->
  WfCtx (lctx_shift k G) [] (d_shift i k) 0 ->
  WfDomAt (lctx_shift k G) [] (d_shift i k) 0 (shift_lvl k a) (shift_lvl k s).
Proof.
  intros A W; pose proof (dom_ctx _ _ _ _ _ _ A) as V.
  unfold shift_lvl; rewrite !ren_lvl_substitution.
  - exact (dom_par _ _ _ _ _ _ _ _ _ A (shift_sub _ _ _ _ k V W) W).
  - apply (lvl_scope _ _ _ _ _ (dom_wf _ _ _ _ _ _ A)).
  - apply (dom_scope _ _ _ _ _ _ A).
Qed.
Lemma shift_base G d i n k : WfCtx G d i n ->
  WfCtx (lctx_shift k G) [] (d_shift i k) 0.
Proof.
  induction 1; [apply c_emp| | |auto].
  - rewrite d_shift_add, Z.add_comm, <- d_shift_add; apply c_pad; auto.
  - rewrite d_shift_add, Z.add_comm, <- d_shift_add; exact (c_lvl _ _ _ _ IHWfCtx (dom_shift_base _ _ _ _ k H0 IHWfCtx)).
Qed.
Theorem hastype_shift_lvl G d i n m T k :
  HasType G d i n m T ->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof. eauto using shift_action, shift_base, hastype_wfctx. Qed.

Lemma levels_shift G d i n k : WfCtx G d i n ->
  LevelMap G d i n (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k).
Proof.
  intros W; rewrite (shift_stack _ _ _ _ k W).
  pose proof (shift_base _ _ _ _ k W) as V.
  pose proof (shift_sub _ _ _ _ k W V) as R.
  eapply level_map_ext; [exact (levels_par _ _ _ _ _ _ _ W R (level_ctx _ _ _ _ W _ _ _ V R))|].
  intros t T; apply ren_lvl_substitution, (lvl_scope _ _ _ _ _ T).
Qed.
Lemma cumul_shift_lvl G d i n k A B : WfCtx G d i n -> Cumul G d i n A B ->
  Cumul (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k A) (shift_lvl k B).
Proof. intros; eapply map_cumul; eauto using levels_shift, conv_shift_lvl. Qed.
Theorem hastype_shift_iff G d i n m T k :
  HasType G d i n m T <->
  HasType (lctx_shift k G) (map (shift_lvl k) d) (d_shift i k) n (shift_lvl k m) (shift_lvl k T).
Proof.
  split; [apply hastype_shift_lvl|intros M].
  pose proof (hastype_shift_lvl _ _ _ _ _ _ (-k) M) as N.
  now rewrite lctx_shift_cancel, ictx_shift_cancel, d_shift_add, !shift_lvl_add,
    Z.add_opp_diag_r, d_shift_zero, !shift_lvl_zero in N.
Qed.

Lemma trunc_after G d i n : WfCtx G d i n ->
  forall j, d_le i j -> lctx_trunc j G = G.
Proof.
  induction 1; intros j L; auto.
  - apply IHWfCtx; unfold d_le in *; rewrite d_diff_shift_right in L; lia.
  - assert (K : d_lt i j) by (unfold d_le in L; rewrite d_diff_shift_right in L; unfold d_lt; lia).
    simpl; rewrite (proj2 (d_ltb_spec _ _) K), IHWfCtx by auto using d_lt_le_incl; reflexivity.
Qed.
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
      destruct (dom_scope _ _ _ _ _ _ M) as [V [_ L]].
      rewrite (par_below _ _ _ F V L); unfold single_lvl_sub.
      rewrite (proj2 (d_eqb_spec _ _) eq_refl).
      destruct (d_ltb i i) eqn:Q; auto; apply d_ltb_spec in Q; now apply d_lt_irrefl in Q.
    + destruct (lookup_lvl_scope _ _ _ _ _ _ W E) as [L [U [_ J]]].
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
      pose proof (dom_par _ _ _ _ _ _ _ _ _ H0 M W) as V.
      pose proof (c_lvl _ _ _ _ W V) as W'.
      destruct M as [R [C M]]; split; [exact W'|split; [auto|split; [auto|]]].
      intros y U B; simpl in B; destruct (d_eqb y i) eqn:Y.
      * apply d_eqb_spec in Y; subst; injection B as <-.
        unfold single_lvl_sub at 1; rewrite J,K; apply h_fvar; [exact W'| |].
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
  unfold sub_lvl; eauto using Typing_subst_lvl_par.
Qed.

(** Telescope rules and arbitrary cutoffs. *)
Lemma tele_ctx G d i n phi : WfTele G d i n phi ->
  WfCtx G (tele_ext d phi) i (n + length phi).
Proof.
  induction 1; simpl; [now rewrite Nat.add_0_r|now rewrite Nat.add_succ_r].
Qed.
Lemma tele_base G d i n phi : WfTele G d i n phi -> WfCtx G d i n.
Proof. inversion 1; eauto using dom_ctx. Qed.
Lemma tele_drop G d i n phi : WfCtx G (tele_ext d phi) i (n + length phi) -> WfCtx G d i n.
Proof.
  revert d n; induction phi; intros d n W; simpl in W; [now rewrite Nat.add_0_r in W|].
  rewrite Nat.add_succ_r in W; apply (IHphi _ (S n)) in W; inversion W; auto.
Qed.
Lemma tele_first G d i n a phi :
  WfCtx G (tele_ext (a::d) phi) i (S n + length phi) ->
  exists l, WfDomAt G d i n a l.
Proof. intros W; apply tele_drop in W; inversion W; eauto. Qed.

Definition hastype_bind := h_bind.
Definition hastype_prod1 := h_prod.


Theorem hastype_pi_act G d i n psi b s : WfTele G d i n psi ->
  HasType G (tele_ext d psi) i (n + length psi) b (TU [] s) ->
  exists k, HasType G d i n (pi_act psi b) (TU [] k).
Proof.
  induction 1; cbn [tele_ext length].
  - rewrite Nat.add_0_r, pi_act_nil; eauto.
  - change (a::phi) with ([a] ++ phi); rewrite pi_act_app, Nat.add_succ_r.
    intros B; destruct (IHWfTele B) as [l P]; eauto using form_product.
Qed.
Theorem hastype_tconcat G d i n phi m T s : WfTele G d i n phi ->
  HasType G (tele_ext d phi) i (n + length phi) T (TU [] s) ->
  HasType G (tele_ext d phi) i (n + length phi) m T ->
  HasType G d i n (tconcat phi m) (pi_act phi T).
Proof.
  induction 1; cbn [tele_ext length].
  - now rewrite Nat.add_0_r, tconcat_nil, pi_act_nil.
  - change (a::phi) with ([a] ++ phi); rewrite tconcat_assoc, pi_act_app, Nat.add_succ_r.
    intros U M; destruct (hastype_pi_act _ _ _ _ _ _ _ H0 U) as [l B]; eauto using h_bind.
Qed.
Theorem hastype_mk_pi G d i n phi psi b s :
  WfTele G d i n phi ->
  WfTele G (tele_ext d phi) i (n + length phi) psi ->
  HasType G (tele_ext (tele_ext d phi) psi) i (n + length phi + length psi) b (TU [] s) ->
  exists k, HasType G d i n (mk_pi phi psi b) (pi_act phi (TU [] k)).
Proof.
  rewrite mk_pi_as_action; intros W V B.
  destruct (hastype_pi_act _ _ _ _ _ _ _ V B) as [k U].
  exists k; eapply hastype_tconcat; [auto| |exact U].
  apply universe_type; eauto using hastype_wfctx, valid_univ, type_validity.
Qed.
Definition ty_pi := hastype_mk_pi.

Lemma ty_bvar G d i n phi l y T : WfTele G d i n phi ->
  HasType G (tele_ext d phi) i (n + length phi) T (TU [] l) ->
  lookup_idx (tele_ext d phi) y = Some T ->
  HasType G d i n (TBVar phi y) (pi_act phi T).
Proof.
  intros W V E; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W V
    (h_bvar _ _ _ _ _ _ (tele_ctx _ _ _ _ _ W) E)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_fvar G d i n phi l x T : WfTele G d i n phi ->
  HasType G (tele_ext d phi) i (n + length phi) T (TU [] l) ->
  d_lt x i -> lookup_lvl G x = Some T ->
  HasType G d i n (TFVar phi x) (pi_act phi T).
Proof.
  intros W V L E; pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W V
    (h_fvar _ _ _ _ _ _ (tele_ctx _ _ _ _ _ W) L E)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.

Theorem nat_lvl_lt_omega G d i n : WfCtx G d i n ->
  forall m, HasType G d i n (nat_lvl m) (TLevelLt [] (TOmega [])).
Proof. intros W m; apply h_lvl; [exact W|apply (lim_plus_lt_next _ _ _ _ 0 m W)]. Qed.
Theorem usort_in_usort G d i n : WfCtx G d i n ->
  forall m k, m < k -> HasType G d i n (USort [] m) (USort [] k).
Proof. intros; apply h_univ; auto using nat_lt. Qed.
Lemma ty_sort G d i n phi s : WfTele G d i n phi ->
  HasType G d i n (USort phi s) (pi_act phi (USort [] (S s))).
Proof.
  intros W; pose proof (tele_ctx _ _ _ _ _ W) as V.
  pose proof (hastype_tconcat _ _ _ _ _ _ _ _ W (universe_type _ _ _ _ _ V (nat_wf _ _ _ _ (S s)))
    (usort_in_usort _ _ _ _ V s (S s) (Nat.lt_succ_diag_r s))) as M.
  unfold USort in *; simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_app G d i n phi m p a b : WfTele G d i n phi ->
  HasType G (tele_ext d phi) i (n + length phi) m (pi_act [a] b) ->
  HasType G (tele_ext d phi) i (n + length phi) p a ->
  HasType G d i n (TApp phi m p) (pi_act phi (sub_idx p 0 b)).
Proof.
  intros W N P; destruct (pi_valid _ _ _ _ _ _ _ N) as [s [A B]].
  pose proof (hastype_tconcat _ _ _ _ _ _ _ (sub_idx p 0 (lift_idx 1 0 s)) W
    (hastype_sub_idx _ _ _ _ _ _ _ _ P B) (h_app _ _ _ _ _ _ _ _ N P)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma ty_seal G d i n s phi l m T :
  HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 T (TU [] l) ->
  HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m T -> WfTele G d i n phi ->
  HasType G d i n (TSeal s phi m) (pi_act phi T).
Proof.
  intros U N W; specialize (tele_ctx _ _ _ _ _ W) as V.
  specialize (hastype_tconcat _ _ _ _ _ _ _ _ W (seal_payload s _ _ _ _ _ _ V U)
    (h_seal _ _ _ _ s _ _ _ V U N)) as M.
  simpl in M; now rewrite app_nil_r in M.
Qed.
Lemma insert_base G d i n xi : WfTele G d i n xi ->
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
    rewrite (ren_idx_tele_ext _ _ _ (up_ren_lift_ren m k)), <- (Nat.add_succ_r (length phi) k).
    apply (IHphi _ _ (S n) (S r)); auto.
    + exact (extend _ _ _ _ _ _ (dom_ren_idx _ _ _ _ _ _ _ _ _ A W R)).
    + intros y T E; rewrite <- up_ren_lift_ren, <- (ren_idx_ext _ _ _ (up_ren_lift_ren m k)).
      eapply ren_up; eauto.
Qed.
Theorem hastype_weaken_idx_tele G d i n xi phi u T :
  WfTele G d i n xi -> HasType G (tele_ext d phi) i (n + length phi) u T ->
  HasType G (tele_ext (tele_ext d xi) (lift_idx_tele (length xi) 0 phi))
    i (n + length xi + length phi) (lift_idx (length xi) (length phi) u)
    (lift_idx (length xi) (length phi) T).
Proof.
  intros X M; destruct (insert_under _ _ _ _ _ _ _ _ _ (tele_ctx _ _ _ _ _ X)
    (insert_base _ _ _ _ _ X) (hastype_wfctx _ _ _ _ _ _ M)) as [W R].
  rewrite Nat.add_0_r in R; unfold lift_idx; eauto using Typing_ren_idx.
Qed.

Lemma sub_ctx_ext G d i e r s t :
  SubCtx G d i e r s -> (forall y, s y = t y) -> SubCtx G d i e r t.
Proof.
  intros [W [R _]] E; apply sub_ctx.
  - intros y; now rewrite <- E.
  - intros y T K; rewrite <- E, <- (subst_idx_ext T _ _ E); auto.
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
    rewrite (subst_idx_tele_ext _ _ _ (up_sub_single_sub p k)), <- (Nat.add_succ_r (length phi) k).
    pose proof (dom_subst_idx _ _ _ _ _ _ _ _ _ A W R) as B.
    apply (IHphi _ _ (S n) (S r)); auto.
    + exact (extend _ _ _ _ _ _ B).
    + eapply sub_ctx_ext; [exact (sub_up _ _ _ _ _ _ _ _ R B)|apply up_sub_single_sub].
Qed.
Theorem hastype_sub_idx_tele G d i n a p phi u T :
  HasType G d i n p a -> HasType G (tele_ext (a::d) phi) i (S n + length phi) u T ->
  HasType G (tele_ext d (sub_idx_tele p 0 phi)) i (n + length phi)
    (sub_idx p (length phi) u) (sub_idx p (length phi) T).
Proof.
  intros P M; pose proof (hastype_wfctx _ _ _ _ _ _ P) as W.
  specialize (sub_ctx_ext _ _ _ _ _ _ (single_sub p 0) (head_morphism _ _ _ _ _ _ P)
    (fun y => eq_sym (single_sub_zero p y))) as R.
  destruct (substitute_under _ _ _ _ _ _ _ _ _ W R (hastype_wfctx _ _ _ _ _ _ M)) as [V K].
  rewrite Nat.add_0_r in K; unfold sub_idx; eauto using Typing_subst_idx.
Qed.

(** Finite-domain versions of the morphism theorems. Arbitrary values
    of a substitution outside the source context are unobservable. *)
Lemma idx_support G d i n m T : HasType G d i n m T ->
  forall f g, AgreeIdx d f g -> subst_idx f m = subst_idx g m.
Proof.
  induction 1 using typing_ind with (P0:=fun _ d _ _ a _ _ =>
    forall f g, AgreeIdx d f g -> subst_idx f a = subst_idx g a);
    intros f g E; rewrite ?subst_bind, ?subst_prod; simpl;
    try reflexivity; try solve [f_equal; eauto using agree_up].
  - eapply level_idx_support; [exact (proj1 l)|auto].
  - f_equal; eapply level_idx_support; [exact (proj1 l0)|auto].
  - auto.
  - auto.
  - f_equal; eapply level_idx_support; [exact (proj1 (proj2 l))|auto].
Qed.
Lemma dom_idx_support G d i n a k : WfDomAt G d i n a k ->
  forall f g, AgreeIdx d f g -> subst_idx f a = subst_idx g a.
Proof.
  destruct 1; [eauto using idx_support|]; intros; simpl; f_equal.
  eapply level_idx_support; [exact (proj1 (proj2 H0))|auto].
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
  rewrite (idx_support _ _ _ _ _ _ M _ _ E), (dom_idx_support _ _ _ _ _ _ V _ _ E).
  eapply Typing_subst_idx; eauto; apply sub_ctx.
  - intros y; unfold g; destruct (lookup_idx d y) eqn:K.
    + exact (hastype_wf_raw _ _ _ _ _ _ (R _ _ K)).
    + apply (pstep_source _ _ (ps_bvar _)).
  - intros y A K; destruct (index_valid _ _ _ _ (hastype_wfctx _ _ _ _ _ _ M) _ _ K) as [l U].
    rewrite <- (E _ _ K), <- (dom_idx_support _ _ _ _ _ _ U _ _ E); auto.
Qed.

Lemma lvl_support G d i n m T : HasType G d i n m T ->
  forall f g, AgreeLvl G f g -> subst_lvl_par f m = subst_lvl_par g m.
Proof.
  induction 1 using typing_ind with (P0:=fun G _ _ _ a _ _ =>
    forall f g, AgreeLvl G f g -> subst_lvl_par f a = subst_lvl_par g a);
    intros f g E; rewrite ?par_bind, ?par_prod; cbn [subst_lvl_par];
    try reflexivity; try solve [f_equal; eauto].
  - eapply level_outer_support; [exact (proj1 l)|auto].
  - f_equal; eapply level_outer_support; [exact (proj1 l0)|auto].
  - destruct s; simpl in *; f_equal; auto.
  - auto.
  - auto.
  - f_equal; eapply level_outer_support; [exact (proj1 (proj2 l))|auto].
Qed.
Lemma dom_lvl_support G d i n a k : WfDomAt G d i n a k ->
  forall f g, AgreeLvl G f g -> subst_lvl_par f a = subst_lvl_par g a.
Proof.
  destruct 1; [eauto using lvl_support|]; intros; simpl; f_equal.
  eapply level_outer_support; [exact (proj1 (proj2 H0))|auto].
Qed.
Lemma stack_support G d i n : WfCtx G d i n -> forall f g, AgreeLvl G f g ->
  map (subst_lvl_par f) d = map (subst_lvl_par g) d.
Proof. induction 1; intros; simpl; auto; f_equal; eauto using dom_lvl_support. Qed.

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
    (dom_lvl_support _ _ _ _ _ _ V _ _ E).
  eapply Typing_subst_lvl_par; eauto; split; [|split].
  - intros x; unfold g; destruct (lookup_lvl G x) eqn:K.
    + exact (hastype_wf_raw _ _ _ _ _ _ (R _ _ K)).
    + apply (pstep_source _ _ (ps_fvar _)).
  - intros x; unfold g; destruct (lookup_lvl G x) eqn:K; [apply (hastype_lc_lvl _ _ _ _ _ _ (R _ _ K))|exact I].
  - intros x A K; destruct (level_valid _ _ _ _ H _ _ K) as [l U].
    rewrite <- (E _ _ K), <- (dom_lvl_support _ _ _ _ _ _ U _ _ E); auto.
Qed.

(** Dependent eta and its depth-zero specialization. *)
Lemma eta_body G d i n m a b : HasType G d i n m (prod1 a b) ->
  HasType G (a::d) i (S n) (TApp [] (lift_idx 1 0 m) (TBVar [] 0)) b.
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [A B]].
  pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ M A) as N.
  unfold prod1, pi_act in N; rewrite lift_idx_mk_pi in N.
  change (HasType G (a::d) i (S n) (lift_idx 1 0 m)
    (prod1 (lift_idx 1 0 a) (lift_idx 1 1 b))) in N.
  pose proof (h_app _ _ _ _ _ _ _ _ N (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ A) eq_refl)) as R.
  rewrite sub_idx_bvar0_lift1 in R by apply (hastype_wf_raw _ _ _ _ _ _ B).
  exact R.
Qed.
Theorem hastype_eta G d i n m a b : HasType G d i n m (pi_act [a] b) ->
  HasType G d i n (TApp [a] (lift_idx 1 0 m) (TBVar [] 0)) (pi_act [a] b).
Proof.
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [s [A B]].
  exact (h_bind _ _ _ _ _ _ _ _ _ A B (eta_body _ _ _ _ _ _ _ M)).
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
  intros M; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [A B]].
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
| eq_cumul G d i n m u A B l : DefEq G d i n m u A -> Cumul G d i n A B ->
    HasType G d i n B (TU [] l) -> DefEq G d i n m u B
| eq_compute G d i n m u T : HasType G d i n m T -> step m u -> DefEq G d i n m u T
| eq_eta G d i n m a b : HasType G d i n m (pi_act [a] b) ->
    DefEq G d i n (TApp [a] (lift_idx 1 0 m) (TBVar [] 0)) m (pi_act [a] b)
| eq_bind G d i n a a' u u' B k l :
    WfDomAt G d i n a k -> (a = a' \/ DefEq G d i n a a' (TU [] k)) ->
    HasType G (a::d) i (S n) B (TU [] l) -> DefEq G (a::d) i (S n) u u' B ->
    HasType G d i n (bind a' u') (prod1 a B) ->
    DefEq G d i n (bind a u) (bind a' u') (prod1 a B)
| eq_prod G d i n a a' b b' k :
    WfDomAt G d i n a k -> (a = a' \/ DefEq G d i n a a' (TU [] k)) ->
    DefEq G (a::d) i (S n) b b' (TU [] (lift_idx 1 0 k)) ->
    HasType G d i n (prod1 a' b') (TU [] k) ->
    DefEq G d i n (prod1 a b) (prod1 a' b') (TU [] k)
| eq_app G d i n m m' p p' a b :
    DefEq G d i n m m' (prod1 a b) -> DefEq G d i n p p' a ->
    HasType G d i n (TApp [] m' p') (sub_idx p 0 b) ->
    DefEq G d i n (TApp [] m p) (TApp [] m' p') (sub_idx p 0 b)
| eq_seal G d i n s m m' T k : WfCtx G d i n ->
    HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 T (TU [] k) ->
    DefEq (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m m' T ->
    DefEq G d i n (TSeal s [] m) (TSeal s [] m') T.

Theorem defeq_typed G d i n m u T : DefEq G d i n m u T ->
  HasType G d i n m T /\ HasType G d i n u T.
Proof.
  induction 1; intuition eauto using ty_cumul, subject_reduction_step, hastype_eta,
    h_bind, h_prod, h_app, h_seal.
Qed.
Theorem defeq_beta G d i n phi m p a b : WfTele G d i n phi ->
  HasType G (tele_ext d phi) i (n + length phi) m (pi_act [a] b) ->
  HasType G (tele_ext d phi) i (n + length phi) p a -> tm_len m > 0 ->
  DefEq G d i n (TApp phi m p) (tconcat phi (apply_at m p)) (pi_act phi (sub_idx p 0 b)).
Proof. eauto using eq_compute, ty_app, step_beta. Qed.
Theorem defeq_seal_epsilon G d i n s phi l m T :
  HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 T (TU [] l) ->
  HasType (fst (seal_env s G i)) [] (snd (seal_env s G i)) 0 m T -> WfTele G d i n phi ->
  DefEq G d i n (TSeal s phi m) (tconcat phi m) (pi_act phi T).
Proof. eauto using eq_compute, ty_seal, step_seal_out. Qed.
Theorem defeq_lc_epsilon G d i n phi l m T :
  HasType G [] i 0 T (TU [] l) -> HasType G [] i 0 m T -> WfTele G d i n phi ->
  DefEq G d i n (TLc phi m) (tconcat phi m) (pi_act phi T).
Proof. exact (defeq_seal_epsilon G d i n SLocal phi l m T). Qed.
Theorem defeq_unbox_epsilon G d i n phi l m T :
  HasType lctx_emp [] d0 0 T (TU [] l) -> HasType lctx_emp [] d0 0 m T -> WfTele G d i n phi ->
  DefEq G d i n (TUnbox phi m) (tconcat phi m) (pi_act phi T).
Proof. exact (defeq_seal_epsilon G d i n STotal phi l m T). Qed.
Theorem defeq_eta_zero G i m a b : HasType G [] i 0 m (pi_act [a] b) ->
  DefEq G [] i 0 (TApp [a] m (TBVar [] 0)) m (pi_act [a] b).
Proof.
  intros M; pose proof (eq_eta _ _ _ _ _ _ _ M) as E.
  now rewrite (eta_lift_zero _ _ _ _ _ M) in E.
Qed.

(** Consequences of strictness and strong universe cumulativity. *)
Theorem no_self_universe G d i n k : ~ HasType G d i n (TU [] k) (TU [] k).
Proof.
  intros M; destruct (generation _ _ _ _ _ _ M) as [l [P C]].
  apply (lvl_lt_irrefl _ _ _ _ k (hastype_wfctx _ _ _ _ _ _ M)).
  eapply lvl_lt_le_trans; [exact P|apply cumul_u_inv; [exact C|apply P|apply P]].
Qed.
Theorem cumul_strict G d i n A k l :
  HasType G d i n A (TU [] k) -> LvlLt G d i n k l -> HasType G d i n A (TU [] l).
Proof. eauto using cumul_le, lvl_lt_le. Qed.
Theorem cumul_zero_any G d i n A l : HasType G d i n A (TU [] (TZero [])) ->
  LvlWf G d i n l -> HasType G d i n A (TU [] l).
Proof. eauto using cumul_le, lvl_zero_le. Qed.
Theorem univ_succ_poly G d i n k : WfCtx G d i n -> LvlLt G d i n k (TOmega []) ->
  HasType G d i n (TU [] k) (TU [] (TSucc [] k)) /\
  HasType G d i n (TU [] (TSucc [] k)) (TU [] (TOmega [])).
Proof. intros W L; split; [apply universe_type; [auto|apply L]|auto using h_univ, lvl_succ_omega]. Qed.
Theorem eta_cumul_codomain G d i n f a k l : HasType G d i n f (prod1 a (TU [] k)) ->
  LvlLe G (a::d) i (S n) k l ->
  HasType G d i n (TApp [a] (lift_idx 1 0 f) (TBVar [] 0)) (prod1 a (TU [] l)).
Proof.
  intros M P; destruct (pi_valid _ _ _ _ _ _ _ M) as [r [A _]].
  pose proof (universe_type _ _ _ _ _ (extend _ _ _ _ _ _ A) (proj1 (proj2 P))) as V.
  exact (h_bind _ _ _ _ _ _ _ _ _ A V (cumul_le _ _ _ _ _ _ _ (eta_body _ _ _ _ _ _ _ M) P)).
Qed.

(** The identity family lives in every universe strictly above its parameter. *)
Definition identity_ty k := TPi [] (TU [] k) [TBVar [] 0] (TBVar [] 1).
Definition identity_tm k := TBVar [TU [] k; TBVar [] 0] 0.
Definition endo_body := prod1 (TBVar [] 0) (TBVar [] 1).

Lemma identity_family G d i n k l : WfCtx G d i n -> LvlLt G d i n k l ->
  HasType G d i n (identity_ty k) (TU [] l) /\
  HasType G d i n (identity_tm k) (identity_ty k) /\
  HasType G d i n (bind (TU [] k) endo_body) (prod1 (TU [] k) (TU [] (lift_idx 1 0 k))).
Proof.
  intros W K; pose proof (dom_at_ty _ _ _ _ _ _ (h_univ _ _ _ _ _ _ W K)) as A.
  pose proof (extend _ _ _ _ _ _ A) as V.
  pose proof (h_bvar _ _ _ _ 0 _ V eq_refl) as X.
  pose proof (dom_at_ty _ _ _ _ _ (lift_idx 1 0 k) X) as Dv.
  pose proof (hastype_weaken_idx _ _ _ _ _ _ _ _ X Dv) as Y.
  pose proof (h_prod _ _ _ _ _ _ _ Dv Y) as B.
  pose proof (map_lt _ _ _ _ _ _ _ _ _ _ _ (levels_lift _ _ _ _ _ W V) K) as Q.
  split.
  - exact (h_prod _ _ _ _ _ _ _ A (cumul_strict _ _ _ _ _ _ _ B Q)).
  - split.
    + pose proof (h_bvar _ _ _ _ 0 _ (extend _ _ _ _ _ _ Dv) eq_refl) as Z.
      exact (h_bind _ _ _ _ _ _ _ _ _ A B (h_bind _ _ _ _ _ _ _ _ _ Dv Y Z)).
    + exact (h_bind _ _ _ _ _ _ _ _ _ A (universe_type _ _ _ _ _ V (proj1 Q)) B).
Qed.

Definition I_poly := TBVar [USort [] 0; TBVar [] 0] 0.
Definition Endo := TPi [USort [] 0] (TBVar [] 0) [] (TBVar [] 1).

Theorem I_poly_typed G i : WfCtx G [] i 0 ->
  HasType G [] i 0 I_poly (TPi [] (USort [] 0) [TBVar [] 0] (TBVar [] 1)).
Proof.
Proof.
  intros W; apply (proj1 (proj2 (identity_family _ _ _ _ _ _ W (lvl_lt_succ _ _ _ _ _ (lw_lim _ _ _ _ 0))))).
Qed.
Theorem Endo_typed G d i n : WfCtx G d i n ->
  HasType G d i n Endo (pi_act [USort [] 0] (USort [] 0)).
Proof.
  intros W; apply (proj2 (proj2 (identity_family _ _ _ _ _ _ W (lvl_lt_succ _ _ _ _ _ (lw_lim _ _ _ _ 0))))).
Qed.
Theorem Endo_twice G i x : WfCtx G [] i 0 -> d_lt x i -> lookup_lvl G x = Some (USort [] 0) ->
  let X := TFVar [] x in let F := TPi [] X [] X in
  apply_at Endo (apply_at Endo X) = TPi [] F [X] X /\
  HasType G [] i 0 (apply_at Endo (apply_at Endo X)) (USort [] 0).
Proof.
  intros W L E X F; split; [reflexivity|].
  pose proof (Endo_typed _ _ _ _ W) as N.
  assert (P : tm_len Endo > 0) by (simpl; auto).
  exact (hastype_apply_at _ _ _ _ _ _ _ _ P N
    (hastype_apply_at _ _ _ _ _ _ _ _ P N (h_fvar _ _ _ _ _ _ W L E))).
Qed.

Definition Id_poly_ty (u : tm) : tm :=
  TPi [] (TLevelLt [] u) [TU [] (TBVar [] 0); TBVar [] 0] (TBVar [] 1).
Definition I_poly_bounded (u : tm) : tm :=
  TBVar [TLevelLt [] u; TU [] (TBVar [] 0); TBVar [] 0] 0.

Lemma bounded_identity G d i n u : WfCtx G d i n -> LvlLt G d i n (TZero []) u ->
  HasType G d i n (Id_poly_ty u) (TU [] u) /\
  HasType G d i n (I_poly_bounded u) (Id_poly_ty u).
Proof.
  intros W P; pose proof (dom_at_lvl _ _ _ _ _ _ W P (proj1 (proj2 P))) as A.
  pose proof (extend _ _ _ _ _ _ A) as V.
  pose proof (lvl_index _ _ _ _ 0 (lift_idx 1 0 u) V eq_refl) as Q.
  destruct (identity_family _ _ _ _ _ _ V Q) as [B [M _]].
  split; [exact (h_prod _ _ _ _ _ _ _ A B)|exact (h_bind _ _ _ _ _ _ _ _ _ A B M)].
Qed.
Theorem Id_poly_ty_typed G d i n u : WfCtx G d i n -> LvlLt G d i n (TZero []) u ->
  HasType G d i n (Id_poly_ty u) (TU [] u).
Proof. intros W P; apply (bounded_identity _ _ _ _ _ W P). Qed.
Theorem I_poly_bounded_typed G d i n u : WfCtx G d i n -> LvlLt G d i n (TZero []) u ->
  HasType G d i n (I_poly_bounded u) (Id_poly_ty u).
Proof. intros W P; apply (bounded_identity _ _ _ _ _ W P). Qed.
Theorem I_poly_omega_typed G d i n : WfCtx G d i n ->
  HasType G d i n (Id_poly_ty (TOmega [])) (TU [] (TOmega [])) /\
  HasType G d i n (I_poly_bounded (TOmega [])) (Id_poly_ty (TOmega [])).
Proof. intros; apply bounded_identity; auto using lvl_zero_omega. Qed.

(** The same three applications work for any pair of levels 0 < k < u. *)
Lemma bounded_self_app G i k u : WfCtx G [] i 0 ->
  LvlLt G [] i 0 (TZero []) k -> LvlLt G [] i 0 k u ->
  HasType G [] i 0 (apply_at (apply_at (apply_at (I_poly_bounded u) k)
    (Id_poly_ty k)) (I_poly_bounded k)) (Id_poly_ty k).
Proof.
  intros W K L.
  destruct (bounded_identity _ _ _ _ _ W K) as [T P].
  specialize (I_poly_bounded_typed _ _ _ _ _ W (lvl_lt_trans _ _ _ _ _ _ _ K L)) as M.
  set (m := I_poly_bounded u).
  set (A := Id_poly_ty k) in *.
  specialize (hastype_apply_at G [] i 0 m k (TLevelLt [] u) (identity_ty (TBVar [] 0))
    (Nat.lt_0_succ 2) M (h_lvl _ _ _ _ _ _ W L)) as U.
  rewrite sub_idx_0 in U; change (HasType G [] i 0 (apply_at m k) (identity_ty (tconcat [] k))) in U.
  rewrite tconcat_nil in U.
  specialize (hastype_apply_at G [] i 0 (apply_at m k) A (TU [] k)
    endo_body (Nat.lt_0_succ 1) U T) as V.
  unfold endo_body in V; rewrite sub_idx_0, subst_prod in V.
  cbn [subst_idx upn_sub up_sub head_sub length] in V.
  rewrite !tconcat_nil, <- lift_one in V.
  specialize (hastype_apply_at G [] i 0 (apply_at (apply_at m k) A)
    (I_poly_bounded k) A (lift_idx 1 0 A) (Nat.lt_0_succ 0) V P) as R.
  rewrite sub_idx_lift_cancel in R by apply (hastype_wf_raw _ _ _ _ _ _ T).
  exact R.
Qed.

Theorem I_poly_self_app G i : WfCtx G [] i 0 ->
  apply_at (apply_at (apply_at (I_poly_bounded (nat_lvl 2)) (nat_lvl 1))
    (Id_poly_ty (nat_lvl 1))) (I_poly_bounded (nat_lvl 1)) = I_poly_bounded (nat_lvl 1) /\
  HasType G [] i 0 (apply_at (apply_at (apply_at (I_poly_bounded (nat_lvl 2)) (nat_lvl 1))
    (Id_poly_ty (nat_lvl 1))) (I_poly_bounded (nat_lvl 1))) (Id_poly_ty (nat_lvl 1)).
Proof.
  intros W; split; [reflexivity|].
  exact (bounded_self_app G i (nat_lvl 1) (nat_lvl 2) W
    (nat_lt _ _ _ _ 0 1 (Nat.lt_0_succ 0)) (nat_lt _ _ _ _ 1 2 (Nat.lt_succ_diag_r 1))).
Qed.

Theorem I_poly_omega_self_app G i : WfCtx G [] i 0 ->
  apply_at (apply_at (apply_at (I_poly_bounded (TLim [] 2)) (TOmega []))
    (Id_poly_ty (TOmega []))) (I_poly_bounded (TOmega [])) = I_poly_bounded (TOmega []) /\
  HasType G [] i 0 (apply_at (apply_at (apply_at (I_poly_bounded (TLim [] 2)) (TOmega []))
    (Id_poly_ty (TOmega []))) (I_poly_bounded (TOmega []))) (Id_poly_ty (TOmega [])).
Proof.
  intros W; split; [reflexivity|].
  apply bounded_self_app; [exact W|apply lvl_zero_omega|].
  apply lim_lt_lim; [exact W|apply Nat.lt_succ_diag_r].
Qed.
