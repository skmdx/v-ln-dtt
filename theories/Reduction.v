From Stdlib Require Import List Arith Lia ZArith.
From VLN Require Export Syntax.
Import ListNotations.

(** * Abstract reduction on an invariant carrier

    A backwards edge must also lie in the carrier. Forward preservation
    alone gives no information about arbitrary predecessors. *)

Inductive rt_step {A} (R : A -> A -> Prop) : A -> A -> Prop :=
| rt_refl x : rt_step R x x
| rt_cons x y z : R x y -> rt_step R y z -> rt_step R x z.

Inductive rst_step {A} (R : A -> A -> Prop) (I : A -> Prop) : A -> A -> Prop :=
| rst_refl x : I x -> rst_step R I x x
| rst_base x y : I x -> R x y -> rst_step R I x y
| rst_sym x y : rst_step R I x y -> rst_step R I y x
| rst_trans x y z : rst_step R I x y -> rst_step R I y z -> rst_step R I x z.

Definition preserves {A} (R : A -> A -> Prop) (I : A -> Prop) :=
  forall x y, I x -> R x y -> I y.

Definition joins {A} (R : A -> A -> Prop) (I : A -> Prop) x y :=
  exists w, I w /\ rt_step R x w /\ rt_step R y w.

Definition diamond {A} (R : A -> A -> Prop) (I : A -> Prop) :=
  forall x y z, I x -> R x y -> R x z -> exists w, I w /\ R y w /\ R z w.

Record Triangle {A} (R : A -> A -> Prop) (I : A -> Prop) (dev : A -> A) := {
  stable : preserves R I;
  reflexive_on : forall x, I x -> R x x;
  triangle : forall x y, I x -> R x y -> R y (dev x)
}.

Lemma rt_one {A} {R : A -> A -> Prop} {x y} : R x y -> rt_step R x y.
Proof. intros E; econstructor; [exact E|constructor]. Qed.

Lemma rt_trans {A} {R : A -> A -> Prop} {x y z} :
  rt_step R x y -> rt_step R y z -> rt_step R x z.
Proof. intros E F; induction E; eauto using rt_cons. Qed.

Lemma rt_preserves {A} {R : A -> A -> Prop} {I} :
  preserves R I -> preserves (rt_step R) I.
Proof. unfold preserves; intros P x y X E; induction E; eauto. Qed.

Lemma triangle_diamond {A} {R : A -> A -> Prop} {I dev} :
  Triangle R I dev -> diamond R I.
Proof.
  intros [P F T] x y z X E G; exists (dev x); split; [exact (P x _ X (T _ _ X (F x X)))|auto].
Qed.

Lemma strip {A} {R : A -> A -> Prop} {I} :
  preserves R I -> diamond R I ->
  forall x y z, I x -> R x y -> rt_step R x z ->
    exists w, I w /\ rt_step R y w /\ R z w.
Proof.
  intros P D x y z X E G; revert y E; induction G as [x|x v z F G IH]; intros y E.
  - exists y; repeat split; [exact (P _ _ X E)|constructor|assumption].
  - destruct (D x y v X E F) as [u [U [L M]]].
    destruct (IH (P x v X F) u M) as [w [W [N K]]].
    exists w; eauto using rt_cons.
Qed.

Theorem church_rosser {A} {R : A -> A -> Prop} {I dev} :
  Triangle R I dev -> forall x y z, I x -> rt_step R x y -> rt_step R x z ->
  joins R I y z.
Proof.
  intros T x y z X E; pose proof (stable _ _ _ T) as P.
  revert z; induction E as [x|x v y E F IH]; intros z G.
  - exists z; repeat split; [exact (rt_preserves P _ _ X G)|assumption|constructor].
  - destruct (strip P (triangle_diamond T) x v z X E G) as [u [U [L M]]].
    destruct (IH (P _ _ X E) u L) as [w [W [N K]]].
    exists w; eauto using rt_cons.
Qed.

Lemma rt_rst {A} {R : A -> A -> Prop} {I} :
  preserves R I -> forall x y, I x -> rt_step R x y -> rst_step R I x y.
Proof.
  unfold preserves; intros P x y X E; induction E; eauto using rst_refl, rst_base, rst_trans.
Qed.

Lemma rst_valid {A} {R : A -> A -> Prop} {I} :
  preserves R I -> forall x y, rst_step R I x y -> I x /\ I y.
Proof. unfold preserves; intros P x y E; induction E; intuition eauto. Qed.

Theorem rst_iff_joins {A} {R : A -> A -> Prop} {I dev} :
  Triangle R I dev -> forall x y, I x -> I y -> (rst_step R I x y <-> joins R I x y).
Proof.
  intros T x y X Y; pose proof (stable _ _ _ T) as P; split.
  - intros E; induction E.
    + exists x; auto using rt_refl.
    + exists y; auto using rt_refl, rt_one.
    + destruct (IHE Y X) as [w [W [L M]]]; exists w; auto.
    + destruct (rst_valid P _ _ E1) as [_ U].
      destruct (IHE1 X U) as [u [_ [L M]]], (IHE2 U Y) as [v [_ [N K]]].
      destruct (church_rosser T _ _ _ U M N) as [w [W [B C]]].
      exists w; eauto using rt_trans.
  - intros [w [_ [L M]]]; eapply rst_trans; [|apply rst_sym]; eapply rt_rst; eauto.
Qed.

(** * The invariant carrier

    A finite tree has valid seals exactly when some finite ambient stack
    suffices. [lc_at] restarts at 0 in each seal and checks [pfree] in a
    total seal. No bound on free indices outside seals is prescribed. *)

Definition seal_valid t := exists n, lc_at n t.
Definition wf_raw t := norm_pi t /\ seal_valid t.
Definition wf_raw_tele := Forall wf_raw.

(** Each prefix binder and each domain can be treated individually. *)
Definition bind a b := tconcat [a] b.
Definition prod1 a b := pi_act [a] b.

Lemma bind_norm a b : norm_pi (bind a b) <-> norm_pi a /\ norm_pi b.
Proof. destruct b; simpl; fold_all; tauto. Qed.
Lemma bind_lc n a b : lc_at n (bind a b) <-> lc_at n a /\ lc_at (S n) b.
Proof. destruct b; simpl; fold_all; rewrite ?Nat.add_succ_r; tauto. Qed.
Lemma bind_lvl i a b : lvl_below i (bind a b) <-> lvl_below i a /\ lvl_below i b.
Proof. destruct b; simpl; fold_all; tauto. Qed.

Lemma prod1_norm a b : norm_pi (prod1 a b) <-> norm_pi a /\ norm_pi b.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; simpl; fold_all; try tauto.
  destruct phi; simpl; fold_all; tauto.
Qed.
Lemma prod1_lc n a b : lc_at n (prod1 a b) <-> lc_at n a /\ lc_at (S n) b.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; simpl; fold_all; try tauto.
  destruct phi; simpl; fold_all; rewrite ?Nat.add_succ_r; tauto.
Qed.
Lemma prod1_lvl i a b : lvl_below i (prod1 a b) <-> lvl_below i a /\ lvl_below i b.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; simpl; fold_all; try tauto.
  destruct phi; simpl; fold_all; tauto.
Qed.

Lemma wf_binder (f : tm -> tm -> tm)
    (N : forall a b, norm_pi (f a b) <-> norm_pi a /\ norm_pi b)
    (C : forall n a b, lc_at n (f a b) <-> lc_at n a /\ lc_at (S n) b) a b :
  wf_raw (f a b) <-> wf_raw a /\ wf_raw b.
Proof.
  unfold wf_raw, seal_valid; rewrite N; split.
  - intros [[A B] [n H]]; apply C in H; destruct H; eauto 8.
  - intros [[A [m M]] [B [n L]]]; split; [auto|].
    exists (m + n); apply C; split; eapply lc_at_mono; [exact M|lia|exact L|lia].
Qed.

Lemma wf_bind a b : wf_raw (bind a b) <-> wf_raw a /\ wf_raw b.
Proof. apply (wf_binder bind bind_norm bind_lc). Qed.
Lemma wf_prod1 a b : wf_raw (prod1 a b) <-> wf_raw a /\ wf_raw b.
Proof. apply (wf_binder prod1 prod1_norm prod1_lc). Qed.

Lemma wf_app m p : wf_raw (TApp [] m p) <-> wf_raw m /\ wf_raw p.
Proof.
  unfold wf_raw, seal_valid; simpl; split.
  - intros [[_ [A B]] [n [_ [C D]]]]; eauto 8.
  - intros [[A [m' M]] [B [n L]]]; split; [auto|].
    exists (m' + n); split; [exact I|]; split; eapply lc_at_mono; [exact M|lia|exact L|lia].
Qed.

Lemma wf_tconcat phi b :
  wf_raw (tconcat phi b) <-> wf_raw_tele phi /\ wf_raw b.
Proof.
  induction phi; unfold wf_raw_tele in *.
  - rewrite tconcat_nil; intuition auto.
  - change (a :: phi) with ([a] ++ phi) at 1.
    rewrite tconcat_assoc; fold (bind a (tconcat phi b)); rewrite wf_bind, IHphi, Forall_cons_iff; tauto.
Qed.

Lemma wf_pi_act psi b : wf_raw (pi_act psi b) <-> wf_raw_tele psi /\ wf_raw b.
Proof.
  induction psi; unfold wf_raw_tele in *.
  - rewrite pi_act_nil; intuition auto.
  - change (a :: psi) with ([a] ++ psi) at 1.
    rewrite pi_act_app; fold (prod1 a (pi_act psi b)).
    rewrite wf_prod1, IHpsi, Forall_cons_iff; tauto.
Qed.

Lemma mk_pi_as_action phi psi b : mk_pi phi psi b = tconcat phi (pi_act psi b).
Proof. unfold pi_act; rewrite tconcat_mk_pi, app_nil_r; reflexivity. Qed.

Lemma wf_mk_pi phi psi b :
  wf_raw (mk_pi phi psi b) <-> wf_raw_tele phi /\ wf_raw_tele psi /\ wf_raw b.
Proof. rewrite mk_pi_as_action, wf_tconcat, wf_pi_act; tauto. Qed.

Lemma wf_lc l : wf_raw (TLc [] l) <-> norm_pi l /\ lc_at 0 l.
Proof. unfold wf_raw, seal_valid; simpl; split; [intros [[_ N] [? [_ L]]]; auto|].
  intros [? ?]; split; [auto|exists 0; auto]. Qed.
Lemma wf_unbox c : wf_raw (TUnbox [] c) <-> norm_pi c /\ lc_at 0 c /\ pfree c.
Proof. unfold wf_raw, seal_valid; simpl; split; [intros [[_ N] [? [_ L]]]; auto|].
  intros [? ?]; split; [auto|exists 0; auto]. Qed.

Lemma wf_uop op k : wf_raw (TUOp [] op k) <-> wf_raw k.
Proof.
  unfold wf_raw, seal_valid; simpl; split.
  - intros [[_ N] [n [_ C]]]; eauto.
  - intros [N [n C]]; split; [auto|exists n; auto].
Qed.

(** One constructor for a prefix binder handles every node. The beta
    rule tests the original function, then peels its parallel reduct.
    A newly exposed redex is left to the next development. *)
Inductive pstep : tm -> tm -> Prop :=
| ps_bvar y : pstep (TBVar [] y) (TBVar [] y)
| ps_fvar x : pstep (TFVar [] x) (TFVar [] x)
| ps_lvl s : pstep (TLvl [] s) (TLvl [] s)
| ps_uop op k k' : pstep k k' -> pstep (TUOp [] op k) (TUOp [] op k')
| ps_bind a b a' b' :
    pstep a a' -> pstep b b' -> pstep (bind a b) (bind a' b')
| ps_pi a b a' b' :
    pstep a a' -> pstep b b' -> pstep (prod1 a b) (prod1 a' b')
| ps_app m p m' p' :
    pstep m m' -> pstep p p' -> pstep (TApp [] m p) (TApp [] m' p')
| ps_beta m p m' p' b :
    pstep m m' -> pstep p p' -> peel1 m <> None -> peel1 m' = Some b ->
    pstep (TApp [] m p) (sub_idx p' 0 b)
| ps_lc l l' :
    pstep l l' -> lc_at 0 l -> pstep (TLc [] l) (TLc [] l')
| ps_lc_out l l' :
    pstep l l' -> lc_at 0 l -> pstep (TLc [] l) l'
| ps_unbox c c' :
    pstep c c' -> lc_at 0 c -> pfree c -> pstep (TUnbox [] c) (TUnbox [] c')
| ps_unbox_out c c' :
    pstep c c' -> lc_at 0 c -> pfree c -> pstep (TUnbox [] c) c'.

Definition pstep_tele := Forall2 pstep.

Lemma pstep_tconcat phi phi' b b' :
  pstep_tele phi phi' -> pstep b b' -> pstep (tconcat phi b) (tconcat phi' b').
Proof.
  intros E H; induction E as [|a a' l l' A L IH].
  - now rewrite !tconcat_nil.
  - change (pstep (tconcat ([a] ++ l) b) (tconcat ([a'] ++ l') b')).
    rewrite !tconcat_assoc; apply ps_bind; assumption.
Qed.

Lemma pstep_pi_act psi psi' b b' :
  pstep_tele psi psi' -> pstep b b' -> pstep (pi_act psi b) (pi_act psi' b').
Proof.
  intros E H; induction E as [|a a' l l' A L IH].
  - now rewrite !pi_act_nil.
  - change (pstep (pi_act ([a] ++ l) b) (pi_act ([a'] ++ l') b')).
    rewrite !pi_act_app; apply ps_pi; assumption.
Qed.

Lemma pstep_mk_pi phi phi' psi psi' b b' :
  pstep_tele phi phi' -> pstep_tele psi psi' -> pstep b b' ->
  pstep (mk_pi phi psi b) (mk_pi phi' psi' b').
Proof. rewrite !mk_pi_as_action; auto using pstep_tconcat, pstep_pi_act. Qed.

Lemma pstep_refl t : wf_raw t -> pstep t t.
Proof.
  intros [N [n C]]; revert t n N C.
  refine (tm_ind_mut
    (fun t => forall n, norm_pi t -> lc_at n t -> pstep t t)
    (fun l => forall n, norm_pi_tele l -> lc_at_tele n l -> Forall2 pstep l l)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  - constructor.
  - constructor; eauto.
  - replace (TBVar phi y) with (tconcat phi (TBVar [] y)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|constructor].
  - replace (TFVar phi x) with (tconcat phi (TFVar [] x)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|constructor].
  - replace (TApp phi m p) with (tconcat phi (TApp [] m p)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|apply ps_app; eauto].
  - replace (TLvl phi l) with (tconcat phi (TLvl [] l)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|constructor].
  - replace (TUOp phi op t) with (tconcat phi (TUOp [] op t)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|apply ps_uop; eauto].
  - rewrite <- mk_pi_eq_TPi by assumption.
    apply pstep_mk_pi; [unfold pstep_tele; eauto|constructor; eauto|eauto].
  - replace (TLc phi l) with (tconcat phi (TLc [] l)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|apply ps_lc; eauto].
  - replace (TUnbox phi c) with (tconcat phi (TUnbox [] c)) by (simpl; now rewrite app_nil_r).
    apply pstep_tconcat; [unfold pstep_tele; eauto|apply ps_unbox; eauto].
Qed.


(** Derived rules for typing derivations with an arbitrary prefix. *)
Lemma pstep_tele_refl phi : wf_raw_tele phi -> pstep_tele phi phi.
Proof. induction 1; constructor; auto using pstep_refl. Qed.

Lemma pstep_TPi phi phi' a a' psi psi' b b' :
  not_pure_pi b -> pstep_tele phi phi' -> pstep a a' ->
  pstep_tele psi psi' -> pstep b b' ->
  pstep (TPi phi a psi b) (mk_pi phi' (a' :: psi') b').
Proof.
  intros; rewrite <- mk_pi_eq_TPi by assumption.
  apply pstep_mk_pi; auto; constructor; assumption.
Qed.

Lemma pstep_app phi phi' m m' p p' :
  pstep_tele phi phi' -> pstep m m' -> pstep p p' ->
  pstep (TApp phi m p) (TApp phi' m' p').
Proof.
  intros P M N; pose proof (pstep_tconcat _ _ _ _ P (ps_app _ _ _ _ M N)) as E.
  cbn [tconcat] in E; now rewrite !app_nil_r in E.
Qed.

Lemma pstep_beta phi phi' m m' p p' b :
  pstep_tele phi phi' -> pstep m m' -> pstep p p' ->
  tm_len m > 0 -> peel1 m' = Some b ->
  pstep (TApp phi m p) (tconcat phi' (sub_idx p' 0 b)).
Proof.
  intros P M N L B; apply peel1_iff in L.
  pose proof (pstep_tconcat _ _ _ _ P (ps_beta _ _ _ _ _ M N L B)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma pstep_lc phi phi' l l' :
  pstep_tele phi phi' -> pstep l l' -> lc_at 0 l ->
  pstep (TLc phi l) (TLc phi' l').
Proof.
  intros P M C; pose proof (pstep_tconcat _ _ _ _ P (ps_lc _ _ M C)) as E.
  cbn [tconcat] in E; now rewrite !app_nil_r in E.
Qed.

Lemma pstep_lc_out phi phi' l l' :
  pstep_tele phi phi' -> pstep l l' -> lc_at 0 l ->
  pstep (TLc phi l) (tconcat phi' l').
Proof.
  intros P M C; pose proof (pstep_tconcat _ _ _ _ P (ps_lc_out _ _ M C)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma pstep_unbox phi phi' c c' :
  pstep_tele phi phi' -> pstep c c' -> lc_at 0 c -> pfree c ->
  pstep (TUnbox phi c) (TUnbox phi' c').
Proof.
  intros P M C F; pose proof (pstep_tconcat _ _ _ _ P (ps_unbox _ _ M C F)) as E.
  cbn [tconcat] in E; now rewrite !app_nil_r in E.
Qed.

Lemma pstep_unbox_out phi phi' c c' :
  pstep_tele phi phi' -> pstep c c' -> lc_at 0 c -> pfree c ->
  pstep (TUnbox phi c) (tconcat phi' c').
Proof.
  intros P M C F; pose proof (pstep_tconcat _ _ _ _ P (ps_unbox_out _ _ M C F)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma pstep_source t u : pstep t u -> wf_raw t.
Proof.
  induction 1.
  - split; [exact I|exists (S y); simpl; auto].
  - split; [exact I|exists 0; exact I].
  - split; [exact I|exists 0; exact I].
  - apply wf_uop; auto.
  - apply wf_bind; auto.
  - apply wf_prod1; auto.
  - apply wf_app; auto.
  - apply wf_app; auto.
  - apply wf_lc; split; [apply IHpstep|assumption].
  - apply wf_lc; split; [apply IHpstep|assumption].
  - apply wf_unbox; split; [apply IHpstep|auto].
  - apply wf_unbox; split; [apply IHpstep|auto].
Qed.

(** Peeling a seal with no outer binder descends into a closed payload. *)
Lemma peel_norm m b : peel1 m = Some b -> norm_pi m -> norm_pi b.
Proof.
  revert b; induction m; intros b' E N; destruct phi; simpl in *; try discriminate;
    try solve [injection E as <-; simpl; tauto]; (eapply IHm; [exact E|tauto]).
Qed.

Lemma peel_lc m b n : peel1 m = Some b -> lc_at n m -> lc_at (S n) b.
Proof.
  revert b n; induction m; intros b' n E C; destruct phi; simpl in *; try discriminate;
    try solve [injection E as <-; simpl; rewrite ?Nat.add_succ_r in *; tauto].
  all: eapply lc_at_mono; [apply (IHm _ 0 E); tauto|lia].
Qed.

Lemma peel_lvl m b i : peel1 m = Some b -> lvl_below i m -> lvl_below i b.
Proof.
  revert b; induction m; intros b' E C; destruct phi; simpl in *; try discriminate;
    try solve [injection E as <-; simpl; tauto].
  - eapply IHm; [exact E|tauto].
  - eapply IHm; [exact E|apply pfree_lvl_below; tauto].
Qed.

Lemma pstep_lvl_below t u : pstep t u -> forall i, lvl_below i t -> lvl_below i u.
Proof.
  induction 1; intros i; rewrite ?bind_lvl, ?prod1_lvl; simpl; try tauto;
    try solve [intuition auto].
  - intros [_ [M P]]; apply lvl_below_sub_idx; [auto | eapply peel_lvl; eauto].
  - intros [_ F]; split; [exact I|]; apply lvl_below_all_pfree; intros j.
    apply IHpstep, pfree_lvl_below, F.
  - intros [_ F]; apply IHpstep, pfree_lvl_below, F.
Qed.

Lemma pstep_pfree t u : pstep t u -> pfree t -> pfree u.
Proof.
  intros E F; apply lvl_below_all_pfree; intros i.
  eapply pstep_lvl_below; [exact E|auto using pfree_lvl_below].
Qed.

Lemma pstep_lc_at t u : pstep t u -> forall n, lc_at n t -> lc_at n u.
Proof.
  induction 1; intros n; rewrite ?bind_lc, ?prod1_lc; simpl;
    try solve [intuition eauto using pstep_pfree].
  - intros [_ [M P]]; apply lc_at_sub_idx; [lia|rewrite Nat.sub_0_r; auto|].
    eapply peel_lc; eauto.
  - intros [_ L]; eapply lc_at_mono; [apply IHpstep; exact L|lia].
  - intros [_ [L _]]; eapply lc_at_mono; [apply IHpstep; exact L|lia].
Qed.

Lemma pstep_norm t u : pstep t u -> norm_pi u.
Proof.
  induction 1; rewrite ?bind_norm, ?prod1_norm; simpl; auto.
  apply norm_pi_sub_idx; eauto using peel_norm.
Qed.

Lemma pstep_wf_raw t u : pstep t u -> wf_raw u.
Proof.
  intros E; destruct (pstep_source _ _ E) as [_ [n C]].
  split; [eapply pstep_norm; eauto|exists n; eapply pstep_lc_at; eauto].
Qed.

Lemma pstep_preserves : preserves pstep wf_raw.
Proof. intros t u _; apply pstep_wf_raw. Qed.

Lemma peel_bind a b : peel1 (bind a b) = Some b.
Proof. unfold bind; rewrite peel1_tconcat_cons, tconcat_nil; reflexivity. Qed.
Lemma peel_prod1 a b : peel1 (prod1 a b) = None.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; try reflexivity; destruct phi; reflexivity.
Qed.

Lemma pstep_peel m m' : pstep m m' -> forall b, peel1 m = Some b ->
  exists b', peel1 m' = Some b' /\ pstep b b'.
Proof.
  induction 1; intros t E; try discriminate.
  - rewrite peel_bind in E; injection E as <-; rewrite peel_bind; eauto.
  - rewrite peel_prod1 in E; discriminate.
  - apply IHpstep, E.
  - apply IHpstep, E.
  - apply IHpstep, E.
  - apply IHpstep, E.
Qed.

(** A common peeling law. At a nonempty prefix the body is transformed
    under one binder. At an empty seal use transparency of the payload. *)
Lemma peel_mapped_bind (f g h : tm -> tm)
    (B : forall a b, f (bind a b) = bind (h a) (g b)) a u :
    peel1 (f (bind a u)) = Some (g u).
Proof. rewrite B; apply peel_bind. Qed.

Lemma peel_map (f g h : tm -> tm)
    (B : forall a b, f (bind a b) = bind (h a) (g b))
    (L : forall l, norm_pi l -> lc_at 0 l ->
        peel1 (f (TLc [] l)) = peel1 (f l))
    (U : forall c, norm_pi c -> lc_at 0 c -> pfree c ->
        peel1 (f (TUnbox [] c)) = peel1 (f c)) m b :
  wf_raw m -> peel1 m = Some b -> peel1 (f m) = Some (g b).
Proof.
  pose proof (peel_mapped_bind _ _ _ B) as P.
  revert b; induction m; intros t W E; destruct phi; try discriminate;
    try solve [simpl in E; injection E as <-; apply (P t0 (TBVar phi y))].
  - simpl in E; injection E as <-; apply (P t0 (TFVar phi x)).
  - simpl in E; injection E as <-; apply (P t0 (TApp phi m1 m2)).
  - simpl in E; injection E as <-; apply (P t0 (TLvl phi l)).
  - simpl in E; injection E as <-; apply (P t0 (TUOp phi op m)).
  - simpl in E; injection E as <-; apply (P t0 (TPi phi m1 psi m2)).
  - apply wf_lc in W as [N C]; rewrite L by assumption.
    apply IHm; [split; [auto|exists 0; auto]|exact E].
  - simpl in E; injection E as <-; apply (P t0 (TLc phi m)).
  - apply wf_unbox in W as [N [C F]]; rewrite U by assumption.
    apply IHm; [split; [auto|exists 0; auto]|exact E].
  - simpl in E; injection E as <-; apply (P t0 (TUnbox phi m)).
Qed.

Lemma ren_lc0 xi t : lc_at 0 t -> ren_idx xi t = t.
Proof. intros; apply (ren_idx_lc_id t 0); [assumption|lia]. Qed.

Lemma peel_ren xi m b :
  wf_raw m -> peel1 m = Some b ->
  peel1 (ren_idx xi m) = Some (ren_idx (up_ren xi) b).
Proof.
  apply (peel_map _ _ (ren_idx xi)).
  - intros; unfold bind; rewrite ren_idx_tconcat; reflexivity.
  - intros; simpl; rewrite ren_lc0 by assumption; reflexivity.
  - intros; simpl; rewrite ren_lc0 by assumption; reflexivity.
Qed.

Lemma peel_subst sigma m b :
  wf_raw m -> peel1 m = Some b ->
  peel1 (subst_idx sigma m) = Some (subst_idx (up_sub sigma) b).
Proof.
  apply (peel_map _ _ (subst_idx sigma)).
  - intros; unfold bind; rewrite subst_idx_tconcat; reflexivity.
  - intros; simpl; rewrite subst_idx_lc0_id by assumption; reflexivity.
  - intros; simpl; rewrite subst_idx_lc0_id by assumption; reflexivity.
Qed.

Lemma peel_lvl_par rho m b :
  wf_raw m -> peel1 m = Some b ->
  peel1 (subst_lvl_par rho m) = Some (subst_lvl_par rho b).
Proof.
  apply (peel_map _ _ (subst_lvl_par rho)).
  - intros; unfold bind; rewrite subst_lvl_par_tconcat; reflexivity.
  - reflexivity.
  - intros; simpl; rewrite subst_lvl_par_pfree_id by assumption; reflexivity.
Qed.

(** * Parallel substitution *)

Theorem pstep_ren_idx t u : pstep t u -> forall xi, pstep (ren_idx xi t) (ren_idx xi u).
Proof.
  induction 1; intros xi.
  - apply ps_bvar.
  - apply ps_fvar.
  - apply ps_lvl.
  - apply ps_uop; auto.
  - unfold bind; rewrite !ren_idx_tconcat; apply ps_bind; auto.
  - unfold prod1, pi_act; rewrite !ren_idx_mk_pi; apply ps_pi; auto.
  - apply ps_app; auto.
  - rewrite ren_idx_sub_idx0.
    simpl; eapply ps_beta; [apply IHpstep1|apply IHpstep2| |].
    + destruct (peel1 m) eqn:E; [|contradiction].
      rewrite (peel_ren xi _ _ (pstep_source _ _ H) E); discriminate.
    + apply peel_ren; [eapply pstep_wf_raw; eauto|assumption].
  - apply ps_lc; assumption.
  - rewrite (ren_lc0 xi l') by (eapply pstep_lc_at; eauto).
    apply ps_lc_out; assumption.
  - apply ps_unbox; assumption.
  - rewrite (ren_lc0 xi c') by (eapply pstep_lc_at; eauto).
    apply ps_unbox_out; assumption.
Qed.

Lemma pstep_lift_idx m c t u : pstep t u -> pstep (lift_idx m c t) (lift_idx m c u).
Proof. rewrite !lift_idx_eq_ren_idx; auto using pstep_ren_idx. Qed.

Lemma pstep_up_sub sigma tau :
  (forall y, pstep (sigma y) (tau y)) -> forall y, pstep (up_sub sigma y) (up_sub tau y).
Proof. intros E [|y]; simpl; [constructor|apply pstep_ren_idx, E]. Qed.

Theorem pstep_subst_idx t u : pstep t u -> forall sigma tau,
  (forall y, pstep (sigma y) (tau y)) -> pstep (subst_idx sigma t) (subst_idx tau u).
Proof.
  induction 1; intros sigma tau R.
  - simpl; rewrite !tconcat_nil; auto.
  - apply ps_fvar.
  - apply ps_lvl.
  - apply ps_uop; auto.
  - unfold bind; rewrite !subst_idx_tconcat; apply ps_bind; [auto|apply IHpstep2, pstep_up_sub, R].
  - unfold prod1, pi_act; rewrite !subst_idx_mk_pi; apply ps_pi; [auto|apply IHpstep2, pstep_up_sub, R].
  - apply ps_app; auto.
  - rewrite subst_idx_sub_idx0 by (intros; eapply pstep_norm; eauto).
    simpl; eapply ps_beta; [apply IHpstep1, R|apply IHpstep2, R| |].
    + destruct (peel1 m) eqn:E; [|contradiction].
      rewrite (peel_subst sigma _ _ (pstep_source _ _ H) E); discriminate.
    + apply peel_subst; [eapply pstep_wf_raw; eauto|assumption].
  - apply ps_lc; assumption.
  - rewrite (subst_idx_lc0_id l') by (eauto using pstep_lc_at, pstep_norm).
    apply ps_lc_out; assumption.
  - apply ps_unbox; assumption.
  - rewrite (subst_idx_lc0_id c') by (eauto using pstep_lc_at, pstep_norm).
    apply ps_unbox_out; assumption.
Qed.

Lemma pstep_sub_idx p p' k t u :
  pstep p p' -> pstep t u -> pstep (sub_idx p k t) (sub_idx p' k u).
Proof.
  intros P T; rewrite !sub_idx_eq_subst_idx; apply pstep_subst_idx; [exact T|].
  intros y; unfold single_sub; destruct (y <? k); [constructor|].
  destruct (Nat.eqb y k); [apply pstep_lift_idx, P|constructor].
Qed.

Theorem pstep_subst_lvl_par rho tau t u :
  (forall x, pstep (rho x) (tau x)) -> (forall x, lc_at 0 (rho x)) ->
  pstep t u -> pstep (subst_lvl_par rho t) (subst_lvl_par tau u).
Proof.
  intros R C E; induction E.
  - apply ps_bvar.
  - simpl; rewrite !tconcat_nil; auto.
  - apply ps_lvl.
  - apply ps_uop; auto.
  - unfold bind; rewrite !subst_lvl_par_tconcat; apply ps_bind; auto.
  - unfold prod1, pi_act; rewrite !subst_lvl_par_mk_pi; apply ps_pi; auto.
  - apply ps_app; auto.
  - rewrite subst_lvl_par_sub_idx0 by (eauto using pstep_lc_at, pstep_norm).
    simpl; eapply ps_beta; [exact IHE1|exact IHE2| |].
    + destruct (peel1 m) eqn:F; [|contradiction].
      rewrite (peel_lvl_par rho _ _ (pstep_source _ _ E1) F); discriminate.
    + apply peel_lvl_par; [eapply pstep_wf_raw; eauto|assumption].
  - apply ps_lc; auto using lc_at_subst_lvl_par.
  - apply ps_lc_out; auto using lc_at_subst_lvl_par.
  - apply ps_unbox; assumption.
  - rewrite (subst_lvl_par_pfree_id c') by (eauto using pstep_norm, pstep_pfree).
    apply ps_unbox_out; assumption.
Qed.

Lemma pstep_shift_lvl k t u :
  pstep t u -> pstep (shift_lvl k t) (shift_lvl k u).
Proof.
  intros E; destruct (pstep_source _ _ E) as [N _].
  rewrite !shift_lvl_eq_subst_lvl_par by (eauto using pstep_norm).
  apply pstep_subst_lvl_par; [intros; constructor|intros; exact I|assumption].
Qed.

Lemma pstep_sub_lvl p p' x t u :
  lc_at 0 p -> pstep p p' -> pstep t u -> pstep (sub_lvl p x t) (sub_lvl p' x u).
Proof.
  intros C P T; rewrite !sub_lvl_eq_subst_lvl_par; apply pstep_subst_lvl_par; [| |exact T];
    intros z; unfold single_lvl_sub; destruct (d_ltb z x), (d_eqb z x); auto using ps_fvar; exact I.
Qed.

(** * Complete development and confluence *)

Definition develop_app m m' p' :=
  match peel1 m, peel1 m' with
  | Some _, Some b => sub_idx p' 0 b
  | _, _ => TApp [] m' p'
  end.

Fixpoint compl t :=
  match t with
  | TBVar phi y => TBVar (map compl phi) y
  | TFVar phi x => TFVar (map compl phi) x
  | TLvl phi s => TLvl (map compl phi) s
  | TUOp phi op k => TUOp (map compl phi) op (compl k)
  | TApp phi m p => tconcat (map compl phi) (develop_app m (compl m) (compl p))
  | TPi phi a psi b => mk_pi (map compl phi) (compl a :: map compl psi) (compl b)
  | TLc phi l => tconcat (map compl phi) (compl l)
  | TUnbox phi c => tconcat (map compl phi) (compl c)
  end.

Definition compl_tele := map compl.

Lemma compl_tconcat phi b :
  compl (tconcat phi b) = tconcat (compl_tele phi) (compl b).
Proof.
  unfold compl_tele; destruct b; cbn [tconcat compl]; rewrite map_app;
    try reflexivity; try apply tconcat_assoc; symmetry; apply tconcat_mk_pi.
Qed.

Lemma compl_prod1 a b : compl (prod1 a b) = prod1 (compl a) (compl b).
Proof.
  unfold prod1, pi_act.
  destruct b; try reflexivity.
  destruct phi; [|reflexivity].
  change (mk_pi [] (compl a :: compl b1 :: map compl psi) (compl b2) =
          mk_pi [] [compl a] (mk_pi [] (compl b1 :: map compl psi) (compl b2))).
  now rewrite mk_pi_assoc.
Qed.

Lemma compl_app m p : compl (TApp [] m p) = develop_app m (compl m) (compl p).
Proof. simpl; apply tconcat_nil. Qed.

Theorem pstep_triangle t u : pstep t u -> pstep u (compl t).
Proof.
  induction 1.
  - apply ps_bvar.
  - apply ps_fvar.
  - apply ps_lvl.
  - apply ps_uop; auto.
  - unfold bind; rewrite compl_tconcat; apply ps_bind; assumption.
  - rewrite compl_prod1; apply ps_pi; assumption.
  - rewrite compl_app; unfold develop_app; destruct (peel1 m) as [b|] eqn:E.
    + destruct (pstep_peel _ _ H _ E) as [b' [F _]].
      destruct (pstep_peel _ _ IHpstep1 _ F) as [v [G _]].
      rewrite G; eapply ps_beta; [exact IHpstep1|exact IHpstep2|congruence|exact G].
    + apply ps_app; assumption.
  - rewrite compl_app; unfold develop_app.
    destruct (pstep_peel _ _ IHpstep1 _ H2) as [v [G V]].
    destruct (peel1 m); [rewrite G; apply pstep_sub_idx; assumption|contradiction].
  - simpl; rewrite tconcat_nil; apply ps_lc_out; eauto using pstep_lc_at.
  - simpl; now rewrite tconcat_nil.
  - simpl; rewrite tconcat_nil; apply ps_unbox_out; eauto using pstep_lc_at, pstep_pfree.
  - simpl; now rewrite tconcat_nil.
Qed.


(** Renaming preserves absence as well as presence of a redex. In
    contrast, arbitrary substitutions can introduce a new redex. *)
Lemma peel_ren_none m xi :
  peel1 m = None -> peel1 (ren_idx xi m) = None.
Proof.
  induction m; destruct phi; simpl; try discriminate; auto.
Qed.

Lemma develop_ren xi m p :
  wf_raw m ->
  ren_idx xi (develop_app m (compl m) p) =
  develop_app (ren_idx xi m) (ren_idx xi (compl m)) (ren_idx xi p).
Proof.
  intros W; unfold develop_app.
  destruct (peel1 m) as [b|] eqn:E.
  - pose proof (pstep_triangle _ _ (pstep_refl _ W)) as T.
    destruct (pstep_peel _ _ T _ E) as [u [F _]].
    rewrite F, (peel_ren xi _ _ W E), (peel_ren xi _ _ (pstep_wf_raw _ _ T) F).
    apply ren_idx_sub_idx0.
  - rewrite (peel_ren_none _ _ E); reflexivity.
Qed.

Lemma compl_lc_at t n : wf_raw t -> lc_at n t -> lc_at n (compl t).
Proof.
  intros W; apply (pstep_lc_at _ _ (pstep_triangle _ _ (pstep_refl _ W))).
Qed.

Lemma ren_prod xi a b :
  ren_idx xi (prod1 a b) = prod1 (ren_idx xi a) (ren_idx (up_ren xi) b).
Proof. unfold prod1, pi_act; rewrite ren_idx_mk_pi; reflexivity. Qed.

Theorem ren_idx_compl t : wf_raw t -> forall xi,
  ren_idx xi (compl t) = compl (ren_idx xi t).
Proof.
  intros W; pose proof (pstep_refl _ W) as R; clear W.
  enough (forall m u, pstep m u -> forall xi, ren_idx xi (compl m) = compl (ren_idx xi m))
    by eauto.
  clear t R; intros t u R; induction R; intros xi; try reflexivity;
    try solve [simpl; rewrite !tconcat_nil, ren_lc0; [reflexivity|apply compl_lc_at; eauto using pstep_source]].
  - simpl; now rewrite IHR.
  - unfold bind; rewrite compl_tconcat, !ren_idx_tconcat, compl_tconcat.
    simpl; rewrite IHR1, IHR2; reflexivity.
  - rewrite compl_prod1.
    change (ren_idx xi (prod1 (compl a) (compl b)) = compl (ren_idx xi (prod1 a b))).
    rewrite !ren_prod, compl_prod1, IHR1, IHR2; reflexivity.
  - rewrite compl_app, develop_ren by (eapply pstep_source; eauto).
    rewrite IHR1, IHR2; symmetry; apply compl_app.
  - rewrite compl_app, develop_ren by (eapply pstep_source; eauto).
    rewrite IHR1, IHR2; symmetry; apply compl_app.
Qed.

Definition msteps := rt_step pstep.
Definition Conv := rst_step pstep wf_raw.
Definition joinable := joins pstep wf_raw.
Definition Conv_tele := Forall2 Conv.

Lemma pstep_development : Triangle pstep wf_raw compl.
Proof. constructor; auto using pstep_preserves, pstep_refl, pstep_triangle. Qed.

Theorem msteps_confluence x y z :
  wf_raw x -> msteps x y -> msteps x z -> joinable y z.
Proof. apply (church_rosser pstep_development). Qed.

Theorem conv_iff_joinable x y :
  wf_raw x -> wf_raw y -> (Conv x y <-> joinable x y).
Proof. apply (rst_iff_joins pstep_development). Qed.

Lemma conv_wf x y : Conv x y -> wf_raw x /\ wf_raw y.
Proof. apply (rst_valid pstep_preserves). Qed.

Lemma conv_join x y : Conv x y -> joinable x y.
Proof.
  intros E; destruct (conv_wf _ _ E); apply conv_iff_joinable; assumption.
Qed.

Lemma pstep_conv x y : pstep x y -> Conv x y.
Proof. intros E; apply rst_base; eauto using pstep_source. Qed.

Lemma conv_refl x : wf_raw x -> Conv x x.
Proof. apply rst_refl. Qed.
Lemma conv_sym x y : Conv x y -> Conv y x.
Proof. apply rst_sym. Qed.
Lemma conv_trans x y z : Conv x y -> Conv y z -> Conv x z.
Proof. apply rst_trans. Qed.

(** * Classification of reducts and injectivity *)

Lemma bind_not_lvl a b s : bind a b <> TLvl [] s.
Proof. destruct b; discriminate. Qed.

Lemma prod1_not_lvl a b s : prod1 a b <> TLvl [] s.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; try discriminate; destruct phi; discriminate.
Qed.

Lemma pstep_lvl_inv s u : pstep (TLvl [] s) u -> u = TLvl [] s.
Proof.
  remember (TLvl [] s) as t; intros E; destruct E; try discriminate.
  - reflexivity.
  - eapply bind_not_lvl in Heqt; contradiction.
  - eapply prod1_not_lvl in Heqt; contradiction.
Qed.

Lemma msteps_lvl_inv s u : msteps (TLvl [] s) u -> u = TLvl [] s.
Proof.
  remember (TLvl [] s) as t; intros E; induction E; [reflexivity|].
  subst x; rewrite (pstep_lvl_inv _ _ H) in *; apply IHE; reflexivity.
Qed.

Lemma pstep_uop_inv op k u : pstep (TUOp [] op k) u ->
  exists v, u = TUOp [] op v /\ pstep k v.
Proof.
  remember (TUOp [] op k) as t; intros E; destruct E; try discriminate.
  - injection Heqt as -> ->; eauto.
  - destruct b; discriminate.
  - unfold prod1, pi_act, mk_pi in Heqt; destruct b; try discriminate; destruct phi; discriminate.
Qed.

Lemma msteps_uop_inv op k u : msteps (TUOp [] op k) u ->
  exists v, u = TUOp [] op v /\ msteps k v.
Proof.
  remember (TUOp [] op k) as t; intros E; revert k Heqt; induction E; intros k Q; subst x.
  - eexists; split; [reflexivity|constructor].
  - destruct (pstep_uop_inv _ _ _ H) as [v [-> R]].
    destruct (IHE _ eq_refl) as [w [-> S]]; exists w; split; [reflexivity|eapply rt_cons; eauto].
Qed.

Definition pi_parts t a b := pi_dom t = Some a /\ pi_cod t = Some b.

Lemma prod1_parts a b : pi_parts (prod1 a b) a b.
Proof.
  unfold pi_parts, prod1, pi_act.
  rewrite pi_dom_mk_pi, pi_cod_mk_pi; simpl; now rewrite tconcat_nil.
Qed.

Lemma pstep_parts t u : pstep t u -> forall a b, pi_parts t a b ->
  exists a' b', pi_parts u a' b' /\ pstep a a' /\ pstep b b'.
Proof.
  destruct 1; intros v z [D C]; try discriminate.
  - destruct b; discriminate.
  - destruct (prod1_parts a b) as [F G].
    assert (v = a) by congruence; assert (z = b) by congruence; subst v z.
    eauto 6 using prod1_parts.
Qed.

Lemma parts_prod1 t a b : pi_parts t a b -> norm_pi t -> t = prod1 a b.
Proof.
  destruct t; intros [D C] N; try discriminate.
  destruct phi; [|discriminate].
  simpl in *; destruct N as [_ [_ [_ [_ B]]]].
  injection D as <-; destruct psi; injection C as <-.
  - symmetry; apply mk_pi_eq_TPi; assumption.
  - reflexivity.
Qed.

Lemma pstep_pi_inv a psi b u : pstep (TPi [] a psi b) u ->
  exists a' b', u = pi_act [a'] b' /\ pstep a a' /\ pstep (pi_act psi b) b'.
Proof.
  intros E; destruct (pstep_source _ _ E) as [N _].
  simpl in N; destruct N as [_ [_ [_ [_ B]]]].
  assert (P : pi_parts (TPi [] a psi b) a (pi_act psi b)).
  { unfold pi_parts; split; [reflexivity|].
    destruct psi; [now rewrite pi_act_nil|].
    unfold pi_act; now rewrite mk_pi_eq_TPi. }
  destruct (pstep_parts _ _ E _ _ P) as [x [y [Q R]]].
  exists x, y; split; [eapply parts_prod1; [exact Q|eapply pstep_norm; eauto]|exact R].
Qed.

Lemma msteps_parts t u : msteps t u -> forall a b, pi_parts t a b ->
  exists a' b', pi_parts u a' b' /\ msteps a a' /\ msteps b b'.
Proof.
  induction 1; intros a b P.
  - exists a, b; unfold msteps; auto using rt_refl.
  - destruct (pstep_parts _ _ H _ _ P) as [c [d [Q [L M]]]].
    destruct (IHrt_step _ _ Q) as [e [f [V [J K]]]].
    exists e, f; unfold msteps in *; eauto using rt_cons.
Qed.


Lemma msteps_pi_inv a b u :
  wf_raw a -> wf_raw b -> msteps (pi_act [a] b) u ->
  exists a' b', u = pi_act [a'] b' /\ msteps a a' /\ msteps b b'.
Proof.
  intros A B E; destruct (msteps_parts _ _ E _ _ (prod1_parts a b)) as [x [y [P R]]].
  assert (W : wf_raw (prod1 a b)) by (apply wf_prod1; auto).
  exists x, y; split; [apply parts_prod1; [exact P|]|exact R].
  exact (proj1 (rt_preserves pstep_preserves _ _ W E)).
Qed.

Theorem conv_lvl_inj s r : Conv (TLvl [] s) (TLvl [] r) -> s = r.
Proof.
  intros E; destruct (conv_join _ _ E) as [w [_ [L M]]].
  apply msteps_lvl_inv in L; apply msteps_lvl_inv in M; congruence.
Qed.

Theorem conv_lvl_pi_absurd s a psi b : ~ Conv (TLvl [] s) (TPi [] a psi b).
Proof.
  intros E; destruct (conv_join _ _ E) as [w [_ [L M]]].
  apply msteps_lvl_inv in L; subst w.
  assert (P : exists c, pi_parts (TPi [] a psi b) a c)
    by (destruct psi; eexists; split; reflexivity).
  destruct P as [c P], (msteps_parts _ _ M _ _ P) as [? [? [[D _] _]]]; discriminate.
Qed.

Theorem conv_uop_inj op1 op2 k1 k2 : Conv (TUOp [] op1 k1) (TUOp [] op2 k2) ->
  op1 = op2 /\ Conv k1 k2.
Proof.
  intros E; destruct (conv_wf _ _ E) as [X Y]; rewrite wf_uop in X, Y.
  destruct (conv_join _ _ E) as [w [W [L M]]].
  destruct (msteps_uop_inv _ _ _ L) as [x [-> P]], (msteps_uop_inv _ _ _ M) as [y [Q R]].
  injection Q as -> ->; split; auto.
  apply conv_iff_joinable; auto; exists y; split; [rewrite wf_uop in W|]; auto.
Qed.
Corollary conv_u_inj k l : Conv (TU [] k) (TU [] l) -> Conv k l.
Proof. apply conv_uop_inj. Qed.
Corollary conv_levellt_inj k l : Conv (TLevelLt [] k) (TLevelLt [] l) -> Conv k l.
Proof. apply conv_uop_inj. Qed.
Corollary conv_succ_inj k l : Conv (TSucc [] k) (TSucc [] l) -> Conv k l.
Proof. apply conv_uop_inj. Qed.

Theorem conv_lvl_uop_absurd b op k : ~ Conv (TLvl [] b) (TUOp [] op k).
Proof.
  intros E; destruct (conv_join _ _ E) as [w [_ [L M]]].
  apply msteps_lvl_inv in L; destruct (msteps_uop_inv _ _ _ M) as [? [Q _]]; congruence.
Qed.
Theorem conv_uop_pi_absurd op k a psi b : ~ Conv (TUOp [] op k) (TPi [] a psi b).
Proof.
  intros E; destruct (conv_join _ _ E) as [w [_ [L M]]].
  destruct (msteps_uop_inv _ _ _ L) as [? [-> _]].
  assert (P : exists c, pi_parts (TPi [] a psi b) a c)
    by (destruct psi; eexists; split; reflexivity).
  destruct P as [c P], (msteps_parts _ _ M _ _ P) as [? [? [[D _] _]]]; discriminate.
Qed.
Corollary conv_u_pi_absurd k a b : ~ Conv (TU [] k) (prod1 a b).
Proof. unfold prod1, pi_act, mk_pi; destruct b; try apply conv_uop_pi_absurd;
  destruct phi; apply conv_uop_pi_absurd. Qed.

Theorem conv_pi_inj a1 b1 a2 b2 :
  wf_raw a1 -> wf_raw b1 -> wf_raw a2 -> wf_raw b2 ->
  Conv (pi_act [a1] b1) (pi_act [a2] b2) -> Conv a1 a2 /\ Conv b1 b2.
Proof.
  intros A B C D E; destruct (conv_join _ _ E) as [w [W [L M]]].
  destruct (msteps_parts _ _ L _ _ (prod1_parts a1 b1)) as [x [y [[X Y] [K J]]]].
  destruct (msteps_parts _ _ M _ _ (prod1_parts a2 b2)) as [x' [y' [[X' Y'] [K' J']]]].
  assert (x' = x) by congruence; assert (y' = y) by congruence; subst x' y'.
  split; apply conv_iff_joinable; try assumption.
  - exists x; split; [exact (rt_preserves pstep_preserves _ _ A K)|auto].
  - exists y; split; [exact (rt_preserves pstep_preserves _ _ B J)|auto].
Qed.

(** * Congruence. Mapping a conversion through an operation only needs
    its action on parallel steps, including the reflexive ones. *)

Lemma conv_map (f : tm -> tm)
    (F : forall t u, pstep t u -> pstep (f t) (f u)) t u :
  Conv t u -> Conv (f t) (f u).
Proof.
  induction 1; eauto using pstep_conv, pstep_refl, conv_sym, conv_trans.
Qed.

Lemma conv_map2 (f : tm -> tm -> tm)
    (F : forall a a' b b', pstep a a' -> pstep b b' -> pstep (f a b) (f a' b'))
    a a' b b' :
  Conv a a' -> Conv b b' -> Conv (f a b) (f a' b').
Proof.
  intros A B; destruct (conv_wf _ _ A) as [_ X], (conv_wf _ _ B) as [Y _].
  eapply conv_trans with (y := f a' b).
  - apply (conv_map (fun t => f t b)); auto using pstep_refl.
  - apply (conv_map (f a')); auto using pstep_refl.
Qed.

Lemma conv_tele_refl phi : wf_raw_tele phi -> Conv_tele phi phi.
Proof. induction 1; constructor; auto using conv_refl. Qed.

Lemma conv_tconcat phi phi' b b' :
  Conv_tele phi phi' -> Conv b b' -> Conv (tconcat phi b) (tconcat phi' b').
Proof.
  intros E H; induction E as [|a a' l l' A L IH].
  - now rewrite !tconcat_nil.
  - change (Conv (tconcat ([a] ++ l) b) (tconcat ([a'] ++ l') b')).
    rewrite !tconcat_assoc; apply (conv_map2 bind); auto using ps_bind.
Qed.

Lemma conv_pi_act psi psi' b b' :
  Conv_tele psi psi' -> Conv b b' -> Conv (pi_act psi b) (pi_act psi' b').
Proof.
  intros E H; induction E as [|a a' l l' A L IH].
  - now rewrite !pi_act_nil.
  - change (Conv (pi_act ([a] ++ l) b) (pi_act ([a'] ++ l') b')).
    rewrite !pi_act_app; apply (conv_map2 prod1); auto using ps_pi.
Qed.

Lemma conv_mk_pi phi phi' psi psi' b b' :
  Conv_tele phi phi' -> Conv_tele psi psi' -> Conv b b' ->
  Conv (mk_pi phi psi b) (mk_pi phi' psi' b').
Proof. rewrite !mk_pi_as_action; auto using conv_tconcat, conv_pi_act. Qed.

Lemma conv_pi phi phi' a a' psi psi' b b' :
  Conv_tele phi phi' -> Conv a a' -> Conv_tele psi psi' -> Conv b b' ->
  Conv (mk_pi phi (a :: psi) b) (mk_pi phi' (a' :: psi') b').
Proof. intros; apply conv_mk_pi; auto; constructor; assumption. Qed.

Lemma conv_TPi phi phi' a a' psi psi' b b' :
  not_pure_pi b -> not_pure_pi b' ->
  Conv_tele phi phi' -> Conv a a' -> Conv_tele psi psi' -> Conv b b' ->
  Conv (TPi phi a psi b) (TPi phi' a' psi' b').
Proof. intros; rewrite <- !mk_pi_eq_TPi by assumption; auto using conv_pi. Qed.

Lemma conv_bvar phi phi' y :
  Conv_tele phi phi' -> Conv (TBVar phi y) (TBVar phi' y).
Proof.
  intros E; pose proof (conv_tconcat _ _ _ _ E (pstep_conv _ _ (ps_bvar y))) as H.
  simpl in H; now rewrite !app_nil_r in H.
Qed.
Lemma conv_fvar phi phi' x :
  Conv_tele phi phi' -> Conv (TFVar phi x) (TFVar phi' x).
Proof.
  intros E; pose proof (conv_tconcat _ _ _ _ E (pstep_conv _ _ (ps_fvar x))) as H.
  simpl in H; now rewrite !app_nil_r in H.
Qed.
Lemma conv_lvl phi phi' s :
  Conv_tele phi phi' -> Conv (TLvl phi s) (TLvl phi' s).
Proof.
  intros E; pose proof (conv_tconcat _ _ _ _ E (pstep_conv _ _ (ps_lvl s))) as H.
  simpl in H; now rewrite !app_nil_r in H.
Qed.
Lemma conv_uop phi phi' op k k' :
  Conv_tele phi phi' -> Conv k k' -> Conv (TUOp phi op k) (TUOp phi' op k').
Proof.
  intros E K; pose proof (conv_tconcat _ _ _ _ E
    (conv_map (TUOp [] op) (ps_uop op) _ _ K)) as H.
  simpl in H; now rewrite !app_nil_r in H.
Qed.
Lemma conv_app phi phi' m m' p p' :
  Conv_tele phi phi' -> Conv m m' -> Conv p p' ->
  Conv (TApp phi m p) (TApp phi' m' p').
Proof.
  intros E M P.
  pose proof (conv_tconcat _ _ _ _ E
    (conv_map2 (TApp []) (fun _ _ _ _ => ps_app _ _ _ _) _ _ _ _ M P)) as H.
  simpl in H; now rewrite !app_nil_r in H.
Qed.

Lemma conv_lc_out l : wf_raw l -> lc_at 0 l -> Conv (TLc [] l) l.
Proof. intros; apply pstep_conv, ps_lc_out; auto using pstep_refl. Qed.
Lemma conv_unbox_out c : wf_raw c -> lc_at 0 c -> pfree c -> Conv (TUnbox [] c) c.
Proof. intros; apply pstep_conv, ps_unbox_out; auto using pstep_refl. Qed.

Lemma conv_lc phi phi' l l' :
  Conv_tele phi phi' -> Conv l l' -> lc_at 0 l -> lc_at 0 l' ->
  Conv (TLc phi l) (TLc phi' l').
Proof.
  intros E L C D; destruct (conv_wf _ _ L) as [X Y].
  assert (U : Conv (TLc [] l) (TLc [] l')).
  { eapply conv_trans; [apply conv_lc_out; assumption|].
    eapply conv_trans; [exact L|apply conv_sym, conv_lc_out; assumption]. }
  pose proof (conv_tconcat _ _ _ _ E U) as H; simpl in H; now rewrite !app_nil_r in H.
Qed.

Lemma conv_unbox phi phi' c c' :
  Conv_tele phi phi' -> Conv c c' -> lc_at 0 c -> lc_at 0 c' -> pfree c -> pfree c' ->
  Conv (TUnbox phi c) (TUnbox phi' c').
Proof.
  intros E L C D F G; destruct (conv_wf _ _ L) as [X Y].
  assert (U : Conv (TUnbox [] c) (TUnbox [] c')).
  { eapply conv_trans; [apply conv_unbox_out; assumption|].
    eapply conv_trans; [exact L|apply conv_sym, conv_unbox_out; assumption]. }
  pose proof (conv_tconcat _ _ _ _ E U) as H; simpl in H; now rewrite !app_nil_r in H.
Qed.

Lemma conv_ren_idx xi t u : Conv t u -> Conv (ren_idx xi t) (ren_idx xi u).
Proof. apply conv_map; auto using pstep_ren_idx. Qed.
Lemma conv_lift_idx m c t u : Conv t u -> Conv (lift_idx m c t) (lift_idx m c u).
Proof. apply conv_map; auto using pstep_lift_idx. Qed.
Lemma conv_shift_lvl k t u : Conv t u -> Conv (shift_lvl k t) (shift_lvl k u).
Proof. apply conv_map; auto using pstep_shift_lvl. Qed.
Lemma conv_sub_idx p p' k t u :
  Conv p p' -> Conv t u -> Conv (sub_idx p k t) (sub_idx p' k u).
Proof. apply (conv_map2 (fun q => sub_idx q k)); auto using pstep_sub_idx. Qed.

Lemma msteps_sub_lvl_conv x t q r : wf_raw t -> wf_raw q -> lc_at 0 q ->
  msteps q r -> Conv (sub_lvl q x t) (sub_lvl r x t).
Proof.
  intros W Q L R; induction R.
  - apply pstep_conv, pstep_sub_lvl; auto using pstep_refl.
  - eapply conv_trans; [apply pstep_conv, pstep_sub_lvl; [exact L|exact H|auto using pstep_refl]|].
    apply IHR; eauto using pstep_lc_at, pstep_wf_raw.
Qed.

Lemma conv_sub_lvl p p' x t u :
  lc_at 0 p -> lc_at 0 p' -> Conv p p' -> Conv t u ->
  Conv (sub_lvl p x t) (sub_lvl p' x u).
Proof.
  intros C D P T; destruct (conv_wf _ _ T) as [W _].
  destruct (conv_join _ _ P) as [w [_ [A B]]].
  destruct (conv_wf _ _ P) as [X Y].
  eapply conv_trans; [exact (msteps_sub_lvl_conv _ _ _ _ W X C A)|].
  eapply conv_trans; [apply conv_sym, (msteps_sub_lvl_conv _ _ _ _ W Y D B)|].
  apply conv_map; auto using pstep_sub_lvl, pstep_refl.
Qed.

(** * Preservation by the syntax operations. The parallel substitution
    cases need no uniform upper bound on the ambient stacks of the images. *)
Lemma wf_raw_ren_idx xi t : wf_raw t -> wf_raw (ren_idx xi t).
Proof. intros W; eapply pstep_wf_raw, pstep_ren_idx, pstep_refl, W. Qed.
Lemma wf_raw_lift_idx m c t : wf_raw t -> wf_raw (lift_idx m c t).
Proof. rewrite lift_idx_eq_ren_idx; apply wf_raw_ren_idx. Qed.
Lemma wf_raw_subst_idx sigma t :
  (forall n, wf_raw (sigma n)) -> wf_raw t -> wf_raw (subst_idx sigma t).
Proof.
  intros S W; apply (pstep_wf_raw (subst_idx sigma t)), pstep_subst_idx;
    auto using pstep_refl.
Qed.
Lemma wf_raw_sub_idx p k t : wf_raw p -> wf_raw t -> wf_raw (sub_idx p k t).
Proof.
  intros; apply (pstep_wf_raw (sub_idx p k t)), pstep_sub_idx; auto using pstep_refl.
Qed.
Lemma wf_raw_subst_lvl_par rho t :
  (forall x, wf_raw (rho x)) -> (forall x, lc_at 0 (rho x)) ->
  wf_raw t -> wf_raw (subst_lvl_par rho t).
Proof.
  intros; apply (pstep_wf_raw (subst_lvl_par rho t)), pstep_subst_lvl_par;
    auto using pstep_refl.
Qed.
Lemma wf_raw_sub_lvl p x t :
  wf_raw p -> lc_at 0 p -> wf_raw t -> wf_raw (sub_lvl p x t).
Proof.
  intros; apply (pstep_wf_raw (sub_lvl p x t)), pstep_sub_lvl; auto using pstep_refl.
Qed.
Lemma wf_raw_shift_lvl k t : wf_raw t -> wf_raw (shift_lvl k t).
Proof. intros W; eapply pstep_wf_raw, pstep_shift_lvl, pstep_refl, W. Qed.
Lemma wf_raw_lift_lvl r x t : wf_raw t -> wf_raw (lift_lvl r x t).
Proof.
  intros [N [n C]]; split; [apply norm_pi_lift_lvl, N|exists n; apply lc_at_lift_lvl, C].
Qed.
Lemma wf_raw_open_at i t : wf_raw t -> wf_raw (open_at i t).
Proof. intros W; apply wf_raw_sub_idx; [apply (pstep_source _ _ (ps_fvar i))|exact W]. Qed.
Lemma wf_raw_close_at i k t : wf_raw t -> wf_raw (close_at i k t).
Proof.
  intros [N [n C]]; split; [apply norm_pi_close_at, N|].
  exists (S (n + k)); apply lc_at_close_at; [lia|eapply lc_at_mono; [exact C|lia]].
Qed.

Lemma wf_raw_peel m b : wf_raw m -> peel1 m = Some b -> wf_raw b.
Proof.
  intros [N [n C]] E; split; [eapply peel_norm; eauto|exists (S n); eapply peel_lc; eauto].
Qed.

(** * Operational application

    Contract an explicit binder directly. For a function behind an empty
    seal, [apply_at] may also remove an argument seal and wrap the result.
    Track closure of the folded payload together with conversion. *)

Definition application_spec m p u :=
  (tm_len m > 0 -> Conv (TApp [] m p) u) /\
  (forall n, lc_at n m -> lc_at n p -> lc_at n u) /\
  (pfree m -> pfree p -> pfree u).

Lemma application_beta m p b : wf_raw m -> wf_raw p -> peel1 m = Some b ->
  application_spec m p (sub_idx p 0 b).
Proof.
  intros M P E.
  assert (R : pstep (TApp [] m p) (sub_idx p 0 b)).
  { eapply ps_beta; [apply pstep_refl, M|apply pstep_refl, P|congruence|exact E]. }
  split; [intros; apply pstep_conv, R|]; split; [intros n A B|intros A B].
  - eapply pstep_lc_at; [exact R|simpl; auto].
  - eapply pstep_pfree; [exact R|simpl; auto].
Qed.

Lemma pstep_positive m m' : pstep m m' -> tm_len m > 0 -> tm_len m' > 0.
Proof.
  intros E; rewrite <- !peel1_some_iff; intros [b B].
  destruct (pstep_peel _ _ E _ B) as [u [U _]]; eauto.
Qed.

Lemma application_unseal m m' p u :
  pstep m m' -> wf_raw p -> application_spec m' p u -> application_spec m p u.
Proof.
  intros E P [A [C F]]; split.
  - intros L; eapply conv_trans; [apply pstep_conv, ps_app; [exact E|apply pstep_refl, P]|].
    apply A; eapply pstep_positive; eauto.
  - split; eauto using pstep_lc_at, pstep_pfree.
Qed.

Lemma application_lc m p u :
  wf_raw m -> wf_raw p -> lc_at 0 m -> lc_at 0 p -> application_spec m p u ->
  application_spec (TLc [] m) (TLc [] p) (TLc [] u).
Proof.
  intros M P X Y [A [C F]]; split.
  - intros L; specialize (A L); destruct (conv_wf _ _ A) as [_ W].
    eapply conv_trans; [apply conv_app; [constructor|apply conv_lc_out; eauto|apply conv_lc_out; eauto]|].
    eapply conv_trans; [exact A|apply conv_sym, conv_lc_out; auto].
  - simpl; intuition eauto.
Qed.

Lemma application_unbox m p u :
  wf_raw m -> wf_raw p -> lc_at 0 m -> lc_at 0 p -> pfree m -> pfree p ->
  application_spec m p u -> application_spec (TUnbox [] m) (TUnbox [] p) (TUnbox [] u).
Proof.
  intros M P X Y G H [A [C F]]; split.
  - intros L; specialize (A L); destruct (conv_wf _ _ A) as [_ W].
    eapply conv_trans; [apply conv_app; [constructor|apply conv_unbox_out; eauto|apply conv_unbox_out; eauto]|].
    eapply conv_trans; [exact A|apply conv_sym, conv_unbox_out; auto].
  - simpl; intuition auto.
Qed.

Lemma wf_closed t : norm_pi t -> lc_at 0 t -> wf_raw t.
Proof. intros; split; [auto|exists 0; auto]. Qed.

Lemma application_correct m p :
  wf_raw m -> wf_raw p -> application_spec m p (apply_at m p).
Proof.
  revert p; induction m; intros q W P; destruct phi as [|hd tl];
    try solve [unfold application_spec; split; [intros L; inversion L|split; intros; assumption]];
    try solve [apply application_beta; [exact W|exact P|reflexivity]].
  - apply wf_lc in W as [N C]; pose proof (wf_closed _ N C) as M.
    assert (E : pstep (TLc [] m) m) by (apply ps_lc_out; auto using pstep_refl).
    cbn [apply_at]; destruct q; try solve [eapply application_unseal; [exact E|exact P|apply IHm; assumption]].
    destruct phi.
    + apply wf_lc in P as [K D]; apply application_lc; auto using wf_closed.
    + eapply application_unseal; [exact E|exact P|apply IHm; assumption].
  - pose proof (application_beta _ _ (TLc tl m) W P eq_refl) as A.
    simpl in A; fold_all; exact A.
  - apply wf_unbox in W as [N [C F]]; pose proof (wf_closed _ N C) as M.
    assert (E : pstep (TUnbox [] m) m) by (apply ps_unbox_out; auto using pstep_refl).
    cbn [apply_at]; destruct q; try solve [eapply application_unseal; [exact E|exact P|apply IHm; assumption]].
    destruct phi.
    + apply wf_unbox in P as [K [D G]]; apply application_unbox; auto using wf_closed.
    + eapply application_unseal; [exact E|exact P|apply IHm; assumption].
  - pose proof (application_beta _ _ (TUnbox tl m) W P eq_refl) as A.
    simpl in A; fold_all; exact A.
Qed.

Lemma apply_at_conv m p :
  wf_raw m -> wf_raw p -> tm_len m > 0 -> Conv (TApp [] m p) (apply_at m p).
Proof. intros M P L; exact (proj1 (application_correct _ _ M P) L). Qed.

Lemma apply_at_joinable phi m p b :
  wf_raw_tele phi -> wf_raw m -> wf_raw p -> peel1 m = Some b ->
  joinable (tconcat phi (apply_at m p)) (tconcat phi (sub_idx p 0 b)).
Proof.
  intros W M P E; apply conv_join, conv_tconcat; [apply conv_tele_refl, W|].
  eapply conv_trans.
  - apply conv_sym, apply_at_conv; [exact M|exact P|apply peel1_some_iff; eauto].
  - apply pstep_conv; eapply ps_beta; [apply pstep_refl, M|apply pstep_refl, P|congruence|exact E].
Qed.

Lemma lc_at_apply_at n m p :
  wf_raw m -> wf_raw p -> lc_at n m -> lc_at n p -> lc_at n (apply_at m p).
Proof. intros M P; exact (proj1 (proj2 (application_correct _ _ M P)) n). Qed.

Lemma pfree_apply_at m p :
  wf_raw m -> wf_raw p -> pfree m -> pfree p -> pfree (apply_at m p).
Proof. intros M P; exact (proj2 (proj2 (application_correct _ _ M P))). Qed.

Lemma wf_raw_apply_at m p : wf_raw m -> wf_raw p -> wf_raw (apply_at m p).
Proof.
  intros M P; split.
  - apply norm_pi_apply_at; [apply M|apply P].
  - destruct (proj2 M) as [i I], (proj2 P) as [j J].
    exists (i + j); apply lc_at_apply_at; [exact M | exact P | |].
    + eapply lc_at_mono; [exact I|lia].
    + eapply lc_at_mono; [exact J|lia].
Qed.

(** One redex at a time. [bind] supplies congruence in a prefix entry
    and under it. [prod1] does the same for normalized domains. *)
Inductive step : tm -> tm -> Prop :=
| st_beta m p : tm_len m > 0 -> step (TApp [] m p) (apply_at m p)
| st_lc_out l : step (TLc [] l) l
| st_unbox_out c : step (TUnbox [] c) c
| st_bind_l a a' b : step a a' -> step (bind a b) (bind a' b)
| st_bind_r a b b' : step b b' -> step (bind a b) (bind a b')
| st_dom a a' b : step a a' -> step (prod1 a b) (prod1 a' b)
| st_cod a b b' : step b b' -> step (prod1 a b) (prod1 a b')
| st_fun m m' p : step m m' -> step (TApp [] m p) (TApp [] m' p)
| st_arg m p p' : step p p' -> step (TApp [] m p) (TApp [] m p')
| st_uop op k k' : step k k' -> step (TUOp [] op k) (TUOp [] op k')
| st_lc l l' : step l l' -> step (TLc [] l) (TLc [] l')
| st_unbox c c' : step c c' -> step (TUnbox [] c) (TUnbox [] c').

Lemma step_tconcat phi b b' :
  step b b' -> step (tconcat phi b) (tconcat phi b').
Proof.
  intros E; induction phi.
  - now rewrite !tconcat_nil.
  - change (a :: phi) with ([a] ++ phi); rewrite !tconcat_assoc; apply st_bind_r; assumption.
Qed.

Lemma step_beta phi m p :
  tm_len m > 0 -> step (TApp phi m p) (tconcat phi (apply_at m p)).
Proof.
  intros L; pose proof (step_tconcat phi _ _ (st_beta m p L)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma step_lc_out phi l : step (TLc phi l) (tconcat phi l).
Proof.
  pose proof (step_tconcat phi _ _ (st_lc_out l)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma step_unbox_out phi c : step (TUnbox phi c) (tconcat phi c).
Proof.
  pose proof (step_tconcat phi _ _ (st_unbox_out c)) as E.
  cbn [tconcat] in E; now rewrite app_nil_r in E.
Qed.

Lemma bind_pfree a b : pfree (bind a b) <-> pfree a /\ pfree b.
Proof. destruct b; simpl; fold_all; tauto. Qed.
Lemma prod1_pfree a b : pfree (prod1 a b) <-> pfree a /\ pfree b.
Proof.
  unfold prod1, pi_act, mk_pi; destruct b; simpl; fold_all; try tauto.
  destruct phi; simpl; fold_all; tauto.
Qed.

Lemma step_pfree t u : step t u -> wf_raw t -> pfree t -> pfree u.
Proof.
  induction 1; rewrite ?wf_uop, ?wf_app, ?wf_bind, ?wf_prod1, ?bind_pfree, ?prod1_pfree;
    simpl; try solve [intuition auto].
  - intros [M P] [_ [F G]]; auto using pfree_apply_at.
  - rewrite wf_lc; intuition auto using wf_closed.
  - rewrite wf_unbox; intuition auto using wf_closed.
Qed.

Lemma step_lc_at t u : step t u -> wf_raw t -> forall n, lc_at n t -> lc_at n u.
Proof.
  induction 1; intros W n;
    rewrite ?wf_uop, ?wf_app, ?wf_bind, ?wf_prod1 in W;
    rewrite ?bind_lc, ?prod1_lc; simpl; try solve [intuition auto].
  - destruct W as [M P]; intros [_ [C D]].
    auto using lc_at_apply_at.
  - intros [_ C]; eapply lc_at_mono; [exact C|lia].
  - intros [_ [C _]]; eapply lc_at_mono; [exact C|lia].
  - apply wf_lc in W; intuition auto using wf_closed.
  - apply wf_unbox in W; intuition eauto using wf_closed, step_pfree.
Qed.

Theorem step_conv t u : wf_raw t -> step t u -> Conv t u.
Proof.
  intros W E; induction E.
  - apply wf_app in W as [M P]; apply apply_at_conv; assumption.
  - apply wf_lc in W as [N C]; apply conv_lc_out; auto using wf_closed.
  - apply wf_unbox in W as [N [C F]]; apply conv_unbox_out; auto using wf_closed.
  - apply wf_bind in W as [A B]; apply (conv_map2 bind); auto using ps_bind, conv_refl.
  - apply wf_bind in W as [A B]; apply (conv_map2 bind); auto using ps_bind, conv_refl.
  - apply wf_prod1 in W as [A B]; apply (conv_map2 prod1); auto using ps_pi, conv_refl.
  - apply wf_prod1 in W as [A B]; apply (conv_map2 prod1); auto using ps_pi, conv_refl.
  - apply wf_app in W as [M P]; apply conv_app; auto using conv_refl; constructor.
  - apply wf_app in W as [M P]; apply conv_app; auto using conv_refl; constructor.
  - rewrite wf_uop in W; apply (conv_map (TUOp [] op)); auto using ps_uop.
  - apply wf_lc in W as [N C]; apply conv_lc; [constructor| | |]; eauto using wf_closed, step_lc_at.
  - apply wf_unbox in W as [N [C F]]; apply conv_unbox; [constructor| | | | |];
      eauto using wf_closed, step_lc_at, step_pfree.
Qed.

Lemma step_wf_raw t u : wf_raw t -> step t u -> wf_raw u.
Proof. intros W E; exact (proj2 (conv_wf _ _ (step_conv _ _ W E))). Qed.

Lemma step_joinable t u : wf_raw t -> step t u -> joinable t u.
Proof. intros; apply conv_join, step_conv; assumption. Qed.
