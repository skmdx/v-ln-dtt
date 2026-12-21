From Stdlib Require Import List Arith Lia Bool ZArith.
From VLN Require Export Torsor.
Import ListNotations.

(** * 2-Axis Unified Syntax [Lambda^Pi_{LN,Box}] and Algebraic Operations
    Implements Section 3 and Section 5.3.2 of [modal_dependent_v_ln_type_theory.md]:
    - No [abs] node and no start-point label on syntax nodes.
    - Local bound variables [TBVar phi y] (index axis [nat]) and
      outer free parameters [TFVar phi x] (level axis [D]).
    - Non-empty domain encoding [TPi phi a psi b] representing [^\Phi(\Pi^{a :: \Psi} B)],
      enforcing [\Psi <> []] structurally.
    - 2-stage O(1) traversal-skipping seals [TLc phi l] and [TUnbox phi c]. *)

Unset Elimination Schemes.
Inductive tm : Type :=
| TBVar  (phi : list tm) (y : nat)
| TFVar  (phi : list tm) (x : D)
| TApp   (phi : list tm) (m p : tm)
| TSort  (phi : list tm) (l : nat)
| TPi    (phi : list tm) (a : tm) (psi : list tm) (b : tm)
| TLc    (phi : list tm) (l : tm)
| TUnbox (phi : list tm) (c : tm).
Set Elimination Schemes.

Section TmIndMut.
  Variable P : tm -> Prop.
  Variable Plist : list tm -> Prop.

  Hypothesis Hnil   : Plist [].
  Hypothesis Hcons  : forall t ts, P t -> Plist ts -> Plist (t :: ts).
  Hypothesis HBVar  : forall phi y, Plist phi -> P (TBVar phi y).
  Hypothesis HFVar  : forall phi x, Plist phi -> P (TFVar phi x).
  Hypothesis HApp   : forall phi m p, Plist phi -> P m -> P p -> P (TApp phi m p).
  Hypothesis HSort  : forall phi l, Plist phi -> P (TSort phi l).
  Hypothesis HPi    : forall phi a psi b,
    Plist phi -> P a -> Plist psi -> P b -> P (TPi phi a psi b).
  Hypothesis HLc    : forall phi l, Plist phi -> P l -> P (TLc phi l).
  Hypothesis HUnbox : forall phi c, Plist phi -> P c -> P (TUnbox phi c).

  Fixpoint tm_ind_mut (t : tm) : P t :=
    let fix go_list (ts : list tm) : Plist ts :=
      match ts with
      | [] => Hnil
      | u :: us => Hcons u us (tm_ind_mut u) (go_list us)
      end
    in
    match t with
    | TBVar phi y       => HBVar phi y (go_list phi)
    | TFVar phi x       => HFVar phi x (go_list phi)
    | TApp phi m p      => HApp phi m p (go_list phi) (tm_ind_mut m) (tm_ind_mut p)
    | TSort phi l       => HSort phi l (go_list phi)
    | TPi phi a psi b   => HPi phi a psi b (go_list phi) (tm_ind_mut a) (go_list psi) (tm_ind_mut b)
    | TLc phi l         => HLc phi l (go_list phi) (tm_ind_mut l)
    | TUnbox phi c      => HUnbox phi c (go_list phi) (tm_ind_mut c)
    end.

  Fixpoint tele_ind_mut (ts : list tm) : Plist ts :=
    match ts with
    | [] => Hnil
    | u :: us => Hcons u us (tm_ind_mut u) (tele_ind_mut us)
    end.
End TmIndMut.

Definition tm_ind (P : tm -> Prop)
  (HBVar  : forall phi y, Forall P phi -> P (TBVar phi y))
  (HFVar  : forall phi x, Forall P phi -> P (TFVar phi x))
  (HApp   : forall phi m p, Forall P phi -> P m -> P p -> P (TApp phi m p))
  (HSort  : forall phi l, Forall P phi -> P (TSort phi l))
  (HPi    : forall phi a psi b, Forall P phi -> P a -> Forall P psi -> P b -> P (TPi phi a psi b))
  (HLc    : forall phi l, Forall P phi -> P l -> P (TLc phi l))
  (HUnbox : forall phi c, Forall P phi -> P c -> P (TUnbox phi c))
  (t : tm) : P t :=
  tm_ind_mut P (Forall P)
    (Forall_nil P)
    (fun u us Hu Hus => Forall_cons u Hu Hus)
    HBVar HFVar HApp HSort HPi HLc HUnbox t.

(** ** Binder length, concatenation [\odot], and normalized [\Pi] constructor *)

Fixpoint tm_len (t : tm) : nat :=
  match t with
  | TBVar phi _     => length phi
  | TFVar phi _     => length phi
  | TApp phi _ _    => length phi
  | TSort phi _     => length phi
  | TPi phi _ _ _   => length phi
  | TLc phi l       => length phi + tm_len l
  | TUnbox phi c    => length phi + tm_len c
  end.

Definition tconcat (phi : list tm) (t : tm) : tm :=
  match t with
  | TBVar psi y       => TBVar (phi ++ psi) y
  | TFVar psi x       => TFVar (phi ++ psi) x
  | TApp psi m p      => TApp (phi ++ psi) m p
  | TSort psi l       => TSort (phi ++ psi) l
  | TPi psi a xi b    => TPi (phi ++ psi) a xi b
  | TLc psi l         => TLc (phi ++ psi) l
  | TUnbox psi c      => TUnbox (phi ++ psi) c
  end.

Definition mk_pi (phi psi : list tm) (b : tm) : tm :=
  match psi with
  | [] => tconcat phi b
  | a :: psi' =>
      match b with
      | TPi [] a2 xi c => TPi phi a (psi' ++ a2 :: xi) c
      | _              => TPi phi a psi' b
      end
  end.

Definition pi_act (psi : list tm) (b : tm) : tm := mk_pi [] psi b.

Definition pi_dom (t : tm) : option tm :=
  match t with
  | TPi [] a _ _ => Some a
  | _            => None
  end.

Definition pi_cod (t : tm) : option tm :=
  match t with
  | TPi [] _ [] b         => Some b
  | TPi [] _ (a2 :: tl) b => Some (TPi [] a2 tl b)
  | _                     => None
  end.

Fixpoint peel1 (m : tm) : option tm :=
  match m with
  | TBVar (_ :: psi) y       => Some (TBVar psi y)
  | TFVar (_ :: psi) x       => Some (TFVar psi x)
  | TApp  (_ :: psi) n q     => Some (TApp psi n q)
  | TSort (_ :: psi) l       => Some (TSort psi l)
  | TPi   (_ :: psi) a xi b  => Some (TPi psi a xi b)
  | TLc    (_ :: psi) l      => Some (TLc psi l)
  | TUnbox (_ :: psi) c      => Some (TUnbox psi c)
  | TLc    [] l              => peel1 l
  | TUnbox [] c              => peel1 c
  | _                        => None
  end.

Lemma tconcat_nil : forall t : tm, tconcat [] t = t.
Proof.
  intros []; reflexivity.
Qed.

Lemma tconcat_app : forall (phi1 phi2 : list tm) (t : tm),
  tconcat (phi1 ++ phi2) t = tconcat phi1 (tconcat phi2 t).
Proof.
  intros phi1 phi2 []; simpl; rewrite app_assoc; reflexivity.
Qed.

Lemma tm_len_tconcat : forall (phi : list tm) (t : tm),
  tm_len (tconcat phi t) = length phi + tm_len t.
Proof.
  intros phi []; simpl; rewrite length_app; lia.
Qed.

Lemma tconcat_mk_pi : forall (phi1 phi2 psi : list tm) (b : tm),
  tconcat phi1 (mk_pi phi2 psi b) = mk_pi (phi1 ++ phi2) psi b.
Proof.
  intros phi1 phi2 [|a psi'] b; simpl.
  - symmetry; apply tconcat_app.
  - destruct b; try reflexivity.
    destruct phi; reflexivity.
Qed.

Lemma pi_act_nil : forall b : tm, pi_act [] b = b.
Proof.
  intros b; apply tconcat_nil.
Qed.

Lemma pi_act_app : forall (psi1 psi2 : list tm) (b : tm),
  pi_act (psi1 ++ psi2) b = pi_act psi1 (pi_act psi2 b).
Proof.
  intros [|a1 psi1'] [|a2 psi2'] b; unfold pi_act.
  - simpl; rewrite !tconcat_nil; reflexivity.
  - simpl; rewrite tconcat_nil; reflexivity.
  - rewrite app_nil_r; simpl; rewrite (tconcat_nil b); reflexivity.
  - simpl; destruct b; try reflexivity.
    destruct phi; simpl; [rewrite <- app_assoc; reflexivity | reflexivity].
Qed.

Lemma pi_dom_mk_pi : forall (a : tm) (psi : list tm) (b : tm),
  pi_dom (mk_pi [] (a :: psi) b) = Some a.
Proof.
  intros a psi []; simpl; try reflexivity.
  destruct phi; reflexivity.
Qed.

Lemma pi_cod_mk_pi : forall (a : tm) (psi : list tm) (b : tm),
  pi_cod (mk_pi [] (a :: psi) b) = Some (mk_pi [] psi b).
Proof.
  intros a [|a2 psi'] b; simpl.
  - destruct b; try (rewrite tconcat_nil; reflexivity).
    destruct phi; simpl; reflexivity.
  - destruct b; try reflexivity.
    destruct phi; reflexivity.
Qed.

Lemma peel1_tconcat_cons : forall (a : tm) (psi : list tm) (t : tm),
  peel1 (tconcat (a :: psi) t) = Some (tconcat psi t).
Proof.
  intros a psi []; reflexivity.
Qed.

Lemma peel1_mk_pi_cons : forall (a : tm) (phi psi : list tm) (b : tm),
  peel1 (mk_pi (a :: phi) psi b) = Some (mk_pi phi psi b).
Proof.
  intros a phi [|d psi'] b; simpl.
  - apply peel1_tconcat_cons.
  - destruct b; try reflexivity.
    destruct phi0; reflexivity.
Qed.

Lemma peel1_some_iff : forall m : tm,
  (exists body, peel1 m = Some body) <-> tm_len m > 0.
Proof.
  induction m using tm_ind; simpl;
    try (destruct phi; simpl; split;
         [intros [? Hx]; discriminate | lia | intros _; lia | intros _; eexists; reflexivity]).
  - destruct phi; simpl; [exact IHm | split; [intros _; lia | intros _; eexists; reflexivity]].
  - destruct phi; simpl; [exact IHm | split; [intros _; lia | intros _; eexists; reflexivity]].
Qed.

(** ** Flattened [\Pi] normal-form invariant [norm_pi] *)

Definition not_pure_pi (t : tm) : Prop :=
  match t with
  | TPi [] _ _ _ => False
  | _            => True
  end.

Lemma mk_pi_eq_TPi : forall phi a psi b,
  not_pure_pi b -> mk_pi phi (a :: psi) b = TPi phi a psi b.
Proof.
  intros phi a psi [] H; simpl in *; try reflexivity.
  destruct phi0; [contradiction | reflexivity].
Qed.

Fixpoint norm_pi (t : tm) : Prop :=
  let fix go (ts : list tm) : Prop :=
    match ts with
    | [] => True
    | u :: us => norm_pi u /\ go us
    end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar phi _       => go phi
  | TApp phi m p      => go phi /\ norm_pi m /\ norm_pi p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi /\ norm_pi a /\ go psi /\ norm_pi b /\ not_pure_pi b
  | TLc phi l         => go phi /\ norm_pi l
  | TUnbox phi c      => go phi /\ norm_pi c
  end.

Fixpoint norm_pi_tele (ts : list tm) : Prop :=
  match ts with
  | [] => True
  | u :: us => norm_pi u /\ norm_pi_tele us
  end.

Lemma norm_pi_tele_fold : forall ts,
  (fix go (l : list tm) : Prop :=
    match l with [] => True | u :: us => norm_pi u /\ go us end) ts = norm_pi_tele ts.
Proof.
  induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma norm_pi_tele_app : forall u v : list tm,
  norm_pi_tele (u ++ v) <-> norm_pi_tele u /\ norm_pi_tele v.
Proof.
  induction u as [|a u IH]; intros v; simpl; [tauto | rewrite IH; tauto].
Qed.

Lemma norm_pi_tconcat : forall phi b,
  norm_pi_tele phi -> norm_pi b -> norm_pi (tconcat phi b).
Proof.
  intros phi [] Hphi Hb; simpl in *;
    rewrite ?norm_pi_tele_fold in *;
    rewrite norm_pi_tele_app; tauto.
Qed.

Lemma norm_pi_mk_pi : forall phi psi b,
  norm_pi_tele phi -> norm_pi_tele psi -> norm_pi b -> norm_pi (mk_pi phi psi b).
Proof.
  intros phi [|a psi'] b Hphi Hpsi Hb; simpl in *.
  - apply norm_pi_tconcat; assumption.
  - destruct Hpsi as [Ha Hpsi'].
    destruct b; simpl in *; rewrite ?norm_pi_tele_fold in *; try tauto.
    destruct phi0; simpl in *; rewrite ?norm_pi_tele_fold in *.
    + rewrite norm_pi_tele_app; simpl; tauto.
    + tauto.
Qed.

(** ** Scope Invariants: [lc_at], [lvl_below], [pfree], [fvar_in] *)

Fixpoint pfree (t : tm) : Prop :=
  let fix go (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => pfree u /\ go us end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar _ _         => False
  | TApp phi m p      => go phi /\ pfree m /\ pfree p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi /\ pfree a /\ go psi /\ pfree b
  | TLc phi l         => go phi /\ pfree l
  | TUnbox phi c      => go phi /\ pfree c
  end.

Fixpoint pfree_tele (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => pfree u /\ pfree_tele us end.

Fixpoint lc_at (n : nat) (t : tm) : Prop :=
  let fix go (k : nat) (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => lc_at k u /\ go (S k) us end
  in
  match t with
  | TBVar phi y     => go n phi /\ y < length phi + n
  | TFVar phi _     => go n phi
  | TApp phi m p    => go n phi /\ lc_at (length phi + n) m /\ lc_at (length phi + n) p
  | TSort phi _     => go n phi
  | TPi phi a psi b =>
      let n1 := length phi + n in
      go n phi /\ lc_at n1 a /\ go (S n1) psi /\ lc_at (S (length psi + n1)) b
  | TLc phi l       => go n phi /\ lc_at 0 l
  | TUnbox phi c    => go n phi /\ lc_at 0 c /\ pfree c
  end.

Fixpoint lc_at_tele (n : nat) (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => lc_at n u /\ lc_at_tele (S n) us end.

Fixpoint lvl_below (i : D) (t : tm) : Prop :=
  let fix go (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => lvl_below i u /\ go us end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar phi x       => go phi /\ d_lt x i
  | TApp phi m p      => go phi /\ lvl_below i m /\ lvl_below i p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi /\ lvl_below i a /\ go psi /\ lvl_below i b
  | TLc phi l         => go phi /\ lvl_below i l
  | TUnbox phi c      => go phi /\ pfree c
  end.

Fixpoint lvl_below_tele (i : D) (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => lvl_below i u /\ lvl_below_tele i us end.

Fixpoint fvar_not_in (i : D) (t : tm) : Prop :=
  let fix go (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => fvar_not_in i u /\ go us end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar phi x       => go phi /\ x <> i
  | TApp phi m p      => go phi /\ fvar_not_in i m /\ fvar_not_in i p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi /\ fvar_not_in i a /\ go psi /\ fvar_not_in i b
  | TLc phi l         => go phi /\ fvar_not_in i l
  | TUnbox phi c      => go phi /\ pfree c
  end.

Fixpoint fvar_not_in_tele (i : D) (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => fvar_not_in i u /\ fvar_not_in_tele i us end.

Lemma pfree_tele_fold : forall ts,
  (fix go (l : list tm) : Prop :=
    match l with [] => True | u :: us => pfree u /\ go us end) ts = pfree_tele ts.
Proof.
  induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma lc_at_tele_fold : forall ts n,
  (fix go (k : nat) (l : list tm) : Prop :=
    match l with [] => True | u :: us => lc_at k u /\ go (S k) us end) n ts = lc_at_tele n ts.
Proof.
  induction ts as [|u us IH]; intros n; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lvl_below_tele_fold : forall i ts,
  (fix go (l : list tm) : Prop :=
    match l with [] => True | u :: us => lvl_below i u /\ go us end) ts = lvl_below_tele i ts.
Proof.
  intros i ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma fvar_not_in_tele_fold : forall i ts,
  (fix go (l : list tm) : Prop :=
    match l with [] => True | u :: us => fvar_not_in i u /\ go us end) ts = fvar_not_in_tele i ts.
Proof.
  intros i ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

(** ** Orthogonal Shifts and Lifts: [lift_idx], [shift_lvl], [lift_lvl] *)

Fixpoint lift_idx (m c : nat) (t : tm) : tm :=
  let fix go (c0 : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => lift_idx m c0 u :: go (S c0) us
    end
  in
  match t with
  | TBVar theta y =>
      let th' := go c theta in
      if Nat.ltb y (length theta + c) then TBVar th' y else TBVar th' (y + m)
  | TFVar theta x =>
      TFVar (go c theta) x
  | TApp theta n p =>
      TApp (go c theta) (lift_idx m (length theta + c) n) (lift_idx m (length theta + c) p)
  | TSort theta l =>
      TSort (go c theta) l
  | TPi theta a psi b =>
      let c1 := length theta + c in
      TPi (go c theta) (lift_idx m c1 a) (go (S c1) psi) (lift_idx m (S (length psi + c1)) b)
  | TLc theta l =>
      TLc (go c theta) l
  | TUnbox theta u =>
      TUnbox (go c theta) u
  end.

Fixpoint lift_idx_tele (m c : nat) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => lift_idx m c u :: lift_idx_tele m (S c) us
  end.

Fixpoint shift_lvl (k : Z) (t : tm) : tm :=
  let fix go (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => shift_lvl k u :: go us
    end
  in
  match t with
  | TBVar phi y       => TBVar (go phi) y
  | TFVar phi x       => TFVar (go phi) (d_shift x k)
  | TApp phi m p      => TApp (go phi) (shift_lvl k m) (shift_lvl k p)
  | TSort phi l       => TSort (go phi) l
  | TPi phi a psi b   => TPi (go phi) (shift_lvl k a) (go psi) (shift_lvl k b)
  | TLc phi l         => TLc (go phi) (shift_lvl k l)
  | TUnbox phi c      => TUnbox (go phi) c
  end.

Fixpoint shift_lvl_tele (k : Z) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => shift_lvl k u :: shift_lvl_tele k us
  end.

Fixpoint lift_lvl (r : nat) (x : D) (t : tm) : tm :=
  let fix go (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => lift_lvl r x u :: go us
    end
  in
  match t with
  | TBVar theta y => TBVar (go theta) y
  | TFVar theta z =>
      if d_ltb z x then TFVar (go theta) z
      else TFVar (go theta) (d_shift z (Z.of_nat r))
  | TApp theta m p => TApp (go theta) (lift_lvl r x m) (lift_lvl r x p)
  | TSort theta l => TSort (go theta) l
  | TPi theta a psi b =>
      TPi (go theta) (lift_lvl r x a) (go psi) (lift_lvl r x b)
  | TLc theta l => TLc (go theta) (lift_lvl r x l)
  | TUnbox theta c => TUnbox (go theta) c
  end.

Fixpoint lift_lvl_tele (r : nat) (x : D) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => lift_lvl r x u :: lift_lvl_tele r x us
  end.

(** ** Substitutions, [@], and Cross-Axis Bridge ([open_at] / [close_at]) *)

Fixpoint sub_idx (p : tm) (k : nat) (q : tm) : tm :=
  let fix go (k0 : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => sub_idx p k0 u :: go (S k0) us
    end
  in
  match q with
  | TBVar theta y =>
      let th' := go k theta in
      let target := length theta + k in
      if Nat.ltb y target then TBVar th' y
      else if Nat.eqb y target then tconcat th' (lift_idx target 0 p)
      else TBVar th' (y - 1)
  | TFVar theta x =>
      TFVar (go k theta) x
  | TApp theta m n =>
      let k1 := length theta + k in
      TApp (go k theta) (sub_idx p k1 m) (sub_idx p k1 n)
  | TSort theta l =>
      TSort (go k theta) l
  | TPi theta a psi b =>
      let k1 := length theta + k in
      mk_pi (go k theta) (sub_idx p k1 a :: go (S k1) psi) (sub_idx p (S (length psi + k1)) b)
  | TLc theta l =>
      TLc (go k theta) l
  | TUnbox theta c =>
      TUnbox (go k theta) c
  end.

Fixpoint sub_idx_tele (p : tm) (k : nat) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => sub_idx p k u :: sub_idx_tele p (S k) us
  end.

Fixpoint apply_at (m p : tm) : tm :=
  match m with
  | TBVar (_ :: psi) y       => sub_idx p 0 (TBVar psi y)
  | TFVar (_ :: psi) x       => sub_idx p 0 (TFVar psi x)
  | TApp  (_ :: psi) n q     => sub_idx p 0 (TApp psi n q)
  | TSort (_ :: psi) l       => sub_idx p 0 (TSort psi l)
  | TPi   (_ :: psi) a xi b  => sub_idx p 0 (TPi psi a xi b)
  | TLc   (_ :: psi) l       => TLc (sub_idx_tele p 0 psi) l
  | TUnbox (_ :: psi) c      => TUnbox (sub_idx_tele p 0 psi) c
  | TLc   [] l =>
      match p with
      | TLc [] p1 => TLc [] (apply_at l p1)
      | _         => apply_at l p
      end
  | TUnbox [] c =>
      match p with
      | TUnbox [] p0 => TUnbox [] (apply_at c p0)
      | _            => apply_at c p
      end
  | _ => m
  end.

Fixpoint sub_lvl (p : tm) (x : D) (q : tm) : tm :=
  let fix go (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => sub_lvl p x u :: go us
    end
  in
  match q with
  | TBVar theta y => TBVar (go theta) y
  | TFVar theta z =>
      let th' := go theta in
      if d_ltb z x then TFVar th' z
      else if d_eqb z x then tconcat th' p
      else TFVar th' (d_shift z (-1)%Z)
  | TApp theta m n =>
      TApp (go theta) (sub_lvl p x m) (sub_lvl p x n)
  | TSort theta l =>
      TSort (go theta) l
  | TPi theta a psi b =>
      mk_pi (go theta) (sub_lvl p x a :: go psi) (sub_lvl p x b)
  | TLc theta l =>
      TLc (go theta) (sub_lvl p x l)
  | TUnbox theta c =>
      TUnbox (go theta) c
  end.

Fixpoint sub_lvl_tele (p : tm) (x : D) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => sub_lvl p x u :: sub_lvl_tele p x us
  end.

Definition open_at (i : D) (r : tm) : tm :=
  sub_idx (TFVar [] i) 0 r.

Fixpoint fvar_in_b (i : D) (t : tm) : bool :=
  let fix go (ts : list tm) : bool :=
    match ts with [] => false | u :: us => fvar_in_b i u || go us end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar phi x       => go phi || d_eqb x i
  | TApp phi m p      => go phi || fvar_in_b i m || fvar_in_b i p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi || fvar_in_b i a || go psi || fvar_in_b i b
  | TLc phi l         => go phi || fvar_in_b i l
  | TUnbox phi _      => go phi
  end.

Fixpoint fvar_in_b_tele (i : D) (ts : list tm) : bool :=
  match ts with [] => false | u :: us => fvar_in_b i u || fvar_in_b_tele i us end.

Lemma fvar_in_b_tele_fold : forall i ts,
  (fix go (l : list tm) : bool :=
    match l with [] => false | u :: us => fvar_in_b i u || go us end) ts = fvar_in_b_tele i ts.
Proof.
  intros i ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Fixpoint close_at (i : D) (k : nat) (q : tm) : tm :=
  let fix go (k0 : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => close_at i k0 u :: go (S k0) us
    end
  in
  match q with
  | TBVar theta y =>
      let th' := go k theta in
      let c1 := length theta + k in
      if Nat.ltb y c1 then TBVar th' y else TBVar th' (S y)
  | TFVar theta z =>
      let th' := go k theta in
      if d_eqb z i then TBVar th' (length theta + k) else TFVar th' z
  | TApp theta m n =>
      let c1 := length theta + k in
      TApp (go k theta) (close_at i c1 m) (close_at i c1 n)
  | TSort theta l =>
      TSort (go k theta) l
  | TPi theta a psi b =>
      let c1 := length theta + k in
      TPi (go k theta) (close_at i c1 a) (go (S c1) psi) (close_at i (S (length psi + c1)) b)
  | TLc theta l =>
      if fvar_in_b i l
      then tconcat (go k theta) (close_at i (length theta + k) l)
      else TLc (go k theta) l
  | TUnbox theta c =>
      TUnbox (go k theta) c
  end.

Fixpoint close_at_tele (i : D) (k : nat) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => close_at i k u :: close_at_tele i (S k) us
  end.

(** ** Fold lemmas for nested fixpoints *)

Lemma lift_idx_tele_fold : forall m ts c,
  (fix go (c0 : nat) (l : list tm) : list tm :=
    match l with [] => [] | u :: us => lift_idx m c0 u :: go (S c0) us end) c ts
  = lift_idx_tele m c ts.
Proof.
  intros m ts; induction ts as [|u us IH]; intros c; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma shift_lvl_tele_fold : forall k ts,
  (fix go (l : list tm) : list tm :=
    match l with [] => [] | u :: us => shift_lvl k u :: go us end) ts
  = shift_lvl_tele k ts.
Proof.
  intros k ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lift_lvl_tele_fold : forall r x ts,
  (fix go (l : list tm) : list tm :=
    match l with [] => [] | u :: us => lift_lvl r x u :: go us end) ts
  = lift_lvl_tele r x ts.
Proof.
  intros r x ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma sub_idx_tele_fold : forall p ts k,
  (fix go (k0 : nat) (l : list tm) : list tm :=
    match l with [] => [] | u :: us => sub_idx p k0 u :: go (S k0) us end) k ts
  = sub_idx_tele p k ts.
Proof.
  intros p ts; induction ts as [|u us IH]; intros k; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma sub_lvl_tele_fold : forall p x ts,
  (fix go (l : list tm) : list tm :=
    match l with [] => [] | u :: us => sub_lvl p x u :: go us end) ts
  = sub_lvl_tele p x ts.
Proof.
  intros p x ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma close_at_tele_fold : forall i ts k,
  (fix go (k0 : nat) (l : list tm) : list tm :=
    match l with [] => [] | u :: us => close_at i k0 u :: go (S k0) us end) k ts
  = close_at_tele i k ts.
Proof.
  intros i ts; induction ts as [|u us IH]; intros k; simpl; [reflexivity | f_equal; apply IH].
Qed.

Ltac fold_lem lem := repeat (progress (rewrite ?lem in *)).

Ltac fold_all :=
  fold norm_pi_tele pfree_tele lc_at_tele in *;
  fold_lem lvl_below_tele_fold;
  fold_lem fvar_not_in_tele_fold;
  fold_lem fvar_in_b_tele_fold;
  fold_lem lift_idx_tele_fold;
  fold_lem shift_lvl_tele_fold;
  fold_lem lift_lvl_tele_fold;
  fold_lem sub_idx_tele_fold;
  fold_lem sub_lvl_tele_fold;
  fold_lem close_at_tele_fold.

(** ** Length and concatenation distribution lemmas *)

Lemma lift_idx_tele_length : forall m c ts,
  length (lift_idx_tele m c ts) = length ts.
Proof.
  intros m c ts; revert c; induction ts as [|u us IH]; intros c; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma shift_lvl_tele_length : forall k ts,
  length (shift_lvl_tele k ts) = length ts.
Proof.
  intros k ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lift_lvl_tele_length : forall r x ts,
  length (lift_lvl_tele r x ts) = length ts.
Proof.
  intros r x ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma sub_idx_tele_length : forall p k ts,
  length (sub_idx_tele p k ts) = length ts.
Proof.
  intros p k ts; revert k; induction ts as [|u us IH]; intros k; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma sub_lvl_tele_length : forall p x ts,
  length (sub_lvl_tele p x ts) = length ts.
Proof.
  intros p x ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma close_at_tele_length : forall i k ts,
  length (close_at_tele i k ts) = length ts.
Proof.
  intros i k ts; revert k; induction ts as [|u us IH]; intros k; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lift_idx_tele_app : forall m c u v,
  lift_idx_tele m c (u ++ v) = lift_idx_tele m c u ++ lift_idx_tele m (length u + c) v.
Proof.
  intros m c u v; revert c; induction u as [|a u IH]; intros c; simpl.
  - reflexivity.
  - f_equal; rewrite IH; replace (S (length u + c)) with (length u + S c) by lia; reflexivity.
Qed.

Lemma shift_lvl_tele_app : forall k u v,
  shift_lvl_tele k (u ++ v) = shift_lvl_tele k u ++ shift_lvl_tele k v.
Proof.
  intros k u v; induction u as [|a u IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lift_lvl_tele_app : forall r x u v,
  lift_lvl_tele r x (u ++ v) = lift_lvl_tele r x u ++ lift_lvl_tele r x v.
Proof.
  intros r x u v; induction u as [|a u IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma sub_idx_tele_app : forall p k u v,
  sub_idx_tele p k (u ++ v) = sub_idx_tele p k u ++ sub_idx_tele p (length u + k) v.
Proof.
  intros p k u v; revert k; induction u as [|a u IH]; intros k; simpl.
  - reflexivity.
  - f_equal; rewrite IH; replace (S (length u + k)) with (length u + S k) by lia; reflexivity.
Qed.

Lemma sub_lvl_tele_app : forall p x u v,
  sub_lvl_tele p x (u ++ v) = sub_lvl_tele p x u ++ sub_lvl_tele p x v.
Proof.
  intros p x u v; induction u as [|a u IH]; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma lift_idx_tconcat : forall m c phi b,
  lift_idx m c (tconcat phi b) =
  tconcat (lift_idx_tele m c phi) (lift_idx m (length phi + c) b).
Proof.
  intros m c phi []; simpl; fold_all;
    rewrite ?lift_idx_tele_app, ?length_app;
    try reflexivity.
  - replace (length phi + length phi0 + c) with (length phi0 + (length phi + c)) by lia.
    destruct (Nat.ltb y (length phi0 + (length phi + c))); reflexivity.
  - replace (length phi + length phi0 + c) with (length phi0 + (length phi + c)) by lia; reflexivity.
  - replace (length phi + length phi0 + c) with (length phi0 + (length phi + c)) by lia; reflexivity.
Qed.

Lemma lift_idx_mk_pi : forall m c phi psi b,
  lift_idx m c (mk_pi phi psi b) =
  mk_pi (lift_idx_tele m c phi)
        (lift_idx_tele m (length phi + c) psi)
        (lift_idx m (length psi + (length phi + c)) b).
Proof.
  intros m c phi [|a psi'] b; simpl.
  - apply lift_idx_tconcat.
  - replace (length psi' + S (length phi + c)) with (S (length psi' + (length phi + c))) by lia.
    destruct b; simpl; fold_all; try reflexivity.
    + destruct (Nat.ltb y (length phi0 + S (length psi' + (length phi + c)))); reflexivity.
    + destruct phi0; simpl; fold_all.
      * rewrite lift_idx_tele_app, length_app; simpl.
        replace (length psi' + S (length phi + c)) with (S (length psi' + (length phi + c))) by lia.
        f_equal; f_equal; lia.
      * reflexivity.
Qed.

Lemma shift_lvl_tconcat : forall k phi b,
  shift_lvl k (tconcat phi b) = tconcat (shift_lvl_tele k phi) (shift_lvl k b).
Proof.
  intros k phi []; simpl; fold_all; rewrite shift_lvl_tele_app; reflexivity.
Qed.

Lemma shift_lvl_mk_pi : forall k phi psi b,
  shift_lvl k (mk_pi phi psi b) =
  mk_pi (shift_lvl_tele k phi) (shift_lvl_tele k psi) (shift_lvl k b).
Proof.
  intros k phi [|a psi'] b; simpl.
  - apply shift_lvl_tconcat.
  - destruct b; simpl; fold_all; try reflexivity.
    destruct phi0; simpl; fold_all; [rewrite shift_lvl_tele_app; reflexivity | reflexivity].
Qed.

Lemma lift_lvl_tconcat : forall r x phi b,
  lift_lvl r x (tconcat phi b) = tconcat (lift_lvl_tele r x phi) (lift_lvl r x b).
Proof.
  intros r x phi []; simpl; fold_all; rewrite lift_lvl_tele_app; try reflexivity.
  destruct (d_ltb x0 x); reflexivity.
Qed.

Lemma lift_lvl_mk_pi : forall r x phi psi b,
  lift_lvl r x (mk_pi phi psi b) =
  mk_pi (lift_lvl_tele r x phi) (lift_lvl_tele r x psi) (lift_lvl r x b).
Proof.
  intros r x phi [|a psi'] b; simpl.
  - apply lift_lvl_tconcat.
  - destruct b; simpl; fold_all; try reflexivity.
    + destruct (d_ltb x0 x); reflexivity.
    + destruct phi0; simpl; fold_all; [rewrite lift_lvl_tele_app; reflexivity | reflexivity].
Qed.

Lemma sub_idx_tconcat : forall p k phi b,
  sub_idx p k (tconcat phi b) =
  tconcat (sub_idx_tele p k phi) (sub_idx p (length phi + k) b).
Proof.
  intros p k phi []; simpl; fold_all;
    rewrite ?sub_idx_tele_app, ?length_app;
    try reflexivity.
  - replace (length phi + length phi0 + k) with (length phi0 + (length phi + k)) by lia.
    destruct (Nat.ltb y (length phi0 + (length phi + k))); [reflexivity |].
    destruct (Nat.eqb y (length phi0 + (length phi + k))); [apply tconcat_app | reflexivity].
  - replace (length phi + length phi0 + k) with (length phi0 + (length phi + k)) by lia; reflexivity.
  - replace (length phi + length phi0 + k) with (length phi0 + (length phi + k)) by lia.
    destruct (sub_idx p (S (length psi + (length phi0 + (length phi + k)))) b);
      simpl; try reflexivity.
    destruct phi1; reflexivity.
Qed.

Lemma sub_idx_mk_pi : forall p k phi psi b,
  sub_idx p k (mk_pi phi psi b) =
  mk_pi (sub_idx_tele p k phi)
        (sub_idx_tele p (length phi + k) psi)
        (sub_idx p (length psi + (length phi + k)) b).
Proof.
  intros p k phi [|a psi'] b; simpl.
  - apply sub_idx_tconcat.
  - replace (length psi' + S (length phi + k)) with (S (length psi' + (length phi + k))) by lia.
    destruct b; simpl; fold_all; try reflexivity.
    destruct phi0; simpl; fold_all.
    + rewrite sub_idx_tele_app, length_app; simpl.
      replace (length psi' + S (length phi + k)) with (S (length psi' + (length phi + k))) by lia.
      replace (S (length psi' + S (length psi) + (length phi + k)))
         with (S (length psi + S (length psi' + (length phi + k)))) by lia.
      destruct (sub_idx p (S (length psi + S (length psi' + (length phi + k)))) b2);
        simpl; try reflexivity.
      destruct phi0; simpl; [rewrite <- app_assoc; reflexivity | reflexivity].
    + reflexivity.
Qed.

Lemma sub_lvl_tconcat : forall p x phi b,
  sub_lvl p x (tconcat phi b) =
  tconcat (sub_lvl_tele p x phi) (sub_lvl p x b).
Proof.
  intros p x phi []; simpl; fold_all; rewrite ?sub_lvl_tele_app; try reflexivity.
  - destruct (d_ltb x0 x); [reflexivity |].
    destruct (d_eqb x0 x); [apply tconcat_app | reflexivity].
  - destruct (sub_lvl p x b); simpl; try reflexivity.
    destruct phi1; reflexivity.
Qed.

Lemma sub_lvl_mk_pi : forall p x phi psi b,
  sub_lvl p x (mk_pi phi psi b) =
  mk_pi (sub_lvl_tele p x phi) (sub_lvl_tele p x psi) (sub_lvl p x b).
Proof.
  intros p x phi [|a psi'] b; simpl.
  - apply sub_lvl_tconcat.
  - destruct b; simpl; fold_all; try reflexivity.
    destruct phi0; simpl; fold_all.
    + rewrite sub_lvl_tele_app; simpl.
      destruct (sub_lvl p x b2); simpl; try reflexivity.
      destruct phi0; simpl; [rewrite <- app_assoc; reflexivity | reflexivity].
    + reflexivity.
Qed.

#[local] Arguments mk_pi : simpl never.

(** ** Preservation of [norm_pi] across all operations *)

Lemma norm_pi_lift_idx : forall m t c,
  norm_pi t -> norm_pi (lift_idx m c t).
Proof.
  intros m.
  refine (tm_ind_mut
    (fun t => forall c, norm_pi t -> norm_pi (lift_idx m c t))
    (fun ts => forall c, norm_pi_tele ts -> norm_pi_tele (lift_idx_tele m c ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H1; split; auto.
  - destruct (Nat.ltb y (length phi + c)); simpl; fold_all; auto.
  - auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]]; repeat split; auto.
    destruct b; simpl in *; fold_all; try exact I.
    + match goal with |- context[if ?cond then _ else _] => destruct cond end; exact I.
    + destruct phi0; [contradiction | exact I].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Lemma norm_pi_shift_lvl : forall k t,
  norm_pi t -> norm_pi (shift_lvl k t).
Proof.
  intros k.
  refine (tm_ind_mut
    (fun t => norm_pi t -> norm_pi (shift_lvl k t))
    (fun ts => norm_pi_tele ts -> norm_pi_tele (shift_lvl_tele k ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]]; repeat split; auto.
    destruct b; simpl in *; fold_all; try exact I.
    destruct phi0; [contradiction | exact I].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Lemma norm_pi_sub_idx : forall p t k,
  norm_pi p -> norm_pi t -> norm_pi (sub_idx p k t).
Proof.
  intros p.
  refine (tm_ind_mut
    (fun t => forall k, norm_pi p -> norm_pi t -> norm_pi (sub_idx p k t))
    (fun ts => forall k, norm_pi p -> norm_pi_tele ts -> norm_pi_tele (sub_idx_tele p k ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H2; split; auto.
  - destruct (Nat.ltb y (length phi + k)); [simpl; fold_all; auto |].
    destruct (Nat.eqb y (length phi + k)); [| simpl; fold_all; auto].
    apply norm_pi_tconcat; [auto | apply norm_pi_lift_idx; assumption].
  - auto.
  - destruct H3 as [Hphi [Hm Hn]]; repeat split; auto.
  - auto.
  - destruct H4 as [Hphi [Ha [Hpsi [Hb _]]]].
    apply (norm_pi_mk_pi _ (_ :: _) _); [auto | simpl; split; auto | auto].
  - destruct H2; split; auto.
  - destruct H2; split; auto.
Qed.

Lemma norm_pi_tele_sub_idx : forall p k ts,
  norm_pi p -> norm_pi_tele ts -> norm_pi_tele (sub_idx_tele p k ts).
Proof.
  intros p k ts; revert k; induction ts as [|u us IH]; intros k Hp Hts; simpl in *; [exact I |].
  destruct Hts; split; [apply norm_pi_sub_idx; assumption | apply IH; assumption].
Qed.

Lemma norm_pi_apply_at : forall m p,
  norm_pi m -> norm_pi p -> norm_pi (apply_at m p).
Proof.
  induction m using tm_ind; intros q Hm Hq; destruct phi as [|hd tl];
    try (exact Hm);
    try (cbn [apply_at]; apply norm_pi_sub_idx; [exact Hq | simpl in *; fold_all; tauto]).
  - simpl in Hm |- *; fold_all; destruct Hm as [_ Hl].
    destruct q; try (apply IHm; assumption).
    destruct phi; [simpl in *; fold_all; split; [exact I | apply IHm; tauto] | apply IHm; assumption].
  - simpl in Hm |- *; fold_all; destruct Hm as [[_ Hpsi] Hl].
    split; [apply norm_pi_tele_sub_idx; assumption | exact Hl].
  - simpl in Hm |- *; fold_all; destruct Hm as [_ Hc].
    destruct q; try (apply IHm; assumption).
    destruct phi; [simpl in *; fold_all; split; [exact I | apply IHm; tauto] | apply IHm; assumption].
  - simpl in Hm |- *; fold_all; destruct Hm as [[_ Hpsi] Hc].
    split; [apply norm_pi_tele_sub_idx; assumption | exact Hc].
Qed.

Lemma norm_pi_sub_lvl : forall p x t,
  norm_pi p -> norm_pi t -> norm_pi (sub_lvl p x t).
Proof.
  intros p x.
  refine (tm_ind_mut
    (fun t => norm_pi p -> norm_pi t -> norm_pi (sub_lvl p x t))
    (fun ts => norm_pi p -> norm_pi_tele ts -> norm_pi_tele (sub_lvl_tele p x ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H2; split; auto.
  - auto.
  - destruct (d_ltb x0 x); [simpl; fold_all; auto |].
    destruct (d_eqb x0 x); [apply norm_pi_tconcat; auto | simpl; fold_all; auto].
  - destruct H3 as [Hphi [Hm Hn]]; repeat split; auto.
  - auto.
  - destruct H4 as [Hphi [Ha [Hpsi [Hb _]]]].
    apply (norm_pi_mk_pi _ (_ :: _) _); [auto | simpl; split; auto | auto].
  - destruct H2; split; auto.
  - destruct H2; split; auto.
Qed.

(** ** Orthogonal Commutativity & Invariance Laws (Section 3.3) *)

Theorem shift_lvl_lift_idx_comm : forall (k : Z) (m c : nat) (t : tm),
  shift_lvl k (lift_idx m c t) = lift_idx m c (shift_lvl k t).
Proof.
  intros k m c t; revert t c.
  refine (tm_ind_mut
    (fun t => forall c, shift_lvl k (lift_idx m c t) = lift_idx m c (shift_lvl k t))
    (fun ts => forall c, shift_lvl_tele k (lift_idx_tele m c ts) = lift_idx_tele m c (shift_lvl_tele k ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; rewrite ?shift_lvl_tele_length.
  - reflexivity.
  - f_equal; auto.
  - destruct (Nat.ltb y (length phi + c)); simpl; fold_all; f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Theorem lift_lvl_lift_idx_comm : forall (r : nat) (x : D) (m c : nat) (t : tm),
  lift_lvl r x (lift_idx m c t) = lift_idx m c (lift_lvl r x t).
Proof.
  intros r x m c t; revert t c.
  refine (tm_ind_mut
    (fun t => forall c, lift_lvl r x (lift_idx m c t) = lift_idx m c (lift_lvl r x t))
    (fun ts => forall c, lift_lvl_tele r x (lift_idx_tele m c ts) = lift_idx_tele m c (lift_lvl_tele r x ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; rewrite ?lift_lvl_tele_length.
  - reflexivity.
  - f_equal; auto.
  - destruct (Nat.ltb y (length phi + c)); simpl; fold_all; f_equal; auto.
  - destruct (d_ltb x0 x); simpl; fold_all; f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma lift_idx_zero : forall c t, lift_idx 0 c t = t.
Proof.
  intros c t; revert t c.
  refine (tm_ind_mut
    (fun t => forall c, lift_idx 0 c t = t)
    (fun ts => forall c, lift_idx_tele 0 c ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all.
  - reflexivity.
  - f_equal; auto.
  - rewrite H; destruct (Nat.ltb y (length phi + c)); [reflexivity | f_equal; lia].
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma shift_lvl_zero : forall t, shift_lvl 0%Z t = t.
Proof.
  refine (tm_ind_mut
    (fun t => shift_lvl 0%Z t = t)
    (fun ts => shift_lvl_tele 0%Z ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; try (f_equal; auto; apply d_shift_zero).
Qed.

Lemma shift_lvl_add : forall k1 k2 t,
  shift_lvl k2 (shift_lvl k1 t) = shift_lvl (k1 + k2)%Z t.
Proof.
  intros k1 k2.
  refine (tm_ind_mut
    (fun t => shift_lvl k2 (shift_lvl k1 t) = shift_lvl (k1 + k2)%Z t)
    (fun ts => shift_lvl_tele k2 (shift_lvl_tele k1 ts) = shift_lvl_tele (k1 + k2)%Z ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; try (f_equal; auto; apply d_shift_add).
Qed.

Lemma shift_lvl_tele_add : forall k1 k2 ts,
  shift_lvl_tele k2 (shift_lvl_tele k1 ts) = shift_lvl_tele (k1 + k2)%Z ts.
Proof.
  intros k1 k2 ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; [apply shift_lvl_add | exact IH]].
Qed.

Lemma shift_lvl_tele_zero : forall ts, shift_lvl_tele 0%Z ts = ts.
Proof.
  induction ts as [|u us IH]; simpl; [reflexivity | f_equal; [apply shift_lvl_zero | exact IH]].
Qed.

Theorem shift_lvl_pfree_id : forall k t,
  pfree t -> shift_lvl k t = t.
Proof.
  intros k.
  refine (tm_ind_mut
    (fun t => pfree t -> shift_lvl k t = t)
    (fun ts => pfree_tele ts -> shift_lvl_tele k ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try contradiction; try (f_equal; tauto).
Qed.

Theorem lift_lvl_below_id : forall r i x t,
  lvl_below i t -> d_le i x -> lift_lvl r x t = t.
Proof.
  intros r i x.
  refine (tm_ind_mut
    (fun t => lvl_below i t -> d_le i x -> lift_lvl r x t = t)
    (fun ts => lvl_below_tele i ts -> d_le i x -> lift_lvl_tele r x ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try (f_equal; tauto; fail).
  destruct H0 as [Hphi Hlt].
  assert (d_ltb x0 x = true) as E by (apply d_ltb_spec; eapply d_lt_le_trans; eauto).
  rewrite E; f_equal; auto.
Qed.

Theorem lift_idx_lc_id : forall t n m c,
  lc_at n t -> n <= c -> lift_idx m c t = t.
Proof.
  refine (tm_ind_mut
    (fun t => forall n m c, lc_at n t -> n <= c -> lift_idx m c t = t)
    (fun ts => forall n m c, lc_at_tele n ts -> n <= c -> lift_idx_tele m c ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - reflexivity.
  - destruct H1 as [Hu Hus]; f_equal; [eapply H; eauto | eapply H0; [exact Hus | lia]].
  - destruct H0 as [Hphi Hy].
    assert (Nat.ltb y (length phi + c) = true) as E by (apply Nat.ltb_lt; lia).
    rewrite E; f_equal; eapply H; eauto.
  - f_equal; eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; f_equal; [eapply H; eauto | eapply H0; [exact Hm | lia] | eapply H1; [exact Hp | lia]].
  - f_equal; eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; f_equal.
    + eapply H; eauto.
    + eapply H0; [exact Ha | lia].
    + eapply H1; [exact Hpsi | lia].
    + eapply H2; [exact Hb | lia].
  - destruct H1 as [Hphi _]; f_equal; eapply H; eauto.
  - destruct H1 as [Hphi _]; f_equal; eapply H; eauto.
Qed.

Theorem sub_idx_lc_id : forall q n p k,
  norm_pi q -> lc_at n q -> n <= k -> sub_idx p k q = q.
Proof.
  refine (tm_ind_mut
    (fun q => forall n p k, norm_pi q -> lc_at n q -> n <= k -> sub_idx p k q = q)
    (fun ts => forall n p k, norm_pi_tele ts -> lc_at_tele n ts -> n <= k -> sub_idx_tele p k ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - reflexivity.
  - destruct H1, H2; f_equal; [eapply H; eauto | eapply H0; [assumption | eassumption | lia]].
  - destruct H1 as [Hphi Hy].
    assert (Nat.ltb y (length phi + k) = true) as E by (apply Nat.ltb_lt; lia).
    rewrite E; f_equal; eapply H; eauto.
  - f_equal; eapply H; eauto.
  - destruct H2 as [Hnphi [Hnm Hnp]], H3 as [Hphi [Hm Hp]]; f_equal;
      [eapply H; eauto | eapply H0; [exact Hnm | exact Hm | lia] | eapply H1; [exact Hnp | exact Hp | lia]].
  - f_equal; eapply H; eauto.
  - destruct H3 as [Hnphi [Hna [Hnpsi [Hnb Hnp]]]], H4 as [Hphi [Ha [Hpsi Hb]]].
    assert (Hb_eq : sub_idx p (S (length psi + (length phi + k))) b = b)
      by (eapply H2; [exact Hnb | exact Hb | lia]).
    rewrite Hb_eq, mk_pi_eq_TPi by exact Hnp; f_equal.
    + eapply H; eauto.
    + eapply H0; [exact Hna | exact Ha | lia].
    + eapply H1; [exact Hnpsi | exact Hpsi | lia].
  - destruct H1, H2; f_equal; eapply H; eauto.
  - destruct H1, H2; f_equal; eapply H; eauto.
Qed.

(** ** Master Parallel Renaming & Substitution Engine (Index & Level Axes)
    Following the Autosubst sigma-calculus methodology, we define general
    parallel index renaming [ren_idx], parallel index substitution [subst_idx],
    and parallel level substitution [subst_lvl_par]. Every single single-variable
    lifting, weakening, substitution, cancellation, commutation, and scope-bound
    lemma follows as a short pointwise corollary without manual cutoff arithmetic. *)

Lemma mk_pi_assoc : forall phi psi1 psi2 c,
  mk_pi phi psi1 (mk_pi [] psi2 c) = mk_pi phi (psi1 ++ psi2) c.
Proof.
  intros phi [|a1 tl1] psi2 c.
  - unfold mk_pi at 1; rewrite tconcat_mk_pi, app_nil_r; reflexivity.
  - destruct psi2 as [|a2 tl2].
    + unfold mk_pi; rewrite tconcat_nil, app_nil_r; reflexivity.
    + destruct c; unfold mk_pi; simpl; try reflexivity.
      destruct phi0; simpl; [rewrite <- app_assoc; reflexivity | reflexivity].
Qed.

(** *** 1. General Parallel Index Renaming [ren_idx] *)

Definition up_ren (xi : nat -> nat) (y : nat) : nat :=
  match y with
  | 0 => 0
  | S y' => S (xi y')
  end.

Fixpoint upn_ren (n : nat) (xi : nat -> nat) : nat -> nat :=
  match n with
  | 0 => xi
  | S n' => upn_ren n' (up_ren xi)
  end.

Lemma upn_ren_S : forall n xi,
  upn_ren n (up_ren xi) = up_ren (upn_ren n xi).
Proof.
  induction n as [|n IH]; intros xi; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma upn_ren_add : forall n1 n2 xi,
  upn_ren (n1 + n2) xi = upn_ren n2 (upn_ren n1 xi).
Proof.
  induction n1 as [|n1 IH]; intros n2 xi; simpl; [reflexivity | apply IH].
Qed.

Lemma up_ren_ext : forall xi1 xi2,
  (forall y, xi1 y = xi2 y) -> forall y, up_ren xi1 y = up_ren xi2 y.
Proof.
  intros xi1 xi2 H [|y]; simpl; [reflexivity | f_equal; apply H].
Qed.

Lemma upn_ren_ext : forall n xi1 xi2,
  (forall y, xi1 y = xi2 y) -> forall y, upn_ren n xi1 y = upn_ren n xi2 y.
Proof.
  induction n as [|n IH]; intros xi1 xi2 H y; simpl;
    [apply H | apply IH, up_ren_ext, H].
Qed.

Lemma upn_ren_id : forall n xi,
  (forall y, xi y = y) -> forall y, upn_ren n xi y = y.
Proof.
  induction n as [|n IH]; intros xi H y; simpl; [apply H |].
  apply IH; intros [|z]; simpl; [reflexivity | f_equal; apply H].
Qed.

Lemma upn_ren_comp : forall n xi1 xi2 y,
  upn_ren n xi2 (upn_ren n xi1 y) = upn_ren n (fun z => xi2 (xi1 z)) y.
Proof.
  induction n as [|n IH]; intros xi1 xi2 y; simpl; [reflexivity |].
  rewrite IH; apply upn_ren_ext; intros [|z]; reflexivity.
Qed.

Fixpoint ren_idx (xi : nat -> nat) (t : tm) : tm :=
  let fix go (f : nat -> nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => ren_idx f u :: go (up_ren f) us
    end
  in
  match t with
  | TBVar theta y =>
      TBVar (go xi theta) (upn_ren (length theta) xi y)
  | TFVar theta x =>
      TFVar (go xi theta) x
  | TApp theta m p =>
      let xi1 := upn_ren (length theta) xi in
      TApp (go xi theta) (ren_idx xi1 m) (ren_idx xi1 p)
  | TSort theta l =>
      TSort (go xi theta) l
  | TPi theta a psi b =>
      let xi1 := upn_ren (length theta) xi in
      let xi2 := up_ren xi1 in
      TPi (go xi theta) (ren_idx xi1 a) (go xi2 psi) (ren_idx (upn_ren (length psi) xi2) b)
  | TLc theta l =>
      TLc (go xi theta) l
  | TUnbox theta u =>
      TUnbox (go xi theta) u
  end.

Fixpoint ren_idx_tele (xi : nat -> nat) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => ren_idx xi u :: ren_idx_tele (up_ren xi) us
  end.

Lemma ren_idx_tele_fold : forall ts xi,
  (fix go (f : nat -> nat) (l : list tm) : list tm :=
    match l with [] => [] | u :: us => ren_idx f u :: go (up_ren f) us end) xi ts
  = ren_idx_tele xi ts.
Proof.
  induction ts as [|u us IH]; intros xi; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma ren_idx_tele_length : forall xi ts,
  length (ren_idx_tele xi ts) = length ts.
Proof.
  intros xi ts; revert xi; induction ts as [|u us IH]; intros xi; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma ren_idx_tele_app : forall xi u v,
  ren_idx_tele xi (u ++ v) = ren_idx_tele xi u ++ ren_idx_tele (upn_ren (length u) xi) v.
Proof.
  intros xi u v; revert xi; induction u as [|a u IH]; intros xi; simpl;
    [reflexivity | f_equal; apply IH].
Qed.

Lemma ren_idx_tconcat : forall xi phi b,
  ren_idx xi (tconcat phi b) =
  tconcat (ren_idx_tele xi phi) (ren_idx (upn_ren (length phi) xi) b).
Proof.
  intros xi phi []; simpl; fold_lem ren_idx_tele_fold;
    rewrite ?ren_idx_tele_app, ?length_app, ?upn_ren_add; reflexivity.
Qed.

Lemma ren_idx_mk_pi : forall xi phi psi b,
  ren_idx xi (mk_pi phi psi b) =
  mk_pi (ren_idx_tele xi phi)
        (ren_idx_tele (upn_ren (length phi) xi) psi)
        (ren_idx (upn_ren (length psi) (upn_ren (length phi) xi)) b).
Proof.
  intros xi phi [|a psi'] b.
  - unfold mk_pi; simpl; apply ren_idx_tconcat.
  - unfold mk_pi; destruct b; simpl; fold_lem ren_idx_tele_fold; try reflexivity.
    destruct phi0; simpl; fold_lem ren_idx_tele_fold; [| reflexivity].
    rewrite ren_idx_tele_app, length_app; simpl; rewrite upn_ren_add; reflexivity.
Qed.

Theorem ren_idx_ext : forall t xi1 xi2,
  (forall y, xi1 y = xi2 y) -> ren_idx xi1 t = ren_idx xi2 t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi1 xi2, (forall y, xi1 y = xi2 y) -> ren_idx xi1 t = ren_idx xi2 t)
    (fun ts => forall xi1 xi2, (forall y, xi1 y = xi2 y) -> ren_idx_tele xi1 ts = ren_idx_tele xi2 ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0, up_ren_ext; assumption].
  - f_equal; [apply H; assumption | apply upn_ren_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H; assumption | apply H0, upn_ren_ext; assumption | apply H1, upn_ren_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal;
      [ apply H; assumption
      | apply H0, upn_ren_ext; assumption
      | apply H1, up_ren_ext, upn_ren_ext; assumption
      | apply H2, upn_ren_ext, up_ren_ext, upn_ren_ext; assumption ].
  - f_equal; apply H; assumption.
  - f_equal; apply H; assumption.
Qed.

Lemma ren_idx_tele_ext : forall ts xi1 xi2,
  (forall y, xi1 y = xi2 y) -> ren_idx_tele xi1 ts = ren_idx_tele xi2 ts.
Proof.
  induction ts as [|u us IH]; intros xi1 xi2 H; simpl;
    [reflexivity | f_equal; [apply ren_idx_ext, H | apply IH, up_ren_ext, H]].
Qed.

Theorem ren_idx_id : forall t xi,
  (forall y, xi y = y) -> ren_idx xi t = t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi, (forall y, xi y = y) -> ren_idx xi t = t)
    (fun ts => forall xi, (forall y, xi y = y) -> ren_idx_tele xi ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0; intros [|z]; simpl; auto].
  - f_equal; [apply H; assumption | apply upn_ren_id; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0; apply upn_ren_id | apply H1; apply upn_ren_id]; assumption.
  - f_equal; apply H; assumption.
  - assert (Hxi2 : forall y, up_ren (upn_ren (length phi) xi) y = y)
      by (intros [|z]; simpl; [reflexivity | f_equal; apply upn_ren_id; assumption]).
    f_equal; [apply H | apply H0; apply upn_ren_id | apply H1 | apply H2; apply upn_ren_id]; assumption.
  - f_equal; apply H; assumption.
  - f_equal; apply H; assumption.
Qed.

Theorem ren_idx_comp : forall t xi1 xi2,
  ren_idx xi2 (ren_idx xi1 t) = ren_idx (fun y => xi2 (xi1 y)) t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi1 xi2, ren_idx xi2 (ren_idx xi1 t) = ren_idx (fun y => xi2 (xi1 y)) t)
    (fun ts => forall xi1 xi2, ren_idx_tele xi2 (ren_idx_tele xi1 ts) = ren_idx_tele (fun y => xi2 (xi1 y)) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; rewrite ?ren_idx_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply ren_idx_tele_ext; intros [|y]; reflexivity.
  - f_equal; [apply H | apply upn_ren_comp].
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply ren_idx_ext; intros y; apply upn_ren_comp.
  - f_equal; apply H.
  - rewrite H, H0, H1, H2; f_equal.
    + apply ren_idx_ext; intros y; apply upn_ren_comp.
    + apply ren_idx_tele_ext; intros [|y]; simpl; [reflexivity | f_equal; apply upn_ren_comp].
    + apply ren_idx_ext; intros y; rewrite upn_ren_comp.
      apply upn_ren_ext; intros [|z]; simpl; [reflexivity | f_equal; apply upn_ren_comp].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Lemma norm_pi_ren_idx : forall t xi,
  norm_pi t -> norm_pi (ren_idx xi t).
Proof.
  refine (tm_ind_mut
    (fun t => forall xi, norm_pi t -> norm_pi (ren_idx xi t))
    (fun ts => forall xi, norm_pi_tele ts -> norm_pi_tele (ren_idx_tele xi ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]]; repeat split; auto.
    destruct b; simpl in *; fold_lem ren_idx_tele_fold; try exact I.
    destruct phi0; [contradiction | exact I].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Lemma pfree_ren_idx : forall t xi,
  pfree t <-> pfree (ren_idx xi t).
Proof.
  refine (tm_ind_mut
    (fun t => forall xi, pfree t <-> pfree (ren_idx xi t))
    (fun ts => forall xi, pfree_tele ts <-> pfree_tele (ren_idx_tele xi ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - tauto.
  - rewrite <- H, <- H0; tauto.
  - apply H.
  - tauto.
  - rewrite <- H, <- H0, <- H1; tauto.
  - apply H.
  - rewrite <- H, <- H0, <- H1, <- H2; tauto.
  - rewrite <- H; tauto.
  - rewrite <- H; tauto.
Qed.

Lemma upn_ren_bound : forall k n m xi,
  (forall y, y < n -> xi y < m) ->
  forall y, y < k + n -> upn_ren k xi y < k + m.
Proof.
  induction k as [|k IH]; intros n m xi H y Hy; simpl; [apply H; exact Hy |].
  replace (S (k + m)) with (k + S m) by lia.
  apply (IH (S n) (S m)); [| lia].
  intros [|z] Hz; simpl; [lia | apply -> Nat.succ_lt_mono; apply H; lia].
Qed.

Lemma lc_at_ren_idx : forall t n m xi,
  lc_at n t ->
  (forall y, y < n -> xi y < m) ->
  lc_at m (ren_idx xi t).
Proof.
  refine (tm_ind_mut
    (fun t => forall n m xi, lc_at n t -> (forall y, y < n -> xi y < m) -> lc_at m (ren_idx xi t))
    (fun ts => forall n m xi, lc_at_tele n ts -> (forall y, y < n -> xi y < m) -> lc_at_tele m (ren_idx_tele xi ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold; rewrite ?ren_idx_tele_length.
  - exact I.
  - destruct H1 as [Hu Hus]; split; [eapply H; eauto |].
    eapply H0; [exact Hus | intros [|z] Hz; simpl; [lia | apply -> Nat.succ_lt_mono; apply H2; lia]].
  - destruct H0 as [Hphi Hy]; split; [eapply H; eauto | eapply upn_ren_bound; eauto].
  - eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_ren_bound; auto]
                       | eapply H1; [exact Hp | apply upn_ren_bound; auto]].
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    assert (Hb1 : forall y, y < length phi + n -> upn_ren (length phi) xi y < length phi + m)
      by (apply upn_ren_bound; exact H4).
    assert (Hb2 : forall y, y < S (length phi + n) -> up_ren (upn_ren (length phi) xi) y < S (length phi + m))
      by (intros [|z] Hz; simpl; [lia | apply -> Nat.succ_lt_mono; apply Hb1; lia]).
    repeat split; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto |].
    replace (S (length psi + (length phi + m))) with (length psi + S (length phi + m)) by lia.
    replace (S (length psi + (length phi + n))) with (length psi + S (length phi + n)) in Hb by lia.
    eapply H2; [exact Hb | apply upn_ren_bound; exact Hb2].
  - destruct H1; split; [eapply H; eauto | assumption].
  - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; [eapply H; eauto | exact Hlc | exact Hpf].
Qed.

Lemma lvl_below_ren_idx : forall t i xi,
  lvl_below i t -> lvl_below i (ren_idx xi t).
Proof.
  refine (tm_ind_mut
    (fun t => forall i xi, lvl_below i t -> lvl_below i (ren_idx xi t))
    (fun ts => forall i xi, lvl_below_tele i ts -> lvl_below_tele i (ren_idx_tele xi ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - exact I.
  - destruct H1; split; eauto.
  - eapply H; eauto.
  - destruct H0; split; [eapply H; eauto | assumption].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; repeat split; eauto.
  - destruct H1; split; [eapply H; eauto | assumption].
  - destruct H1; split; [eapply H; eauto | assumption].
Qed.

(** Bridge between [lift_idx m c] and [ren_idx (lift_ren m c)]. *)
Definition lift_ren (m c : nat) (y : nat) : nat :=
  if Nat.ltb y c then y else y + m.

Lemma up_ren_lift_ren : forall m c y,
  up_ren (lift_ren m c) y = lift_ren m (S c) y.
Proof.
  intros m c [|y]; unfold lift_ren; [reflexivity |].
  change (up_ren _ (S y)) with (S (if Nat.ltb y c then y else y + m)).
  change (Nat.ltb (S y) (S c)) with (Nat.ltb y c).
  destruct (Nat.ltb y c); lia.
Qed.

Lemma upn_ren_lift_ren : forall n m c y,
  upn_ren n (lift_ren m c) y = lift_ren m (n + c) y.
Proof.
  induction n as [|n IH]; intros m c y; simpl; [reflexivity |].
  rewrite <- IH.
  replace (n + S c) with (S (n + c)) by lia.
  rewrite <- (up_ren_lift_ren m (n + c)), <- IH.
  apply upn_ren_ext, up_ren_lift_ren.
Qed.

Lemma lift_idx_eq_ren_idx : forall m t c,
  lift_idx m c t = ren_idx (lift_ren m c) t.
Proof.
  intros m.
  refine (tm_ind_mut
    (fun t => forall c, lift_idx m c t = ren_idx (lift_ren m c) t)
    (fun ts => forall c, lift_idx_tele m c ts = ren_idx_tele (lift_ren m c) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - rewrite H, H0; f_equal; symmetry; apply ren_idx_tele_ext, up_ren_lift_ren.
  - rewrite H, upn_ren_lift_ren; unfold lift_ren.
    destruct (Nat.ltb y (length phi + c)); reflexivity.
  - f_equal; apply H.
  - rewrite H, !H0, !H1; f_equal; symmetry; apply ren_idx_ext, upn_ren_lift_ren.
  - f_equal; apply H.
  - rewrite H, H0, H1, H2; f_equal.
    + symmetry; apply ren_idx_ext, upn_ren_lift_ren.
    + symmetry; apply ren_idx_tele_ext; intros y.
      rewrite <- up_ren_lift_ren; apply up_ren_ext, upn_ren_lift_ren.
    + symmetry; apply ren_idx_ext; intros y.
      replace (S (length psi + (length phi + c))) with (length psi + S (length phi + c)) by lia.
      rewrite <- upn_ren_lift_ren; apply upn_ren_ext; intros z.
      rewrite <- up_ren_lift_ren; apply up_ren_ext, upn_ren_lift_ren.
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Lemma lift_idx_comp : forall t m n c1 c2,
  c1 <= c2 -> c2 <= m + c1 ->
  lift_idx n c2 (lift_idx m c1 t) = lift_idx (m + n) c1 t.
Proof.
  intros t m n c1 c2 H1 H2; rewrite !lift_idx_eq_ren_idx, ren_idx_comp.
  apply ren_idx_ext; intros y; unfold lift_ren.
  destruct (Nat.ltb y c1) eqn:E1.
  - apply Nat.ltb_lt in E1; assert (Nat.ltb y c2 = true) as E2 by (apply Nat.ltb_lt; lia); rewrite E2; reflexivity.
  - apply Nat.ltb_ge in E1; assert (Nat.ltb (y + m) c2 = false) as E2 by (apply Nat.ltb_ge; lia); rewrite E2; lia.
Qed.

Lemma lift_idx_comm : forall t m n c1 c2,
  c1 <= c2 ->
  lift_idx n (m + c2) (lift_idx m c1 t) = lift_idx m c1 (lift_idx n c2 t).
Proof.
  intros t m n c1 c2 Hle; rewrite !lift_idx_eq_ren_idx, !ren_idx_comp.
  apply ren_idx_ext; intros y; unfold lift_ren.
  destruct (Nat.ltb y c1) eqn:E1; destruct (Nat.ltb y c2) eqn:E2.
  - apply Nat.ltb_lt in E1; assert (Nat.ltb y (m + c2) = true) as E3 by (apply Nat.ltb_lt; lia); rewrite E3, E1; reflexivity.
  - apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2; lia.
  - apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2.
    assert (Nat.ltb (y + m) (m + c2) = true) as E3 by (apply Nat.ltb_lt; lia); rewrite E3, E1; reflexivity.
  - apply Nat.ltb_ge in E1; apply Nat.ltb_ge in E2.
    assert (Nat.ltb (y + m) (m + c2) = false) as E3 by (apply Nat.ltb_ge; lia).
    assert (Nat.ltb (y + n) c1 = false) as E4 by (apply Nat.ltb_ge; lia).
    rewrite E3, E4; lia.
Qed.

Lemma lc_at_lift_idx : forall m c n t,
  lc_at n t -> lc_at (n + m) (lift_idx m c t).
Proof.
  intros m c n t Hlc; rewrite lift_idx_eq_ren_idx.
  eapply lc_at_ren_idx; [exact Hlc |].
  intros y Hy; unfold lift_ren; destruct (Nat.ltb y c); lia.
Qed.

Lemma lvl_below_lift_idx : forall m c i t,
  lvl_below i t -> lvl_below i (lift_idx m c t).
Proof.
  intros m c i t H; rewrite lift_idx_eq_ren_idx; apply lvl_below_ren_idx; exact H.
Qed.

Lemma pfree_lift_idx : forall m c t,
  pfree t <-> pfree (lift_idx m c t).
Proof.
  intros m c t; rewrite lift_idx_eq_ren_idx; apply pfree_ren_idx.
Qed.

(** *** 2. General Parallel Index Substitution [subst_idx] *)

Definition up_sub (sigma : nat -> tm) (y : nat) : tm :=
  match y with
  | 0 => TBVar [] 0
  | S y' => ren_idx S (sigma y')
  end.

Fixpoint upn_sub (n : nat) (sigma : nat -> tm) : nat -> tm :=
  match n with
  | 0 => sigma
  | S n' => upn_sub n' (up_sub sigma)
  end.

Lemma upn_sub_S : forall n sigma,
  upn_sub n (up_sub sigma) = up_sub (upn_sub n sigma).
Proof.
  induction n as [|n IH]; intros sigma; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma upn_sub_add : forall n1 n2 sigma,
  upn_sub (n1 + n2) sigma = upn_sub n2 (upn_sub n1 sigma).
Proof.
  induction n1 as [|n1 IH]; intros n2 sigma; simpl; [reflexivity | apply IH].
Qed.

Lemma up_sub_ext : forall s1 s2,
  (forall y, s1 y = s2 y) -> forall y, up_sub s1 y = up_sub s2 y.
Proof.
  intros s1 s2 H [|y]; simpl; [reflexivity | f_equal; apply H].
Qed.

Lemma upn_sub_ext : forall n s1 s2,
  (forall y, s1 y = s2 y) -> forall y, upn_sub n s1 y = upn_sub n s2 y.
Proof.
  induction n as [|n IH]; intros s1 s2 H y; simpl;
    [apply H | apply IH, up_sub_ext, H].
Qed.

Lemma upn_sub_id : forall n s,
  (forall y, s y = TBVar [] y) -> forall y, upn_sub n s y = TBVar [] y.
Proof.
  induction n as [|n IH]; intros s H y; simpl; [apply H |].
  apply IH; intros [|z]; simpl; [reflexivity | rewrite H; reflexivity].
Qed.

Lemma upn_ren_sub_comp : forall n xi sigma y,
  ren_idx (upn_ren n xi) (upn_sub n sigma y) =
  upn_sub n (fun z => ren_idx xi (sigma z)) y.
Proof.
  induction n as [|n IH]; intros xi sigma y; simpl; [reflexivity |].
  rewrite IH; apply upn_sub_ext; intros [|z]; simpl; [reflexivity |].
  rewrite !ren_idx_comp; reflexivity.
Qed.

Lemma upn_sub_ren_comp : forall n sigma xi y,
  upn_sub n sigma (upn_ren n xi y) = upn_sub n (fun z => sigma (xi z)) y.
Proof.
  induction n as [|n IH]; intros sigma xi y; simpl; [reflexivity |].
  rewrite IH; apply upn_sub_ext; intros [|z]; reflexivity.
Qed.

Fixpoint subst_idx (sigma : nat -> tm) (t : tm) : tm :=
  let fix go (s : nat -> tm) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => subst_idx s u :: go (up_sub s) us
    end
  in
  match t with
  | TBVar theta y =>
      tconcat (go sigma theta) (upn_sub (length theta) sigma y)
  | TFVar theta x =>
      TFVar (go sigma theta) x
  | TApp theta m p =>
      let s1 := upn_sub (length theta) sigma in
      TApp (go sigma theta) (subst_idx s1 m) (subst_idx s1 p)
  | TSort theta l =>
      TSort (go sigma theta) l
  | TPi theta a psi b =>
      let s1 := upn_sub (length theta) sigma in
      let s2 := up_sub s1 in
      mk_pi (go sigma theta)
            (subst_idx s1 a :: go s2 psi)
            (subst_idx (upn_sub (length psi) s2) b)
  | TLc theta l =>
      TLc (go sigma theta) l
  | TUnbox theta u =>
      TUnbox (go sigma theta) u
  end.

Fixpoint subst_idx_tele (sigma : nat -> tm) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => subst_idx sigma u :: subst_idx_tele (up_sub sigma) us
  end.

Lemma subst_idx_tele_fold : forall ts sigma,
  (fix go (s : nat -> tm) (l : list tm) : list tm :=
    match l with [] => [] | u :: us => subst_idx s u :: go (up_sub s) us end) sigma ts
  = subst_idx_tele sigma ts.
Proof.
  induction ts as [|u us IH]; intros sigma; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma subst_idx_tele_length : forall sigma ts,
  length (subst_idx_tele sigma ts) = length ts.
Proof.
  intros sigma ts; revert sigma; induction ts as [|u us IH]; intros sigma; simpl;
    [reflexivity | f_equal; apply IH].
Qed.

Lemma subst_idx_tele_app : forall sigma u v,
  subst_idx_tele sigma (u ++ v) =
  subst_idx_tele sigma u ++ subst_idx_tele (upn_sub (length u) sigma) v.
Proof.
  intros sigma u v; revert sigma; induction u as [|a u IH]; intros sigma; simpl;
    [reflexivity | f_equal; apply IH].
Qed.

Lemma subst_idx_tconcat : forall sigma phi b,
  subst_idx sigma (tconcat phi b) =
  tconcat (subst_idx_tele sigma phi) (subst_idx (upn_sub (length phi) sigma) b).
Proof.
  intros sigma phi []; simpl; fold_lem subst_idx_tele_fold;
    rewrite ?subst_idx_tele_app, ?length_app, ?upn_sub_add.
  - rewrite tconcat_assoc; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite tconcat_mk_pi; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma subst_idx_mk_pi : forall sigma phi psi b,
  subst_idx sigma (mk_pi phi psi b) =
  mk_pi (subst_idx_tele sigma phi)
        (subst_idx_tele (upn_sub (length phi) sigma) psi)
        (subst_idx (upn_sub (length psi) (upn_sub (length phi) sigma)) b).
Proof.
  intros sigma phi [|a psi'] b.
  - unfold mk_pi; simpl; apply subst_idx_tconcat.
  - unfold mk_pi at 1; destruct b; try (simpl; fold_lem subst_idx_tele_fold; reflexivity).
    destruct phi0; [| simpl; fold_lem subst_idx_tele_fold; reflexivity].
    simpl; fold_lem subst_idx_tele_fold.
    rewrite mk_pi_assoc; simpl; rewrite subst_idx_tele_app, length_app; simpl.
    rewrite upn_sub_add; reflexivity.
Qed.

Theorem subst_idx_ext : forall t s1 s2,
  (forall y, s1 y = s2 y) -> subst_idx s1 t = subst_idx s2 t.
Proof.
  refine (tm_ind_mut
    (fun t => forall s1 s2, (forall y, s1 y = s2 y) -> subst_idx s1 t = subst_idx s2 t)
    (fun ts => forall s1 s2, (forall y, s1 y = s2 y) -> subst_idx_tele s1 ts = subst_idx_tele s2 ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem subst_idx_tele_fold.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0, up_sub_ext; assumption].
  - f_equal; [apply H; assumption | apply upn_sub_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0, upn_sub_ext | apply H1, upn_sub_ext]; assumption.
  - f_equal; apply H; assumption.
  - f_equal;
      [ apply H; assumption
      | f_equal; [apply H0, upn_sub_ext; assumption | apply H1, up_sub_ext, upn_sub_ext; assumption]
      | apply H2, upn_sub_ext, up_sub_ext, upn_sub_ext; assumption ].
  - f_equal; apply H; assumption.
  - f_equal; apply H; assumption.
Qed.

Lemma subst_idx_tele_ext : forall ts s1 s2,
  (forall y, s1 y = s2 y) -> subst_idx_tele s1 ts = subst_idx_tele s2 ts.
Proof.
  induction ts as [|u us IH]; intros s1 s2 H; simpl;
    [reflexivity | f_equal; [apply subst_idx_ext, H | apply IH, up_sub_ext, H]].
Qed.

Theorem subst_idx_id : forall t sigma,
  norm_pi t -> (forall y, sigma y = TBVar [] y) -> subst_idx sigma t = t.
Proof.
  refine (tm_ind_mut
    (fun t => forall sigma, norm_pi t -> (forall y, sigma y = TBVar [] y) -> subst_idx sigma t = t)
    (fun ts => forall sigma, norm_pi_tele ts -> (forall y, sigma y = TBVar [] y) -> subst_idx_tele sigma ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_idx_tele_fold.
  - reflexivity.
  - destruct H1; f_equal; [apply H; assumption | apply H0; [assumption | intros [|z]; simpl; [reflexivity | rewrite H2; reflexivity]]].
  - rewrite (upn_sub_id (length phi) sigma H1), H by assumption; simpl; rewrite app_nil_r; reflexivity.
  - f_equal; apply H; assumption.
  - destruct H2 as [Hphi [Hm Hp]]; f_equal;
      [apply H | apply H0; [| apply upn_sub_id] | apply H1; [| apply upn_sub_id]]; assumption.
  - f_equal; apply H; assumption.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]].
    assert (Hs2 : forall y, up_sub (upn_sub (length phi) sigma) y = TBVar [] y)
      by (intros [|z]; simpl; [reflexivity | rewrite (upn_sub_id _ _ H4); reflexivity]).
    rewrite (H _ Hphi H4), (H0 _ Ha (upn_sub_id _ _ H4)), (H1 _ Hpsi Hs2), (H2 _ Hb (upn_sub_id _ _ Hs2)).
    apply mk_pi_eq_TPi; exact Hnp.
  - destruct H1; f_equal; apply H; assumption.
  - destruct H1; f_equal; apply H; assumption.
Qed.

Theorem ren_subst_idx : forall t xi sigma,
  ren_idx xi (subst_idx sigma t) = subst_idx (fun y => ren_idx xi (sigma y)) t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi sigma, ren_idx xi (subst_idx sigma t) = subst_idx (fun y => ren_idx xi (sigma y)) t)
    (fun ts => forall xi sigma, ren_idx_tele xi (subst_idx_tele sigma ts) = subst_idx_tele (fun y => ren_idx xi (sigma y)) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold_lem subst_idx_tele_fold.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; simpl; [reflexivity | rewrite !ren_idx_comp; reflexivity].
  - rewrite ren_idx_tconcat, subst_idx_tele_length, H, upn_ren_sub_comp; reflexivity.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0, H1; f_equal;
      apply subst_idx_ext; intros y; apply upn_ren_sub_comp.
  - f_equal; apply H.
  - rewrite ren_idx_mk_pi; simpl; rewrite !subst_idx_tele_length, H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_ren_sub_comp.
      * apply subst_idx_tele_ext; intros [|y]; simpl; [reflexivity | rewrite !ren_idx_comp; f_equal; apply upn_ren_sub_comp].
    + apply subst_idx_ext; intros y; rewrite upn_ren_sub_comp.
      apply upn_sub_ext; intros [|z]; simpl; [reflexivity | rewrite !ren_idx_comp; f_equal; apply upn_ren_sub_comp].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Theorem subst_ren_idx : forall t xi sigma,
  subst_idx sigma (ren_idx xi t) = subst_idx (fun y => sigma (xi y)) t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi sigma, subst_idx sigma (ren_idx xi t) = subst_idx (fun y => sigma (xi y)) t)
    (fun ts => forall xi sigma, subst_idx_tele sigma (ren_idx_tele xi ts) = subst_idx_tele (fun y => sigma (xi y)) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold_lem subst_idx_tele_fold;
    rewrite ?ren_idx_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; reflexivity.
  - rewrite H, upn_sub_ren_comp; reflexivity.
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply upn_sub_ren_comp.
  - f_equal; apply H.
  - rewrite H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_sub_ren_comp.
      * apply subst_idx_tele_ext; intros [|y]; simpl; [reflexivity | rewrite upn_sub_ren_comp; reflexivity].
    + apply subst_idx_ext; intros y; rewrite upn_sub_ren_comp.
      apply upn_sub_ext; intros [|z]; simpl; [reflexivity | rewrite upn_sub_ren_comp; reflexivity].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Lemma upn_sub_sub_comp : forall n tau sigma y,
  subst_idx (upn_sub n tau) (upn_sub n sigma y) =
  upn_sub n (fun z => subst_idx tau (sigma z)) y.
Proof.
  induction n as [|n IH]; intros tau sigma y; simpl; [reflexivity |].
  rewrite IH; apply upn_sub_ext; intros [|z]; simpl; [reflexivity |].
  rewrite subst_ren_idx, ren_subst_idx; reflexivity.
Qed.

Theorem subst_subst_idx : forall t sigma tau,
  subst_idx tau (subst_idx sigma t) = subst_idx (fun y => subst_idx tau (sigma y)) t.
Proof.
  refine (tm_ind_mut
    (fun t => forall sigma tau, subst_idx tau (subst_idx sigma t) = subst_idx (fun y => subst_idx tau (sigma y)) t)
    (fun ts => forall sigma tau, subst_idx_tele tau (subst_idx_tele sigma ts) = subst_idx_tele (fun y => subst_idx tau (sigma y)) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem subst_idx_tele_fold.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; simpl;
      [reflexivity | rewrite subst_ren_idx, ren_subst_idx; reflexivity].
  - rewrite subst_idx_tconcat, subst_idx_tele_length, H, upn_sub_sub_comp; reflexivity.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0, H1; f_equal;
      apply subst_idx_ext; intros y; apply upn_sub_sub_comp.
  - f_equal; apply H.
  - rewrite subst_idx_mk_pi; simpl; rewrite !subst_idx_tele_length, H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_sub_sub_comp.
      * apply subst_idx_tele_ext; intros [|y]; simpl;
          [reflexivity | rewrite subst_ren_idx, ren_subst_idx; f_equal; apply upn_sub_sub_comp].
    + apply subst_idx_ext; intros y; rewrite upn_sub_sub_comp.
      apply upn_sub_ext; intros [|z]; simpl;
        [reflexivity | rewrite subst_ren_idx, ren_subst_idx; f_equal; apply upn_sub_sub_comp].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Lemma upn_sub_norm_pi : forall n sigma,
  (forall y, norm_pi (sigma y)) -> forall y, norm_pi (upn_sub n sigma y).
Proof.
  induction n as [|n IH]; intros sigma H y; simpl; [apply H |].
  apply IH; intros [|z]; simpl; [exact I | apply norm_pi_ren_idx, H].
Qed.

Lemma norm_pi_subst_idx : forall t sigma,
  norm_pi t -> (forall y, norm_pi (sigma y)) -> norm_pi (subst_idx sigma t).
Proof.
  refine (tm_ind_mut
    (fun t => forall sigma, norm_pi t -> (forall y, norm_pi (sigma y)) -> norm_pi (subst_idx sigma t))
    (fun ts => forall sigma, norm_pi_tele ts -> (forall y, norm_pi (sigma y)) -> norm_pi_tele (subst_idx_tele sigma ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_idx_tele_fold.
  - exact I.
  - destruct H1; split; [apply H; assumption | apply H0; [assumption | apply (upn_sub_norm_pi 1); assumption]].
  - apply norm_pi_tconcat; [apply H; assumption | apply upn_sub_norm_pi; assumption].
  - apply H; assumption.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [apply H | apply H0; [| apply upn_sub_norm_pi] | apply H1; [| apply upn_sub_norm_pi]]; assumption.
  - apply H; assumption.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb _]]]].
    apply norm_pi_mk_pi.
    + apply H; assumption.
    + simpl; split; [apply H0; [| apply upn_sub_norm_pi] | apply H1; [| apply (upn_sub_norm_pi (S (length phi)))]]; assumption.
    + apply H2; [exact Hb | apply (upn_sub_norm_pi (length psi)), (upn_sub_norm_pi (S (length phi))); exact H4].
  - destruct H1; split; [apply H; assumption | assumption].
  - destruct H1; split; [apply H; assumption | assumption].
Qed.

Lemma lc_at_tconcat : forall n phi b,
  lc_at_tele n phi -> lc_at (length phi + n) b -> lc_at n (tconcat phi b).
Proof.
  intros n phi; revert n.
  assert (Htele : forall u v k, lc_at_tele k (u ++ v) <-> lc_at_tele k u /\ lc_at_tele (length u + k) v).
  { induction u as [|a u IH]; intros v k; simpl; [tauto |].
    rewrite IH; replace (S (length u + k)) with (length u + S k) by lia; tauto. }
  intros n phi [] Hphi Hb; simpl in *; fold_all; rewrite Htele, ?length_app.
  - split; [tauto | lia].
  - tauto.
  - replace (length phi + length phi0 + n) with (length phi0 + (length phi + n)) by lia; tauto.
  - tauto.
  - replace (length phi + length phi0 + n) with (length phi0 + (length phi + n)) by lia; tauto.
  - tauto.
  - tauto.
Qed.

Lemma lc_at_mk_pi : forall n phi psi b,
  lc_at_tele n phi ->
  lc_at_tele (length phi + n) psi ->
  lc_at (length psi + (length phi + n)) b ->
  lc_at n (mk_pi phi psi b).
Proof.
  assert (Htele : forall u v k, lc_at_tele k (u ++ v) <-> lc_at_tele k u /\ lc_at_tele (length u + k) v).
  { induction u as [|a u IH]; intros v k; simpl; [tauto |].
    rewrite IH; replace (S (length u + k)) with (length u + S k) by lia; tauto. }
  intros n phi [|a psi'] b Hphi Hpsi Hb; unfold mk_pi.
  - apply lc_at_tconcat; assumption.
  - destruct Hpsi as [Ha Hpsi'].
    replace (length (a :: psi') + (length phi + n)) with (S (length psi' + (length phi + n))) in Hb by reflexivity.
    destruct b; unfold mk_pi; simpl in *; fold_all; try tauto.
    destruct phi0; unfold mk_pi; simpl in *; fold_all; [| tauto].
    rewrite Htele, length_app; simpl.
    replace (length psi' + S (length phi + n)) with (S (length psi' + (length phi + n))) by lia.
    replace (S (length psi' + S (length psi0) + (length phi + n)))
       with (S (length psi0 + S (length psi' + (length phi + n)))) by lia.
    tauto.
Qed.

Lemma upn_sub_lc_at : forall k n m sigma,
  (forall y, y < n -> lc_at m (sigma y)) ->
  forall y, y < k + n -> lc_at (k + m) (upn_sub k sigma y).
Proof.
  induction k as [|k IH]; intros n m sigma H y Hy; simpl; [apply H; exact Hy |].
  replace (S (k + m)) with (k + S m) by lia.
  apply (IH (S n) (S m)); [| lia].
  intros [|z] Hz; simpl; [split; [exact I | lia] |].
  eapply lc_at_ren_idx; [apply H; lia | intros w Hw; lia].
Qed.

Lemma lc_at_subst_idx : forall t n m sigma,
  lc_at n t ->
  (forall y, y < n -> lc_at m (sigma y)) ->
  lc_at m (subst_idx sigma t).
Proof.
  refine (tm_ind_mut
    (fun t => forall n m sigma, lc_at n t -> (forall y, y < n -> lc_at m (sigma y)) -> lc_at m (subst_idx sigma t))
    (fun ts => forall n m sigma, lc_at_tele n ts -> (forall y, y < n -> lc_at m (sigma y)) -> lc_at_tele m (subst_idx_tele sigma ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_idx_tele_fold.
  - exact I.
  - destruct H1 as [Hu Hus]; split; [eapply H; eauto |].
    eapply H0; [exact Hus | apply (upn_sub_lc_at 1 n m); exact H2].
  - destruct H0 as [Hphi Hy].
    apply lc_at_tconcat; [eapply H; eauto | rewrite subst_idx_tele_length; eapply upn_sub_lc_at; eauto].
  - eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; rewrite !subst_idx_tele_length; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_sub_lc_at; auto]
                       | eapply H1; [exact Hp | apply upn_sub_lc_at; auto]].
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    apply lc_at_mk_pi; rewrite !subst_idx_tele_length.
    + eapply H; eauto.
    + simpl; split; [eapply H0; [exact Ha | apply upn_sub_lc_at; auto] |].
      eapply H1; [exact Hpsi | apply (upn_sub_lc_at (S (length phi)) n m); exact H4].
    + simpl.
      replace (S (length psi + (length phi + m))) with (length psi + S (length phi + m)) by lia.
      replace (S (length psi + (length phi + n))) with (length psi + S (length phi + n)) in Hb by lia.
      eapply H2; [exact Hb | apply upn_sub_lc_at, (upn_sub_lc_at (S (length phi)) n m); exact H4].
  - destruct H1; split; [eapply H; eauto | assumption].
  - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; [eapply H; eauto | exact Hlc | exact Hpf].
Qed.

Lemma lvl_below_tconcat : forall i phi b,
  lvl_below_tele i phi -> lvl_below i b -> lvl_below i (tconcat phi b).
Proof.
  assert (Htele : forall i u v, lvl_below_tele i (u ++ v) <-> lvl_below_tele i u /\ lvl_below_tele i v)
    by (intros i u; induction u as [|a u IH]; intros v; simpl; [tauto | rewrite IH; tauto]).
  intros i phi [] Hphi Hb; simpl in *; fold_all; rewrite Htele; tauto.
Qed.

Lemma lvl_below_mk_pi : forall i phi psi b,
  lvl_below_tele i phi -> lvl_below_tele i psi -> lvl_below i b ->
  lvl_below i (mk_pi phi psi b).
Proof.
  assert (Htele : forall i u v, lvl_below_tele i (u ++ v) <-> lvl_below_tele i u /\ lvl_below_tele i v)
    by (intros i u; induction u as [|a u IH]; intros v; simpl; [tauto | rewrite IH; tauto]).
  intros i phi [|a psi'] b Hphi Hpsi Hb; unfold mk_pi.
  - apply lvl_below_tconcat; assumption.
  - destruct Hpsi as [Ha Hpsi'].
    destruct b; unfold mk_pi; simpl in *; fold_all; try tauto.
    destruct phi0; unfold mk_pi; simpl in *; fold_all; [rewrite Htele; simpl; tauto | tauto].
Qed.

Lemma upn_sub_lvl_below : forall n i sigma,
  (forall y, lvl_below i (sigma y)) -> forall y, lvl_below i (upn_sub n sigma y).
Proof.
  induction n as [|n IH]; intros i sigma H y; simpl; [apply H |].
  apply IH; intros [|z]; simpl; [exact I | apply lvl_below_ren_idx, H].
Qed.

Lemma lvl_below_subst_idx : forall t i sigma,
  lvl_below i t ->
  (forall y, lvl_below i (sigma y)) ->
  lvl_below i (subst_idx sigma t).
Proof.
  refine (tm_ind_mut
    (fun t => forall i sigma, lvl_below i t -> (forall y, lvl_below i (sigma y)) -> lvl_below i (subst_idx sigma t))
    (fun ts => forall i sigma, lvl_below_tele i ts -> (forall y, lvl_below i (sigma y)) -> lvl_below_tele i (subst_idx_tele sigma ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_idx_tele_fold.
  - exact I.
  - destruct H1; split; [eapply H; eauto | eapply H0; [eassumption | apply (upn_sub_lvl_below 1); assumption]].
  - apply lvl_below_tconcat; [eapply H; eauto | apply upn_sub_lvl_below; assumption].
  - destruct H0; split; [eapply H; eauto | assumption].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_sub_lvl_below; auto]
                       | eapply H1; [exact Hp | apply upn_sub_lvl_below; auto]].
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    apply lvl_below_mk_pi.
    + eapply H; eauto.
    + simpl; split; [eapply H0; [exact Ha | apply upn_sub_lvl_below; auto] |].
      eapply H1; [exact Hpsi | apply (upn_sub_lvl_below (S (length phi))); auto].
    + eapply H2; [exact Hb | apply upn_sub_lvl_below, (upn_sub_lvl_below (S (length phi))); auto].
  - destruct H1; split; [eapply H; eauto | assumption].
  - destruct H1; split; [eapply H; eauto | assumption].
Qed.

(** Bridge between [sub_idx p k] and [subst_idx (single_sub p k)]. *)
Definition single_sub (p : tm) (k : nat) (y : nat) : tm :=
  if Nat.ltb y k then TBVar [] y
  else if Nat.eqb y k then lift_idx k 0 p
  else TBVar [] (y - 1).

Lemma up_sub_single_sub : forall p k y,
  up_sub (single_sub p k) y = single_sub p (S k) y.
Proof.
  intros p k [|y]; unfold single_sub; [reflexivity |].
  change (up_sub _ (S y)) with
    (ren_idx S (if Nat.ltb y k then TBVar [] y
                else if Nat.eqb y k then lift_idx k 0 p
                else TBVar [] (y - 1))).
  change (Nat.ltb (S y) (S k)) with (Nat.ltb y k).
  change (Nat.eqb (S y) (S k)) with (Nat.eqb y k).
  destruct (Nat.ltb y k) eqn:E1; [reflexivity |].
  destruct (Nat.eqb y k) eqn:Eq.
  - rewrite !lift_idx_eq_ren_idx, ren_idx_comp.
    apply ren_idx_ext; intros z; unfold lift_ren; simpl; lia.
  - apply Nat.ltb_ge in E1; apply Nat.eqb_neq in Eq.
    simpl; f_equal; lia.
Qed.

Lemma upn_sub_single_sub : forall n p k y,
  upn_sub n (single_sub p k) y = single_sub p (n + k) y.
Proof.
  induction n as [|n IH]; intros p k y; simpl; [reflexivity |].
  replace (n + S k) with (S (n + k)) by lia.
  rewrite <- up_sub_single_sub, <- IH, <- upn_sub_S.
  apply upn_sub_ext, up_sub_single_sub.
Qed.

Lemma sub_idx_eq_subst_idx : forall p t k,
  sub_idx p k t = subst_idx (single_sub p k) t.
Proof.
  intros p.
  refine (tm_ind_mut
    (fun t => forall k, sub_idx p k t = subst_idx (single_sub p k) t)
    (fun ts => forall k, sub_idx_tele p k ts = subst_idx_tele (single_sub p k) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem subst_idx_tele_fold.
  - reflexivity.
  - rewrite H, H0; f_equal; symmetry; apply subst_idx_tele_ext, up_sub_single_sub.
  - rewrite H, upn_sub_single_sub; unfold single_sub.
    destruct (Nat.ltb y (length phi + k)); [simpl; rewrite app_nil_r; reflexivity |].
    destruct (Nat.eqb y (length phi + k)); [reflexivity | simpl; rewrite app_nil_r; reflexivity].
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; symmetry; apply subst_idx_ext, upn_sub_single_sub.
  - f_equal; apply H.
  - rewrite H, H0, H1, H2; f_equal.
    + f_equal.
      * symmetry; apply subst_idx_ext, upn_sub_single_sub.
      * symmetry; apply subst_idx_tele_ext; intros y.
        rewrite <- up_sub_single_sub; apply up_sub_ext, upn_sub_single_sub.
    + symmetry; apply subst_idx_ext; intros y.
      replace (S (length psi + (length phi + k))) with (length psi + S (length phi + k)) by lia.
      rewrite <- upn_sub_single_sub; apply upn_sub_ext; intros z.
      rewrite <- up_sub_single_sub; apply up_sub_ext, upn_sub_single_sub.
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

(** *** Short Pointwise Corollaries of the Master [ren_idx]/[subst_idx] Engine *)

Theorem sub_idx_lift_cancel : forall e p k,
  norm_pi e -> sub_idx p k (lift_idx 1 k e) = e.
Proof.
  intros e p k Hn; rewrite lift_idx_eq_ren_idx, sub_idx_eq_subst_idx, subst_ren_idx.
  apply subst_idx_id; [exact Hn |].
  intros y; unfold single_sub, lift_ren.
  destruct (Nat.ltb y k) eqn:E; [rewrite E; reflexivity |].
  apply Nat.ltb_ge in E.
  assert (Nat.ltb (y + 1) k = false) as E1 by (apply Nat.ltb_ge; lia).
  assert (Nat.eqb (y + 1) k = false) as E2 by (apply Nat.eqb_neq; lia).
  rewrite E1, E2; f_equal; lia.
Qed.

Theorem sub_idx_bvar0_lift1 : forall e k,
  norm_pi e -> sub_idx (TBVar [] 0) k (lift_idx 1 (S k) e) = e.
Proof.
  intros e k Hn; rewrite lift_idx_eq_ren_idx, sub_idx_eq_subst_idx, subst_ren_idx.
  apply subst_idx_id; [exact Hn |].
  intros y; unfold single_sub, lift_ren.
  destruct (Nat.ltb y (S k)) eqn:E.
  - apply Nat.ltb_lt in E.
    destruct (Nat.ltb y k) eqn:E1; [reflexivity |].
    apply Nat.ltb_ge in E1; assert (y = k) by lia; subst y.
    rewrite Nat.eqb_refl; simpl; f_equal; lia.
  - apply Nat.ltb_ge in E.
    assert (Nat.ltb (y + 1) k = false) as E1 by (apply Nat.ltb_ge; lia).
    assert (Nat.eqb (y + 1) k = false) as E2 by (apply Nat.eqb_neq; lia).
    rewrite E1, E2; f_equal; lia.
Qed.

Lemma lift_idx_sub_idx_ge : forall q m p c k,
  c <= k ->
  lift_idx m c (sub_idx p k q) = sub_idx p (m + k) (lift_idx m c q).
Proof.
  intros q m p c k Hck.
  rewrite !lift_idx_eq_ren_idx, !sub_idx_eq_subst_idx, ren_subst_idx, subst_ren_idx.
  apply subst_idx_ext; intros y; unfold single_sub, lift_ren.
  destruct (Nat.ltb y k) eqn:E1; destruct (Nat.ltb y c) eqn:E2.
  - simpl; rewrite E2.
    apply Nat.ltb_lt in E2; assert (Nat.ltb y (m + k) = true) as E3 by (apply Nat.ltb_lt; lia); rewrite E3; reflexivity.
  - simpl; rewrite E2.
    apply Nat.ltb_lt in E1; apply Nat.ltb_ge in E2.
    assert (Nat.ltb (y + m) (m + k) = true) as E3 by (apply Nat.ltb_lt; lia); rewrite E3; reflexivity.
  - apply Nat.ltb_ge in E1; apply Nat.ltb_lt in E2; lia.
  - apply Nat.ltb_ge in E1; apply Nat.ltb_ge in E2.
    destruct (Nat.eqb y k) eqn:Eq.
    + apply Nat.eqb_eq in Eq; subst y.
      assert (Nat.ltb (k + m) (m + k) = false) as E3 by (apply Nat.ltb_ge; lia).
      assert (Nat.eqb (k + m) (m + k) = true) as E4 by (apply Nat.eqb_eq; lia).
      rewrite E3, E4, <- !lift_idx_eq_ren_idx, lift_idx_comp by lia; f_equal; lia.
    + apply Nat.eqb_neq in Eq; simpl.
      assert (Nat.ltb (y - 1) c = false) as E3 by (apply Nat.ltb_ge; lia).
      assert (Nat.ltb (y + m) (m + k) = false) as E4 by (apply Nat.ltb_ge; lia).
      assert (Nat.eqb (y + m) (m + k) = false) as E5 by (apply Nat.eqb_neq; lia).
      rewrite E3, E4, E5; f_equal; lia.
Qed.

Lemma lift_idx_sub_idx_le : forall q m p d k,
  lift_idx m (d + k) (sub_idx p k q) =
  sub_idx (lift_idx m d p) k (lift_idx m (S (d + k)) q).
Proof.
  intros q m p d k.
  rewrite (sub_idx_eq_subst_idx p k q), (sub_idx_eq_subst_idx (lift_idx m d p) k _).
  rewrite (lift_idx_eq_ren_idx m (d + k)), (lift_idx_eq_ren_idx m (S (d + k))).
  rewrite ren_subst_idx, subst_ren_idx.
  apply subst_idx_ext; intros y; unfold single_sub, lift_ren.
  destruct (Nat.ltb y k) eqn:E1.
  - apply Nat.ltb_lt in E1; simpl.
    assert (Nat.ltb y (d + k) = true) as E2 by (apply Nat.ltb_lt; lia).
    assert (Nat.ltb y (S (d + k)) = true) as E3 by (apply Nat.ltb_lt; lia).
    assert (Nat.ltb y k = true) as E1' by (apply Nat.ltb_lt; lia).
    rewrite E2, E3, E1'; reflexivity.
  - apply Nat.ltb_ge in E1.
    destruct (Nat.eqb y k) eqn:Eq.
    + apply Nat.eqb_eq in Eq; subst y.
      assert (Nat.ltb k (S (d + k)) = true) as E2 by (apply Nat.ltb_lt; lia).
      rewrite E2, Nat.ltb_irrefl, Nat.eqb_refl, <- lift_idx_eq_ren_idx.
      replace (d + k) with (k + d) by lia.
      apply (lift_idx_comm p k m 0 d); lia.
    + apply Nat.eqb_neq in Eq; simpl.
      destruct (Nat.ltb y (S (d + k))) eqn:E2.
      * apply Nat.ltb_lt in E2.
        assert (Nat.ltb (y - 1) (d + k) = true) as E3 by (apply Nat.ltb_lt; lia).
        assert (Nat.ltb y k = false) as E4 by (apply Nat.ltb_ge; lia).
        assert (Nat.eqb y k = false) as E5 by (apply Nat.eqb_neq; lia).
        rewrite E3, E4, E5; reflexivity.
      * apply Nat.ltb_ge in E2.
        assert (Nat.ltb (y - 1) (d + k) = false) as E3 by (apply Nat.ltb_ge; lia).
        assert (Nat.ltb (y + m) k = false) as E4 by (apply Nat.ltb_ge; lia).
        assert (Nat.eqb (y + m) k = false) as E5 by (apply Nat.eqb_neq; lia).
        rewrite E3, E4, E5; f_equal; lia.
Qed.

Theorem sub_idx_sub_idx : forall q p1 p2 d k,
  norm_pi p2 ->
  sub_idx p2 (d + k) (sub_idx p1 k q) =
  sub_idx (sub_idx p2 d p1) k (sub_idx p2 (S (d + k)) q).
Proof.
  intros q p1 p2 d k Hn2.
  rewrite (sub_idx_eq_subst_idx p1 k q), (sub_idx_eq_subst_idx p2 (d + k) _),
          (sub_idx_eq_subst_idx p2 (S (d + k)) q), (sub_idx_eq_subst_idx (sub_idx p2 d p1) k _).
  rewrite !subst_subst_idx.
  apply subst_idx_ext; intros y; unfold single_sub.
  destruct (Nat.ltb y k) eqn:E1.
  - apply Nat.ltb_lt in E1; simpl.
    assert (Nat.ltb y (d + k) = true) as E2 by (apply Nat.ltb_lt; lia).
    assert (Nat.ltb y (S (d + k)) = true) as E3 by (apply Nat.ltb_lt; lia).
    assert (Nat.ltb y k = true) as E1' by (apply Nat.ltb_lt; lia).
    rewrite E2, E3; simpl; rewrite E1'; reflexivity.
  - apply Nat.ltb_ge in E1.
    destruct (Nat.eqb y k) eqn:Eq.
    + apply Nat.eqb_eq in Eq; subst y.
      assert (Nat.ltb k (S (d + k)) = true) as E2 by (apply Nat.ltb_lt; lia).
      rewrite E2; simpl; rewrite Nat.ltb_irrefl, Nat.eqb_refl, <- sub_idx_eq_subst_idx.
      replace (d + k) with (k + d) by lia.
      symmetry; apply (lift_idx_sub_idx_ge p1 k p2 0 d); lia.
    + apply Nat.eqb_neq in Eq.
      destruct (Nat.ltb y (S (d + k))) eqn:E2.
      * apply Nat.ltb_lt in E2; simpl.
        assert (Nat.ltb (y - 1) (d + k) = true) as E3 by (apply Nat.ltb_lt; lia).
        assert (Nat.ltb y k = false) as E4 by (apply Nat.ltb_ge; lia).
        assert (Nat.eqb y k = false) as E5 by (apply Nat.eqb_neq; lia).
        rewrite E3; simpl; rewrite E4, E5; reflexivity.
      * apply Nat.ltb_ge in E2.
        destruct (Nat.eqb y (S (d + k))) eqn:Eq2.
        -- apply Nat.eqb_eq in Eq2; subst y; simpl.
           replace (S (d + k) - 1) with (d + k) by lia.
           rewrite Nat.ltb_irrefl, Nat.eqb_refl, <- sub_idx_eq_subst_idx.
           replace (S (d + k)) with ((d + k) + 1) by lia.
           rewrite <- (lift_idx_comp p2 (d + k) 1 0 k) by lia.
           rewrite sub_idx_lift_cancel by (apply norm_pi_lift_idx; exact Hn2); reflexivity.
        -- apply Nat.eqb_neq in Eq2; simpl.
           assert (Nat.ltb (y - 1) (d + k) = false) as E3 by (apply Nat.ltb_ge; lia).
           assert (Nat.eqb (y - 1) (d + k) = false) as E4 by (apply Nat.eqb_neq; lia).
           assert (Nat.ltb (y - 1) k = false) as E5 by (apply Nat.ltb_ge; lia).
           assert (Nat.eqb (y - 1) k = false) as E6 by (apply Nat.eqb_neq; lia).
           rewrite E3, E4; simpl; rewrite E5, E6; reflexivity.
Qed.

Lemma lc_at_sub_idx : forall p k n q,
  k <= n -> lc_at (n - k) p -> lc_at (S n) q -> lc_at n (sub_idx p k q).
Proof.
  intros p k n q Hkn Hp Hq; rewrite sub_idx_eq_subst_idx.
  eapply lc_at_subst_idx; [exact Hq |].
  intros y Hy; unfold single_sub.
  destruct (Nat.ltb y k) eqn:E1; [apply Nat.ltb_lt in E1; simpl; split; [exact I | lia] |].
  apply Nat.ltb_ge in E1; destruct (Nat.eqb y k) eqn:Eq.
  - replace n with ((n - k) + k) by lia; apply lc_at_lift_idx; exact Hp.
  - apply Nat.eqb_neq in Eq; simpl; split; [exact I | lia].
Qed.

Lemma lvl_below_sub_idx : forall i p k q,
  lvl_below i p -> lvl_below i q -> lvl_below i (sub_idx p k q).
Proof.
  intros i p k q Hp Hq; rewrite sub_idx_eq_subst_idx.
  apply lvl_below_subst_idx; [exact Hq |].
  intros y; unfold single_sub.
  destruct (Nat.ltb y k); [exact I |].
  destruct (Nat.eqb y k); [apply lvl_below_lift_idx; exact Hp | exact I].
Qed.

(** *** 3. General Parallel Level Substitution [subst_lvl_par] & Cross-Axis Commutation *)

Fixpoint subst_lvl_par (rho : D -> tm) (q : tm) : tm :=
  let fix go (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => subst_lvl_par rho u :: go us
    end
  in
  match q with
  | TBVar theta y => TBVar (go theta) y
  | TFVar theta x => tconcat (go theta) (rho x)
  | TApp theta m p => TApp (go theta) (subst_lvl_par rho m) (subst_lvl_par rho p)
  | TSort theta l => TSort (go theta) l
  | TPi theta a psi b =>
      mk_pi (go theta) (subst_lvl_par rho a :: go psi) (subst_lvl_par rho b)
  | TLc theta l => TLc (go theta) (subst_lvl_par rho l)
  | TUnbox theta c => TUnbox (go theta) c
  end.

Fixpoint subst_lvl_par_tele (rho : D -> tm) (ts : list tm) : list tm :=
  match ts with
  | [] => []
  | u :: us => subst_lvl_par rho u :: subst_lvl_par_tele rho us
  end.

Lemma subst_lvl_par_tele_fold : forall rho ts,
  (fix go (l : list tm) : list tm :=
    match l with [] => [] | u :: us => subst_lvl_par rho u :: go us end) ts
  = subst_lvl_par_tele rho ts.
Proof.
  intros rho ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma subst_lvl_par_tele_length : forall rho ts,
  length (subst_lvl_par_tele rho ts) = length ts.
Proof.
  intros rho ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma subst_lvl_par_tele_app : forall rho u v,
  subst_lvl_par_tele rho (u ++ v) = subst_lvl_par_tele rho u ++ subst_lvl_par_tele rho v.
Proof.
  intros rho u v; induction u as [|a u IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma subst_lvl_par_tconcat : forall rho phi b,
  subst_lvl_par rho (tconcat phi b) =
  tconcat (subst_lvl_par_tele rho phi) (subst_lvl_par rho b).
Proof.
  intros rho phi []; simpl; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_app.
  - reflexivity.
  - rewrite tconcat_assoc; reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite tconcat_mk_pi; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma subst_lvl_par_mk_pi : forall rho phi psi b,
  subst_lvl_par rho (mk_pi phi psi b) =
  mk_pi (subst_lvl_par_tele rho phi) (subst_lvl_par_tele rho psi) (subst_lvl_par rho b).
Proof.
  intros rho phi [|a psi'] b.
  - unfold mk_pi; simpl; apply subst_lvl_par_tconcat.
  - unfold mk_pi at 1; destruct b; try (simpl; fold_lem subst_lvl_par_tele_fold; reflexivity).
    destruct phi0; [| simpl; fold_lem subst_lvl_par_tele_fold; reflexivity].
    simpl; fold_lem subst_lvl_par_tele_fold.
    rewrite mk_pi_assoc; simpl; rewrite subst_lvl_par_tele_app; reflexivity.
Qed.

Lemma upn_ren_lt : forall k xi y, y < k -> upn_ren k xi y = y.
Proof.
  induction k as [|k IH]; intros xi y Hy; [lia |].
  simpl; rewrite upn_ren_S; destruct y as [|y']; simpl; [reflexivity | f_equal; apply IH; lia].
Qed.

Lemma ren_idx_lc_id : forall t k xi,
  lc_at k t -> (forall y, y < k -> xi y = y) -> ren_idx xi t = t.
Proof.
  refine (tm_ind_mut
    (fun t => forall k xi, lc_at k t -> (forall y, y < k -> xi y = y) -> ren_idx xi t = t)
    (fun ts => forall k xi, lc_at_tele k ts -> (forall y, y < k -> xi y = y) -> ren_idx_tele xi ts = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - destruct H1 as [Hu Hus]; f_equal; [eapply H; eauto |].
    eapply H0; [exact Hus | intros [|z] Hz; simpl; [reflexivity | f_equal; apply H2; lia]].
  - destruct H0 as [Hphi Hy]; f_equal; [eapply H; eauto |].
    assert (Hup : forall z, z < length phi + k -> upn_ren (length phi) xi z = z).
    { clear -H1; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H1; exact Hz |].
      rewrite upn_ren_S; destruct z as [|z']; simpl; [reflexivity | f_equal; apply IH; lia]. }
    apply Hup; exact Hy.
  - f_equal; eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]].
    assert (Hup : forall z, z < length phi + k -> upn_ren (length phi) xi z = z).
    { clear -H3; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H3; exact Hz |].
      rewrite upn_ren_S; destruct z as [|z']; simpl; [reflexivity | f_equal; apply IH; lia]. }
    f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto].
  - f_equal; eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    assert (Hup1 : forall z, z < length phi + k -> upn_ren (length phi) xi z = z).
    { clear -H4; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H4; exact Hz |].
      rewrite upn_ren_S; destruct z as [|z']; simpl; [reflexivity | f_equal; apply IH; lia]. }
    assert (Hup2 : forall z, z < S (length phi + k) -> up_ren (upn_ren (length phi) xi) z = z)
      by (intros [|z] Hz; simpl; [reflexivity | f_equal; apply Hup1; lia]).
    f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto |].
    eapply H2; [exact Hb |].
    replace (S (length psi + (length phi + k))) with (length psi + S (length phi + k)) by lia.
    clear -Hup2; induction (length psi) as [|n IH]; intros z Hz; simpl; [apply Hup2; exact Hz |].
    rewrite upn_ren_S; destruct z as [|z']; simpl; [reflexivity | f_equal; apply IH; lia].
  - destruct H1; f_equal; eapply H; eauto.
  - destruct H1; f_equal; eapply H; eauto.
Qed.

Lemma subst_idx_lc0_id : forall t sigma,
  norm_pi t -> lc_at 0 t -> subst_idx sigma t = t.
Proof.
  intros t sigma Hn Hlc.
  assert (Hgen : forall q k s,
            norm_pi q -> lc_at k q -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx s q = q).
  { refine (tm_ind_mut
      (fun q => forall k s, norm_pi q -> lc_at k q -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx s q = q)
      (fun ts => forall k s, norm_pi_tele ts -> lc_at_tele k ts -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx_tele s ts = ts)
      _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_idx_tele_fold.
    - reflexivity.
    - destruct H1, H2; f_equal; [eapply H; eauto |].
      eapply H0; [assumption | eassumption | intros [|z] Hz; simpl; [reflexivity | rewrite H3 by lia; reflexivity]].
    - destruct H1 as [Hphi Hy].
      assert (Hup : forall z, z < length phi + k -> upn_sub (length phi) s z = TBVar [] z).
      { clear -H2; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H2; exact Hz |].
        rewrite upn_sub_S; destruct z as [|z']; simpl; [reflexivity | rewrite IH by lia; reflexivity]. }
      rewrite (Hup y Hy), (H k s H0 Hphi H2); simpl; rewrite app_nil_r; reflexivity.
    - f_equal; eapply H; eauto.
    - destruct H2 as [Hn1 [Hn2 Hn3]], H3 as [Hl1 [Hl2 Hl3]].
      assert (Hup : forall z, z < length phi + k -> upn_sub (length phi) s z = TBVar [] z).
      { clear -H4; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H4; exact Hz |].
        rewrite upn_sub_S; destruct z as [|z']; simpl; [reflexivity | rewrite IH by lia; reflexivity]. }
      f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto].
    - f_equal; eapply H; eauto.
    - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]].
      assert (Hup1 : forall z, z < length phi + k -> upn_sub (length phi) s z = TBVar [] z).
      { clear -H5; induction (length phi) as [|n IH]; intros z Hz; simpl; [apply H5; exact Hz |].
        rewrite upn_sub_S; destruct z as [|z']; simpl; [reflexivity | rewrite IH by lia; reflexivity]. }
      assert (Hup2 : forall z, z < S (length phi + k) -> up_sub (upn_sub (length phi) s) z = TBVar [] z)
        by (intros [|z] Hz; simpl; [reflexivity | rewrite Hup1 by lia; reflexivity]).
      assert (Hup3 : forall z, z < S (length psi + (length phi + k)) -> upn_sub (length psi) (up_sub (upn_sub (length phi) s)) z = TBVar [] z).
      { replace (S (length psi + (length phi + k))) with (length psi + S (length phi + k)) by lia.
        clear -Hup2; induction (length psi) as [|n IH]; intros z Hz; simpl; [apply Hup2; exact Hz |].
        rewrite upn_sub_S; destruct z as [|z']; simpl; [reflexivity | rewrite IH by lia; reflexivity]. }
      rewrite (H _ _ Hn1 Hl1 H5), (H0 _ _ Hn2 Hl2 Hup1), (H1 _ _ Hn3 Hl3 Hup2), (H2 _ _ Hn4 Hl4 Hup3).
      apply mk_pi_eq_TPi; exact Hnp.
    - destruct H1, H2; f_equal; eapply H; eauto.
    - destruct H1, H2; f_equal; eapply H; eauto. }
  apply (Hgen t 0 sigma Hn Hlc); intros y Hy; lia.
Qed.

Theorem shift_lvl_ren_idx_comm : forall (r : Z) (t : tm) (xi : nat -> nat),
  shift_lvl r (ren_idx xi t) = ren_idx xi (shift_lvl r t).
Proof.
  intros r.
  refine (tm_ind_mut
    (fun t => forall xi, shift_lvl r (ren_idx xi t) = ren_idx xi (shift_lvl r t))
    (fun ts => forall xi, shift_lvl_tele r (ren_idx_tele xi ts) = ren_idx_tele xi (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem ren_idx_tele_fold;
    rewrite ?shift_lvl_tele_length; f_equal; auto.
Qed.

Theorem shift_lvl_subst_idx_comm : forall (r : Z) (t : tm) (sigma : nat -> tm),
  shift_lvl r (subst_idx sigma t) = subst_idx (fun y => shift_lvl r (sigma y)) (shift_lvl r t).
Proof.
  intros r.
  assert (Hup : forall n sigma y,
            shift_lvl r (upn_sub n sigma y) = upn_sub n (fun z => shift_lvl r (sigma z)) y).
  { induction n as [|n IH]; intros sigma y; simpl; [reflexivity |].
    rewrite IH; apply upn_sub_ext; intros [|z]; simpl; [reflexivity | apply shift_lvl_ren_idx_comm]. }
  refine (tm_ind_mut
    (fun t => forall sigma, shift_lvl r (subst_idx sigma t) = subst_idx (fun y => shift_lvl r (sigma y)) (shift_lvl r t))
    (fun ts => forall sigma, shift_lvl_tele r (subst_idx_tele sigma ts) = subst_idx_tele (fun y => shift_lvl r (sigma y)) (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem subst_idx_tele_fold;
    rewrite ?shift_lvl_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|z]; simpl; [reflexivity | apply shift_lvl_ren_idx_comm].
  - rewrite shift_lvl_tconcat, H, Hup; reflexivity.
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply Hup.
  - f_equal; apply H.
  - rewrite shift_lvl_mk_pi; simpl; rewrite H, H0, H1, H2; f_equal.
    + f_equal; [apply subst_idx_ext; intros y; apply Hup |].
      apply subst_idx_tele_ext; intros [|z]; simpl; [reflexivity | rewrite shift_lvl_ren_idx_comm, Hup; reflexivity].
    + apply subst_idx_ext; intros y; rewrite Hup; apply upn_sub_ext; intros [|z]; simpl;
        [reflexivity | rewrite shift_lvl_ren_idx_comm, Hup; reflexivity].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Theorem subst_lvl_par_ren_idx_comm : forall (rho : D -> tm) (t : tm) (xi : nat -> nat),
  (forall x, lc_at 0 (rho x)) ->
  subst_lvl_par rho (ren_idx xi t) = ren_idx xi (subst_lvl_par rho t).
Proof.
  intros rho t xi Hlc; revert t xi.
  refine (tm_ind_mut
    (fun t => forall xi, subst_lvl_par rho (ren_idx xi t) = ren_idx xi (subst_lvl_par rho t))
    (fun ts => forall xi, subst_lvl_par_tele rho (ren_idx_tele xi ts) = ren_idx_tele xi (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - rewrite ren_idx_tconcat, subst_lvl_par_tele_length, H, (ren_idx_lc_id (rho x) 0) by (apply Hlc || intros; lia).
    reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - rewrite ren_idx_mk_pi; simpl; rewrite !subst_lvl_par_tele_length; f_equal; [auto | f_equal; auto | auto].
  - f_equal; auto.
  - f_equal; auto.
Qed.

Theorem subst_lvl_par_subst_idx_comm : forall (rho : D -> tm) (t : tm) (sigma : nat -> tm),
  (forall x, norm_pi (rho x)) ->
  (forall x, lc_at 0 (rho x)) ->
  subst_lvl_par rho (subst_idx sigma t) =
  subst_idx (fun y => subst_lvl_par rho (sigma y)) (subst_lvl_par rho t).
Proof.
  intros rho t sigma Hnorm Hlc.
  assert (Hup : forall n s y,
            subst_lvl_par rho (upn_sub n s y) = upn_sub n (fun z => subst_lvl_par rho (s z)) y).
  { induction n as [|n IH]; intros s y; simpl; [reflexivity |].
    rewrite IH; apply upn_sub_ext; intros [|z]; simpl;
      [reflexivity | apply subst_lvl_par_ren_idx_comm; exact Hlc]. }
  revert t sigma.
  refine (tm_ind_mut
    (fun t => forall sigma,
                subst_lvl_par rho (subst_idx sigma t) =
                subst_idx (fun y => subst_lvl_par rho (sigma y)) (subst_lvl_par rho t))
    (fun ts => forall sigma,
                subst_lvl_par_tele rho (subst_idx_tele sigma ts) =
                subst_idx_tele (fun y => subst_lvl_par rho (sigma y)) (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem subst_idx_tele_fold; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|z]; simpl;
      [reflexivity | apply subst_lvl_par_ren_idx_comm; exact Hlc].
  - rewrite subst_lvl_par_tconcat, H, Hup; reflexivity.
  - rewrite subst_idx_tconcat, subst_lvl_par_tele_length, H, (subst_idx_lc0_id (rho x)) by auto.
    reflexivity.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply Hup.
  - f_equal; apply H.
  - rewrite subst_lvl_par_mk_pi, subst_idx_mk_pi; simpl; rewrite !subst_lvl_par_tele_length, H, H0, H1, H2.
    f_equal.
    + f_equal; [apply subst_idx_ext; intros y; apply Hup |].
      apply subst_idx_tele_ext; intros [|z]; simpl;
        [reflexivity | rewrite (subst_lvl_par_ren_idx_comm rho _ _ Hlc), Hup; reflexivity].
    + apply subst_idx_ext; intros y; rewrite Hup; apply upn_sub_ext; intros [|z]; simpl;
        [reflexivity | rewrite (subst_lvl_par_ren_idx_comm rho _ _ Hlc), Hup; reflexivity].
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Definition single_lvl_sub (p : tm) (x0 : D) (x : D) : tm :=
  if d_ltb x x0 then TFVar [] x
  else if d_eqb x x0 then p
  else TFVar [] (d_shift x (-1)%Z).

Lemma sub_lvl_eq_subst_lvl_par : forall p x0 q,
  sub_lvl p x0 q = subst_lvl_par (single_lvl_sub p x0) q.
Proof.
  intros p x0.
  refine (tm_ind_mut
    (fun q => sub_lvl p x0 q = subst_lvl_par (single_lvl_sub p x0) q)
    (fun ts => sub_lvl_tele p x0 ts = subst_lvl_par_tele (single_lvl_sub p x0) ts)
    _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem subst_lvl_par_tele_fold;
    try (f_equal; auto; fail).
  - unfold single_lvl_sub; rewrite H.
    destruct (d_ltb x x0); [simpl; rewrite app_nil_r; reflexivity |].
    destruct (d_eqb x x0); [reflexivity | simpl; rewrite app_nil_r; reflexivity].
  - f_equal; [exact H | f_equal; [exact H0 | exact H1] | exact H2].
Qed.

Theorem shift_lvl_sub_idx_comm : forall (r : Z) (p : tm) (q : tm) (k : nat),
  shift_lvl r (sub_idx p k q) = sub_idx (shift_lvl r p) k (shift_lvl r q).
Proof.
  intros r p q k; rewrite !sub_idx_eq_subst_idx, shift_lvl_subst_idx_comm.
  apply subst_idx_ext; intros y; unfold single_sub.
  destruct (Nat.ltb y k); [reflexivity |].
  destruct (Nat.eqb y k); [apply shift_lvl_lift_idx_comm | reflexivity].
Qed.

Theorem sub_lvl_lift_idx_comm : forall (p : tm) (x : D) (m : nat) (q : tm) (c : nat),
  lc_at 0 p ->
  sub_lvl p x (lift_idx m c q) = lift_idx m c (sub_lvl p x q).
Proof.
  intros p x m q c Hlc; rewrite !sub_lvl_eq_subst_lvl_par, !lift_idx_eq_ren_idx.
  apply subst_lvl_par_ren_idx_comm.
  intros z; unfold single_lvl_sub; destruct (d_ltb z x); [exact I | destruct (d_eqb z x); [exact Hlc | exact I]].
Qed.

Theorem sub_lvl_sub_idx_comm : forall (p_lvl : tm) (x : D) (q : tm) (p_idx : tm) (k : nat),
  norm_pi p_lvl -> lc_at 0 p_lvl ->
  sub_lvl p_lvl x (sub_idx p_idx k q) =
  sub_idx (sub_lvl p_lvl x p_idx) k (sub_lvl p_lvl x q).
Proof.
  intros p_lvl x q p_idx k Hn Hlc.
  rewrite !sub_lvl_eq_subst_lvl_par, !sub_idx_eq_subst_idx, subst_lvl_par_subst_idx_comm.
  - apply subst_idx_ext; intros y; unfold single_sub.
    destruct (Nat.ltb y k); [reflexivity |].
    destruct (Nat.eqb y k); [| reflexivity].
    rewrite !lift_idx_eq_ren_idx; apply subst_lvl_par_ren_idx_comm.
    intros z; unfold single_lvl_sub; destruct (d_ltb z x); [exact I | destruct (d_eqb z x); [exact Hlc | exact I]].
  - intros z; unfold single_lvl_sub; destruct (d_ltb z x); [exact I | destruct (d_eqb z x); [exact Hn | exact I]].
  - intros z; unfold single_lvl_sub; destruct (d_ltb z x); [exact I | destruct (d_eqb z x); [exact Hlc | exact I]].
Qed.

Lemma norm_pi_subst_lvl_par : forall q rho,
  norm_pi q -> (forall x, norm_pi (rho x)) -> norm_pi (subst_lvl_par rho q).
Proof.
  refine (tm_ind_mut
    (fun q => forall rho, norm_pi q -> (forall x, norm_pi (rho x)) -> norm_pi (subst_lvl_par rho q))
    (fun ts => forall rho, norm_pi_tele ts -> (forall x, norm_pi (rho x)) -> norm_pi_tele (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - apply norm_pi_tconcat; auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb _]]]]; apply norm_pi_mk_pi; [auto | simpl; split; auto | auto].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Lemma lc_at_subst_lvl_par : forall q n rho,
  lc_at n q -> (forall x, lc_at 0 (rho x)) -> lc_at n (subst_lvl_par rho q).
Proof.
  assert (Hlc_mono : forall t k1 k2, lc_at k1 t -> k1 <= k2 -> lc_at k2 t).
  { intros t k1 k2 Ht Hle; rewrite <- (ren_idx_id t (fun y => y)) by reflexivity.
    eapply lc_at_ren_idx; [exact Ht | intros y Hy; lia]. }
  refine (tm_ind_mut
    (fun q => forall n rho, lc_at n q -> (forall x, lc_at 0 (rho x)) -> lc_at n (subst_lvl_par rho q))
    (fun ts => forall n rho, lc_at_tele n ts -> (forall x, lc_at 0 (rho x)) -> lc_at_tele n (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - exact I.
  - destruct H1; split; eauto.
  - destruct H0; split; [eapply H; eauto | assumption].
  - apply lc_at_tconcat; [eapply H; eauto | eapply Hlc_mono; [apply H1 | lia]].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; apply lc_at_mk_pi; [eapply H; eauto | simpl; split; eauto | simpl; eapply H2; eauto].
  - destruct H1; split; eauto.
  - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; [eapply H; eauto | exact Hlc | exact Hpf].
Qed.

Lemma lvl_below_subst_lvl_par : forall q i j rho,
  lvl_below i q -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below j (subst_lvl_par rho q).
Proof.
  refine (tm_ind_mut
    (fun q => forall i j rho, lvl_below i q -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below j (subst_lvl_par rho q))
    (fun ts => forall i j rho, lvl_below_tele i ts -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below_tele j (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold.
  - exact I.
  - destruct H1; split; eauto.
  - eapply H; eauto.
  - destruct H0; apply lvl_below_tconcat; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; apply lvl_below_mk_pi; [eapply H; eauto | simpl; split; eauto | eapply H2; eauto].
  - destruct H1; split; eauto.
  - destruct H1; split; [eapply H; eauto | assumption].
Qed.

Lemma lc_at_shift_lvl : forall k n t,
  lc_at n t <-> lc_at n (shift_lvl k t).
Proof.
  intros k.
  assert (Hdir : forall r t n, lc_at n t -> lc_at n (shift_lvl r t)).
  { intros r.
    refine (tm_ind_mut
      (fun t => forall n, lc_at n t -> lc_at n (shift_lvl r t))
      (fun ts => forall n, lc_at_tele n ts -> lc_at_tele n (shift_lvl_tele r ts))
      _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; rewrite ?shift_lvl_tele_length; try tauto.
    - destruct H1; split; auto.
    - destruct H0; split; auto.
    - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
    - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; repeat split; auto.
    - destruct H1; split; auto.
    - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; auto. }
  intros n t; split; [apply Hdir | intros H; rewrite <- (shift_lvl_zero t); replace 0%Z with (k + (-k))%Z by lia; rewrite <- shift_lvl_add; apply Hdir, H].
Qed.

Lemma lvl_below_shift_lvl : forall k i t,
  lvl_below i t <-> lvl_below (d_shift i k) (shift_lvl k t).
Proof.
  intros k.
  assert (Hdir : forall r i t, lvl_below i t -> lvl_below (d_shift i r) (shift_lvl r t)).
  { intros r i.
    refine (tm_ind_mut
      (fun t => lvl_below i t -> lvl_below (d_shift i r) (shift_lvl r t))
      (fun ts => lvl_below_tele i ts -> lvl_below_tele (d_shift i r) (shift_lvl_tele r ts))
      _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try tauto.
    - destruct H0; split; [auto | apply d_lt_shift_iff; assumption].
    - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
    - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; repeat split; auto. }
  intros i t; split; [apply Hdir |].
  intros H; rewrite <- (shift_lvl_zero t), <- (d_shift_zero i).
  replace 0%Z with (k + (-k))%Z by lia; rewrite <- shift_lvl_add, <- d_shift_add.
  apply Hdir, H.
Qed.

Lemma pfree_lvl_below : forall i t,
  pfree t -> lvl_below i t.
Proof.
  intros i.
  refine (tm_ind_mut
    (fun t => pfree t -> lvl_below i t)
    (fun ts => pfree_tele ts -> lvl_below_tele i ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try contradiction; try tauto.
Qed.

Lemma lc_at_mono : forall t n1 n2,
  lc_at n1 t -> n1 <= n2 -> lc_at n2 t.
Proof.
  intros t n1 n2 Hlc Hle.
  rewrite <- (ren_idx_id t (fun y => y)) by reflexivity.
  eapply lc_at_ren_idx; [exact Hlc | intros y Hy; lia].
Qed.

Lemma lvl_below_mono : forall t i1 i2,
  lvl_below i1 t -> d_le i1 i2 -> lvl_below i2 t.
Proof.
  assert (Hgen : forall t i1 i2, lvl_below i1 t -> d_le i1 i2 -> lvl_below i2 t).
  { refine (tm_ind_mut
      (fun t => forall i1 i2, lvl_below i1 t -> d_le i1 i2 -> lvl_below i2 t)
      (fun ts => forall i1 i2, lvl_below_tele i1 ts -> d_le i1 i2 -> lvl_below_tele i2 ts)
      _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
    - exact I.
    - destruct H1; split; eauto.
    - eapply H; eauto.
    - destruct H0; split; [eapply H; eauto | eapply d_lt_le_trans; eauto].
    - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
    - eapply H; eauto.
    - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; repeat split; eauto.
    - destruct H1; split; eauto.
    - destruct H1; split; [eapply H; eauto | assumption]. }
  exact Hgen.
Qed.

(** ** Cross-Axis Isomorphism Laws: [open_at] <-> [close_at] *)

Fixpoint no_fvar_in_lc_seal (i : D) (t : tm) : Prop :=
  let fix go (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => no_fvar_in_lc_seal i u /\ go us end
  in
  match t with
  | TBVar phi _       => go phi
  | TFVar phi _       => go phi
  | TApp phi m p      => go phi /\ no_fvar_in_lc_seal i m /\ no_fvar_in_lc_seal i p
  | TSort phi _       => go phi
  | TPi phi a psi b   => go phi /\ no_fvar_in_lc_seal i a /\ go psi /\ no_fvar_in_lc_seal i b
  | TLc phi l         => go phi /\ fvar_in_b i l = false
  | TUnbox phi _      => go phi
  end.

Fixpoint no_fvar_in_lc_seal_tele (i : D) (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => no_fvar_in_lc_seal i u /\ no_fvar_in_lc_seal_tele i us end.

Lemma no_fvar_in_lc_seal_tele_fold : forall i ts,
  (fix go (l : list tm) : Prop :=
    match l with [] => True | u :: us => no_fvar_in_lc_seal i u /\ go us end) ts =
  no_fvar_in_lc_seal_tele i ts.
Proof.
  intros i ts; induction ts as [|u us IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma fvar_not_in_false : forall i t,
  fvar_not_in i t -> fvar_in_b i t = false.
Proof.
  intros i.
  refine (tm_ind_mut
    (fun t => fvar_not_in i t -> fvar_in_b i t = false)
    (fun ts => fvar_not_in_tele i ts -> fvar_in_b_tele i ts = false)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - reflexivity.
  - destruct H1; rewrite H, H0 by assumption; reflexivity.
  - apply H; assumption.
  - destruct H0 as [Hphi Hneq]; rewrite H by exact Hphi; simpl.
    destruct (d_eqb x i) eqn:E; [apply d_eqb_spec in E; contradiction | reflexivity].
  - destruct H2 as [Hphi [Hm Hp]]; rewrite H, H0, H1 by assumption; reflexivity.
  - apply H; assumption.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; rewrite H, H0, H1, H2 by assumption; reflexivity.
  - destruct H1; rewrite H, H0 by assumption; reflexivity.
  - destruct H1; apply H; assumption.
Qed.

Lemma close_at_preserves_not_pure_pi : forall i k b,
  no_fvar_in_lc_seal i b -> not_pure_pi b -> not_pure_pi (close_at i k b).
Proof.
  intros i k [] Hseal Hnp; simpl in *; try exact I.
  - destruct (Nat.ltb y (length phi + k)); exact I.
  - destruct (d_eqb x i); exact I.
  - destruct phi; [contradiction | exact I].
  - destruct Hseal as [_ Hf]; rewrite Hf; exact I.
Qed.

Lemma open_fvar_preserves_not_pure_pi : forall i k b,
  not_pure_pi b -> not_pure_pi (sub_idx (TFVar [] i) k b).
Proof.
  intros i k [] Hnp; simpl in *; fold_all; try exact I.
  - destruct (Nat.ltb y (length phi + k)); [exact I |].
    destruct (Nat.eqb y (length phi + k)); exact I.
  - destruct phi; [contradiction | unfold mk_pi; simpl; destruct (sub_idx (TFVar [] i) _ b); try exact I; destruct phi0; exact I].
Qed.

Lemma open_close_id_gen : forall q i k,
  norm_pi q -> lc_at k q -> no_fvar_in_lc_seal i q ->
  sub_idx (TFVar [] i) k (close_at i k q) = q.
Proof.
  refine (tm_ind_mut
    (fun q => forall i k, norm_pi q -> lc_at k q -> no_fvar_in_lc_seal i q ->
                sub_idx (TFVar [] i) k (close_at i k q) = q)
    (fun ts => forall i k, norm_pi_tele ts -> lc_at_tele k ts -> no_fvar_in_lc_seal_tele i ts ->
                sub_idx_tele (TFVar [] i) k (close_at_tele i k ts) = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem no_fvar_in_lc_seal_tele_fold.
  - reflexivity.
  - destruct H1, H2, H3; f_equal; auto.
  - destruct H1 as [Hphi Hy].
    assert (Nat.ltb y (length phi + k) = true) as E by (apply Nat.ltb_lt; exact Hy).
    rewrite E; simpl; fold_all; rewrite close_at_tele_length, E; f_equal; auto.
  - destruct (d_eqb x i) eqn:E; simpl; fold_all; rewrite close_at_tele_length.
    + apply d_eqb_spec in E; subst x.
      rewrite Nat.ltb_irrefl, Nat.eqb_refl; simpl; rewrite app_nil_r; f_equal; auto.
    + f_equal; auto.
  - destruct H2 as [Hn1 [Hn2 Hn3]], H3 as [Hl1 [Hl2 Hl3]], H4 as [Hs1 [Hs2 Hs3]].
    rewrite close_at_tele_length; f_equal; auto.
  - f_equal; auto.
  - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]], H5 as [Hs1 [Hs2 [Hs3 Hs4]]].
    rewrite !close_at_tele_length, H2 by assumption.
    rewrite mk_pi_eq_TPi by exact Hnp; f_equal; auto.
  - destruct H1, H2, H3 as [Hs1 Hf]; rewrite Hf; simpl; fold_all; f_equal; auto.
  - destruct H1, H2; f_equal; auto.
Qed.

Theorem open_close_id : forall i q,
  norm_pi q -> lc_at 0 q -> no_fvar_in_lc_seal i q ->
  open_at i (close_at i 0 q) = q.
Proof.
  intros i q Hn Hlc Hs; apply open_close_id_gen; assumption.
Qed.

Lemma close_open_id_gen : forall r i k,
  norm_pi r -> lc_at (S k) r -> fvar_not_in i r ->
  close_at i k (sub_idx (TFVar [] i) k r) = r.
Proof.
  refine (tm_ind_mut
    (fun r => forall i k, norm_pi r -> lc_at (S k) r -> fvar_not_in i r ->
                close_at i k (sub_idx (TFVar [] i) k r) = r)
    (fun ts => forall i k, norm_pi_tele ts -> lc_at_tele (S k) ts -> fvar_not_in_tele i ts ->
                close_at_tele i k (sub_idx_tele (TFVar [] i) k ts) = ts)
    _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - reflexivity.
  - destruct H1, H2, H3; f_equal; auto.
  - destruct H1 as [Hphi Hy].
    destruct (Nat.ltb y (length phi + k)) eqn:E1.
    + simpl; fold_all; rewrite sub_idx_tele_length, E1; f_equal; auto.
    + apply Nat.ltb_ge in E1.
      assert (y = length phi + k) as Hy_eq by lia; subst y.
      rewrite Nat.eqb_refl; simpl; fold_all; rewrite app_nil_r, sub_idx_tele_length.
      assert (d_eqb i i = true) as Ei by (apply d_eqb_spec; reflexivity).
      rewrite Ei; f_equal; auto.
  - destruct H2 as [Hfphi Hneq]; simpl; fold_all.
    destruct (d_eqb x i) eqn:E; [apply d_eqb_spec in E; contradiction | f_equal; auto].
  - destruct H2 as [Hn1 [Hn2 Hn3]], H3 as [Hl1 [Hl2 Hl3]], H4 as [Hf1 [Hf2 Hf3]].
    rewrite sub_idx_tele_length.
    replace (length phi + S k) with (S (length phi + k)) in * by lia.
    f_equal; auto.
  - f_equal; auto.
  - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]], H5 as [Hf1 [Hf2 [Hf3 Hf4]]].
    replace (length phi + S k) with (S (length phi + k)) in * by lia.
    replace (length psi + S (length phi + k)) with (S (length psi + (length phi + k))) in * by lia.
    rewrite mk_pi_eq_TPi by (apply open_fvar_preserves_not_pure_pi; exact Hnp).
    simpl; fold_all; rewrite !sub_idx_tele_length; f_equal; auto.
  - destruct H1, H2, H3 as [Hf1 Hf2].
    rewrite (fvar_not_in_false i l Hf2); f_equal; auto.
  - destruct H1, H2; f_equal; auto.
Qed.

Theorem close_open_id : forall i r,
  norm_pi r -> lc_at 1 r -> fvar_not_in i r ->
  close_at i 0 (open_at i r) = r.
Proof.
  intros i r Hn Hlc Hf; apply close_open_id_gen; assumption.
Qed.


