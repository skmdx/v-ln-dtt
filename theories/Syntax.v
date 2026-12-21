From Stdlib Require Import List Arith Lia Bool ZArith.
From VLN Require Export Torsor.
Import ListNotations.

(** * 2-Axis Unified Syntax [Lambda^Pi_{LN,Box}] and Algebraic Operations
    Implements Section 3 and Section 5.3.2 of [docs/modal_dependent_v_ln_type_theory.md]:
    - No [abs] node and no start-point label on syntax nodes.
    - Local bound variables [TBVar phi y] (index axis [nat]) and
      outer free parameters [TFVar phi x] (level axis [D]).
    - Non-empty domain encoding [TPi phi a psi b] representing [^\Phi(\Pi^{a :: \Psi} B)],
      so the domain list [a :: psi] cannot be empty.
    - 2-stage O(1) traversal-skipping seals [TLc phi l] and [TUnbox phi c]. *)

Inductive base_lvl : Type := LZero | LOmega.
Inductive uop : Type := USucc | UUniv | ULevelLt.

Unset Elimination Schemes.
Inductive tm : Type :=
| TBVar  (phi : list tm) (y : nat)
| TFVar  (phi : list tm) (x : D)
| TApp   (phi : list tm) (m p : tm)
| TLvl   (phi : list tm) (b : base_lvl)
| TUOp   (phi : list tm) (op : uop) (k : tm)
| TPi    (phi : list tm) (a : tm) (psi : list tm) (b : tm)
| TLc    (phi : list tm) (l : tm)
| TUnbox (phi : list tm) (c : tm).
Set Elimination Schemes.

Notation TZero phi := (TLvl phi LZero).
Notation TOmega phi := (TLvl phi LOmega).
Notation TSucc phi k := (TUOp phi USucc k).
Notation TU phi k := (TUOp phi UUniv k).
Notation TLevelLt phi k := (TUOp phi ULevelLt k).

Fixpoint nat_lvl (n : nat) : tm :=
  match n with 0 => TZero [] | S m => TSucc [] (nat_lvl m) end.
Fixpoint omega_plus (n : nat) : tm :=
  match n with 0 => TOmega [] | S m => TSucc [] (omega_plus m) end.
Definition USort (phi : list tm) (n : nat) := TU phi (nat_lvl n).

Fixpoint tm_ind_mut
  (P : tm -> Prop)
  (Plist : list tm -> Prop)

  (Hnil   : Plist [])
  (Hcons  : forall t ts, P t -> Plist ts -> Plist (t :: ts))
  (HBVar  : forall phi y, Plist phi -> P (TBVar phi y))
  (HFVar  : forall phi x, Plist phi -> P (TFVar phi x))
  (HApp   : forall phi m p, Plist phi -> P m -> P p -> P (TApp phi m p))
  (HLvl   : forall phi l, Plist phi -> P (TLvl phi l))
  (HUOp   : forall phi op t, Plist phi -> P t -> P (TUOp phi op t))
  (HPi    : forall phi a psi b,
    Plist phi -> P a -> Plist psi -> P b -> P (TPi phi a psi b))
  (HLc    : forall phi l, Plist phi -> P l -> P (TLc phi l))
  (HUnbox : forall phi c, Plist phi -> P c -> P (TUnbox phi c))

  (t : tm) : P t :=
    let rec := tm_ind_mut P Plist Hnil Hcons HBVar HFVar HApp HLvl HUOp HPi HLc HUnbox in
    let fix go_list (ts : list tm) : Plist ts :=
      match ts with
      | [] => Hnil
      | u :: us => Hcons u us (rec u) (go_list us)
      end
    in
    match t with
    | TBVar phi y       => HBVar phi y (go_list phi)
    | TFVar phi x       => HFVar phi x (go_list phi)
    | TApp phi m p      => HApp phi m p (go_list phi) (rec m) (rec p)
    | TLvl phi l        => HLvl phi l (go_list phi)
    | TUOp phi op u     => HUOp phi op u (go_list phi) (rec u)
    | TPi phi a psi b   => HPi phi a psi b (go_list phi) (rec a) (go_list psi) (rec b)
    | TLc phi l         => HLc phi l (go_list phi) (rec l)
    | TUnbox phi c      => HUnbox phi c (go_list phi) (rec c)
    end.


Definition tm_ind (P : tm -> Prop)
  (HBVar  : forall phi y, Forall P phi -> P (TBVar phi y))
  (HFVar  : forall phi x, Forall P phi -> P (TFVar phi x))
  (HApp   : forall phi m p, Forall P phi -> P m -> P p -> P (TApp phi m p))
  (HLvl   : forall phi l, Forall P phi -> P (TLvl phi l))
  (HUOp   : forall phi op t, Forall P phi -> P t -> P (TUOp phi op t))
  (HPi    : forall phi a psi b, Forall P phi -> P a -> Forall P psi -> P b -> P (TPi phi a psi b))
  (HLc    : forall phi l, Forall P phi -> P l -> P (TLc phi l))
  (HUnbox : forall phi c, Forall P phi -> P c -> P (TUnbox phi c))
  (t : tm) : P t :=
  tm_ind_mut P (Forall P)
    (Forall_nil P)
    (fun u us Hu Hus => Forall_cons u Hu Hus)
    HBVar HFVar HApp HLvl HUOp HPi HLc HUnbox t.

(** ** Binder length, concatenation [\odot], and normalized [\Pi] constructor *)

Fixpoint tm_len (t : tm) : nat :=
  match t with
  | TBVar phi _     => length phi
  | TFVar phi _     => length phi
  | TApp phi _ _    => length phi
  | TLvl phi _      => length phi
  | TUOp phi _ _     => length phi
  | TPi phi _ _ _   => length phi
  | TLc phi l       => length phi + tm_len l
  | TUnbox phi c    => length phi + tm_len c
  end.

Definition tconcat (phi : list tm) (t : tm) : tm :=
  match t with
  | TBVar psi y       => TBVar (phi ++ psi) y
  | TFVar psi x       => TFVar (phi ++ psi) x
  | TApp psi m p      => TApp (phi ++ psi) m p
  | TLvl psi l        => TLvl (phi ++ psi) l
  | TUOp psi op u      => TUOp (phi ++ psi) op u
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
  | TLvl (_ :: psi) l        => Some (TLvl psi l)
  | TUOp (_ :: psi) op u     => Some (TUOp psi op u)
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

Lemma tconcat_assoc : forall (phi1 phi2 : list tm) (t : tm),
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
  - symmetry; apply tconcat_assoc.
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi /\ norm_pi u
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi /\ pfree u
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
  | TLvl phi _      => go n phi
  | TUOp phi _ u     => go n phi /\ lc_at (length phi + n) u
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi /\ lvl_below i u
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi /\ fvar_not_in i u
  | TPi phi a psi b   => go phi /\ fvar_not_in i a /\ go psi /\ fvar_not_in i b
  | TLc phi l         => go phi /\ fvar_not_in i l
  | TUnbox phi c      => go phi /\ pfree c
  end.

Fixpoint fvar_not_in_tele (i : D) (ts : list tm) : Prop :=
  match ts with [] => True | u :: us => fvar_not_in i u /\ fvar_not_in_tele i us end.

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
  | TLvl theta l =>
      TLvl (go c theta) l
  | TUOp theta op u => TUOp (go c theta) op (lift_idx m (length theta + c) u)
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
  | TLvl phi l        => TLvl (go phi) l
  | TUOp phi op u => TUOp (go phi) op (shift_lvl k u)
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
  | TLvl theta l => TLvl (go theta) l
  | TUOp theta op u => TUOp (go theta) op (lift_lvl r x u)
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
  | TLvl theta l =>
      TLvl (go k theta) l
  | TUOp theta op u => TUOp (go k theta) op (sub_idx p (length theta + k) u)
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
  | TLvl (_ :: psi) l        => sub_idx p 0 (TLvl psi l)
  | TUOp (_ :: psi) op u     => sub_idx p 0 (TUOp psi op u)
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
  | TLvl theta l =>
      TLvl (go theta) l
  | TUOp theta op u => TUOp (go theta) op (sub_lvl p x u)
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi || fvar_in_b i u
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

(** Closing a parameter occurring inside a local seal must expose that
    payload. This can expose a pure product, hence [mk_pi] below. The
    syntactic round trip preserves seals precisely on the fresh fragment
    specified by [no_fvar_in_lc_seal]. *)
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
  | TLvl theta l =>
      TLvl (go k theta) l
  | TUOp theta op u => TUOp (go k theta) op (close_at i (length theta + k) u)
  | TPi theta a psi b =>
      let c1 := length theta + k in
      mk_pi (go k theta) (close_at i c1 a :: go (S c1) psi) (close_at i (S (length psi + c1)) b)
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
    destruct (Nat.eqb y (length phi0 + (length phi + k))); [apply tconcat_assoc | reflexivity].
  - replace (length phi + length phi0 + k) with (length phi0 + (length phi + k)) by lia; reflexivity.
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
    destruct (d_eqb x0 x); [apply tconcat_assoc | reflexivity].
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

(** ** Level shifts and lifts *)

Lemma norm_pi_shift_lvl : forall k t,
  norm_pi t -> norm_pi (shift_lvl k t).
Proof.
  intros k.
  refine (tm_ind_mut
    (fun t => norm_pi t -> norm_pi (shift_lvl k t))
    (fun ts => norm_pi_tele ts -> norm_pi_tele (shift_lvl_tele k ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H1 as [Hphi Hm]; repeat split; auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]]; repeat split; auto.
    destruct b; simpl in *; fold_all; try exact I.
    destruct phi0; [contradiction | exact I].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Theorem lift_lvl_lift_idx_comm : forall (r : nat) (x : D) (m c : nat) (t : tm),
  lift_lvl r x (lift_idx m c t) = lift_idx m c (lift_lvl r x t).
Proof.
  intros r x m c t; revert t c.
  refine (tm_ind_mut
    (fun t => forall c, lift_lvl r x (lift_idx m c t) = lift_idx m c (lift_lvl r x t))
    (fun ts => forall c, lift_lvl_tele r x (lift_idx_tele m c ts) = lift_idx_tele m c (lift_lvl_tele r x ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; rewrite ?lift_lvl_tele_length.
  - reflexivity.
  - f_equal; auto.
  - destruct (Nat.ltb y (length phi + c)); simpl; fold_all; f_equal; auto.
  - destruct (d_ltb x0 x); simpl; fold_all; f_equal; auto.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; try (f_equal; auto; apply d_shift_zero).
Qed.

Lemma shift_lvl_add : forall k1 k2 t,
  shift_lvl k2 (shift_lvl k1 t) = shift_lvl (k1 + k2)%Z t.
Proof.
  intros k1 k2.
  refine (tm_ind_mut
    (fun t => shift_lvl k2 (shift_lvl k1 t) = shift_lvl (k1 + k2)%Z t)
    (fun ts => shift_lvl_tele k2 (shift_lvl_tele k1 ts) = shift_lvl_tele (k1 + k2)%Z ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; try (f_equal; auto; apply d_shift_add).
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try contradiction; try (f_equal; tauto).
Qed.

Theorem lift_lvl_below_id : forall r i x t,
  lvl_below i t -> d_le i x -> lift_lvl r x t = t.
Proof.
  intros r i x.
  refine (tm_ind_mut
    (fun t => lvl_below i t -> d_le i x -> lift_lvl r x t = t)
    (fun ts => lvl_below_tele i ts -> d_le i x -> lift_lvl_tele r x ts = ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try (f_equal; tauto; fail).
  destruct H0 as [Hphi Hlt].
  assert (d_ltb x0 x = true) as E by (apply d_ltb_spec; eapply d_lt_le_trans; eauto).
  rewrite E; f_equal; auto.
Qed.

(** ** Parallel renaming and substitution on both axes *)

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
  | TLvl theta l =>
      TLvl (go xi theta) l
  | TUOp theta op u => TUOp (go xi theta) op (ren_idx (upn_ren (length theta) xi) u)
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0, up_ren_ext; assumption].
  - f_equal; [apply H; assumption | apply upn_ren_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H; assumption | apply H0, upn_ren_ext; assumption | apply H1, upn_ren_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H; assumption | apply H0, upn_ren_ext; assumption].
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0; intros [|z]; simpl; auto].
  - f_equal; [apply H; assumption | apply upn_ren_id; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0; apply upn_ren_id | apply H1; apply upn_ren_id]; assumption.
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0; apply upn_ren_id]; assumption.
  - pose proof (upn_ren_id 1 _ (upn_ren_id (length phi) _ H3)) as Hxi2.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; rewrite ?ren_idx_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply ren_idx_tele_ext; intros [|y]; reflexivity.
  - f_equal; [apply H | apply upn_ren_comp].
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply ren_idx_ext; intros y; apply upn_ren_comp.
  - f_equal; apply H.
  - rewrite H, H0; f_equal; apply ren_idx_ext; intros y; apply upn_ren_comp.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H1 as [Hphi Hm]; repeat split; auto.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - tauto.
  - rewrite <- H, <- H0; tauto.
  - apply H.
  - tauto.
  - rewrite <- H, <- H0, <- H1; tauto.
  - apply H.
  - rewrite <- H, <- H0; tauto.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold; rewrite ?ren_idx_tele_length.
  - exact I.
  - destruct H1 as [Hu Hus]; split; [eapply H; eauto |].
    eapply H0; [exact Hus | intros [|z] Hz; simpl; [lia | apply -> Nat.succ_lt_mono; apply H2; lia]].
  - destruct H0 as [Hphi Hy]; split; [eapply H; eauto | eapply upn_ren_bound; eauto].
  - eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_ren_bound; auto]
                       | eapply H1; [exact Hp | apply upn_ren_bound; auto]].
  - eapply H; eauto.
  - destruct H1 as [Hphi Hm]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_ren_bound; auto]].
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    pose proof (upn_ren_bound (length phi) _ _ _ H4) as Hb1.
    pose proof (upn_ren_bound 1 _ _ _ Hb1) as Hb2.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - exact I.
  - destruct H1; split; eauto.
  - eapply H; eauto.
  - destruct H0; split; [eapply H; eauto | assumption].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H1 as [Hphi Hm]; repeat split; eauto.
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
  rewrite upn_ren_S, <- up_ren_lift_ren.
  apply up_ren_ext, IH.
Qed.

Lemma lift_idx_eq_ren_idx : forall m t c,
  lift_idx m c t = ren_idx (lift_ren m c) t.
Proof.
  intros m.
  refine (tm_ind_mut
    (fun t => forall c, lift_idx m c t = ren_idx (lift_ren m c) t)
    (fun ts => forall c, lift_idx_tele m c ts = ren_idx_tele (lift_ren m c) ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - rewrite H, H0; f_equal; symmetry; apply ren_idx_tele_ext, up_ren_lift_ren.
  - rewrite H, upn_ren_lift_ren; unfold lift_ren.
    destruct (Nat.ltb y (length phi + c)); reflexivity.
  - f_equal; apply H.
  - rewrite H, !H0, !H1; f_equal; symmetry; apply ren_idx_ext, upn_ren_lift_ren.
  - f_equal; apply H.
  - rewrite H, !H0; f_equal; symmetry; apply ren_idx_ext, upn_ren_lift_ren.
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

Lemma norm_pi_lift_idx m t c : norm_pi t -> norm_pi (lift_idx m c t).
Proof. rewrite lift_idx_eq_ren_idx; apply norm_pi_ren_idx. Qed.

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
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Nat.ltb_spec0 a b)
  end; lia.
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

Local Arguments mk_pi : simpl never.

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
  | TLvl theta l =>
      TLvl (go sigma theta) l
  | TUOp theta op u => TUOp (go sigma theta) op (subst_idx (upn_sub (length theta) sigma) u)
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
  intros sigma phi []; simpl; fold subst_idx_tele in *;
    rewrite ?subst_idx_tele_app, ?length_app, ?upn_sub_add.
  - apply tconcat_assoc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - symmetry; apply tconcat_mk_pi.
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
  - unfold mk_pi at 1; destruct b; try (simpl; fold subst_idx_tele in *; reflexivity).
    destruct phi0; [| simpl; fold subst_idx_tele in *; reflexivity].
    simpl; fold subst_idx_tele in *.
    rewrite mk_pi_assoc; simpl; rewrite subst_idx_tele_app, length_app; simpl.
    rewrite upn_sub_add; reflexivity.
Qed.

Theorem subst_idx_ext : forall t s1 s2,
  (forall y, s1 y = s2 y) -> subst_idx s1 t = subst_idx s2 t.
Proof.
  refine (tm_ind_mut
    (fun t => forall s1 s2, (forall y, s1 y = s2 y) -> subst_idx s1 t = subst_idx s2 t)
    (fun ts => forall s1 s2, (forall y, s1 y = s2 y) -> subst_idx_tele s1 ts = subst_idx_tele s2 ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold subst_idx_tele in *.
  - reflexivity.
  - f_equal; [apply H; assumption | apply H0, up_sub_ext; assumption].
  - f_equal; [apply H; assumption | apply upn_sub_ext; assumption].
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0, upn_sub_ext | apply H1, upn_sub_ext]; assumption.
  - f_equal; apply H; assumption.
  - f_equal; [apply H | apply H0, upn_sub_ext]; assumption.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold subst_idx_tele in *.
  - reflexivity.
  - destruct H1; f_equal; [apply H; assumption | apply H0; [assumption | intros [|z]; simpl; [reflexivity | rewrite H2; reflexivity]]].
  - rewrite (upn_sub_id (length phi) sigma H1), H by assumption; simpl; rewrite app_nil_r; reflexivity.
  - f_equal; apply H; assumption.
  - destruct H2 as [Hphi [Hm Hp]]; f_equal;
      [apply H | apply H0; [| apply upn_sub_id] | apply H1; [| apply upn_sub_id]]; assumption.
  - f_equal; apply H; assumption.
  - destruct H1 as [Hphi Hm]; f_equal;
      [apply H | apply H0; [| apply upn_sub_id]]; assumption.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb Hnp]]]].
    pose proof (upn_sub_id 1 _ (upn_sub_id (length phi) _ H4)) as Hs2; simpl in Hs2.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold subst_idx_tele in *.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; simpl; [reflexivity | rewrite !ren_idx_comp; reflexivity].
  - rewrite ren_idx_tconcat, subst_idx_tele_length, H, upn_ren_sub_comp; reflexivity.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0, H1; f_equal;
      apply subst_idx_ext; intros y; apply upn_ren_sub_comp.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0; f_equal;
      apply subst_idx_ext; intros y; apply upn_ren_sub_comp.
  - rewrite ren_idx_mk_pi; simpl; rewrite !subst_idx_tele_length, H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_ren_sub_comp.
      * apply subst_idx_tele_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_ren_sub_comp (S (length phi))).
    + apply subst_idx_ext; intros y; rewrite upn_ren_sub_comp.
      apply upn_sub_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_ren_sub_comp (S (length phi))).
  - f_equal; apply H.
  - f_equal; apply H.
Qed.

Theorem subst_ren_idx : forall t xi sigma,
  subst_idx sigma (ren_idx xi t) = subst_idx (fun y => sigma (xi y)) t.
Proof.
  refine (tm_ind_mut
    (fun t => forall xi sigma, subst_idx sigma (ren_idx xi t) = subst_idx (fun y => sigma (xi y)) t)
    (fun ts => forall xi sigma, subst_idx_tele sigma (ren_idx_tele xi ts) = subst_idx_tele (fun y => sigma (xi y)) ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold subst_idx_tele in *;
    rewrite ?ren_idx_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; reflexivity.
  - rewrite H, upn_sub_ren_comp; reflexivity.
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply upn_sub_ren_comp.
  - f_equal; apply H.
  - rewrite H, H0; f_equal; apply subst_idx_ext; intros y; apply upn_sub_ren_comp.
  - rewrite H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_sub_ren_comp.
      * apply subst_idx_tele_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_sub_ren_comp (S (length phi))).
    + apply subst_idx_ext; intros y; rewrite upn_sub_ren_comp.
      apply upn_sub_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_sub_ren_comp (S (length phi))).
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold subst_idx_tele in *.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|y]; simpl;
      [reflexivity | rewrite subst_ren_idx, ren_subst_idx; reflexivity].
  - rewrite subst_idx_tconcat, subst_idx_tele_length, H, upn_sub_sub_comp; reflexivity.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0, H1; f_equal;
      apply subst_idx_ext; intros y; apply upn_sub_sub_comp.
  - f_equal; apply H.
  - rewrite !subst_idx_tele_length, H, H0; f_equal;
      apply subst_idx_ext; intros y; apply upn_sub_sub_comp.
  - rewrite subst_idx_mk_pi; simpl; rewrite !subst_idx_tele_length, H, H0, H1, H2; f_equal.
    + f_equal.
      * apply subst_idx_ext; intros y; apply upn_sub_sub_comp.
      * apply subst_idx_tele_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_sub_sub_comp (S (length phi))).
    + apply subst_idx_ext; intros y; rewrite upn_sub_sub_comp.
      apply upn_sub_ext; rewrite <- !upn_sub_S, <- ?upn_ren_S; apply (upn_sub_sub_comp (S (length phi))).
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold subst_idx_tele in *.
  - exact I.
  - destruct H1; split; [apply H; assumption | apply H0; [assumption | apply (upn_sub_norm_pi 1); assumption]].
  - apply norm_pi_tconcat; [apply H; assumption | apply upn_sub_norm_pi; assumption].
  - apply H; assumption.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [apply H | apply H0; [| apply upn_sub_norm_pi] | apply H1; [| apply upn_sub_norm_pi]]; assumption.
  - apply H; assumption.
  - destruct H1 as [Hphi Hm]; repeat split;
      [apply H | apply H0; [| apply upn_sub_norm_pi]]; assumption.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb _]]]].
    apply norm_pi_mk_pi.
    + apply H; assumption.
    + simpl; split; [apply H0; [| apply upn_sub_norm_pi] | apply H1; [| rewrite <- upn_sub_S; apply (upn_sub_norm_pi (S (length phi)))]]; assumption.
    + apply H2; [exact Hb | apply (upn_sub_norm_pi (length psi)); rewrite <- upn_sub_S; apply (upn_sub_norm_pi (S (length phi))); exact H4].
  - destruct H1; split; [apply H; assumption | assumption].
  - destruct H1; split; [apply H; assumption | assumption].
Qed.

Lemma lc_at_tele_app : forall u v k,
  lc_at_tele k (u ++ v) <-> lc_at_tele k u /\ lc_at_tele (length u + k) v.
Proof.
  induction u as [|a u IH]; intros v k; simpl; [tauto |].
  rewrite IH, Nat.add_succ_r; tauto.
Qed.

Lemma lc_at_tconcat : forall n phi b,
  lc_at_tele n phi -> lc_at (length phi + n) b -> lc_at n (tconcat phi b).
Proof.
  intros n phi [] Hphi Hb; simpl in *; fold_all; rewrite lc_at_tele_app, ?length_app.
  - split; [tauto | lia].
  - tauto.
  - replace (length phi + length phi0 + n) with (length phi0 + (length phi + n)) by lia; tauto.
  - tauto.
  - replace (length phi + length phi0 + n) with (length phi0 + (length phi + n)) by lia; tauto.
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
  intros n phi [|a psi'] b Hphi Hpsi Hb; unfold mk_pi.
  - apply lc_at_tconcat; assumption.
  - destruct Hpsi as [Ha Hpsi'].
    replace (length (a :: psi') + (length phi + n)) with (S (length psi' + (length phi + n))) in Hb by reflexivity.
    destruct b; unfold mk_pi; simpl in *; fold_all; try tauto.
    destruct phi0; unfold mk_pi; simpl in *; fold_all; [| tauto].
    rewrite lc_at_tele_app, length_app; simpl.
    replace (length psi' + S (length phi + n)) with (S (length psi' + (length phi + n))) by lia.
    replace (S (length psi' + S (length psi) + (length phi + n)))
       with (S (length psi + S (length psi' + (length phi + n)))) by lia.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold subst_idx_tele in *.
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
  - destruct H1 as [Hphi Hm]; rewrite !subst_idx_tele_length; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_sub_lc_at; auto]].
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    apply lc_at_mk_pi; simpl; rewrite ?subst_idx_tele_length.
    + eapply H; eauto.
    + simpl; split; [eapply H0; [exact Ha | apply upn_sub_lc_at; auto] |].
      eapply H1; [exact Hpsi | rewrite <- upn_sub_S; apply (upn_sub_lc_at (S (length phi)) n m); exact H4].
    + simpl.
      replace (S (length psi + (length phi + m))) with (length psi + S (length phi + m)) by lia.
      replace (S (length psi + (length phi + n))) with (length psi + S (length phi + n)) in Hb by lia.
      eapply H2; [exact Hb | apply upn_sub_lc_at; rewrite <- upn_sub_S; apply (upn_sub_lc_at (S (length phi)) n m); exact H4].
  - destruct H1; split; [eapply H; eauto | assumption].
  - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; [eapply H; eauto | exact Hlc | exact Hpf].
Qed.

Lemma lvl_below_tele_app : forall i u v,
  lvl_below_tele i (u ++ v) <-> lvl_below_tele i u /\ lvl_below_tele i v.
Proof.
  intros i u; induction u as [|a u IH]; intros v; simpl; [tauto | rewrite IH; tauto].
Qed.

Lemma lvl_below_tconcat : forall i phi b,
  lvl_below_tele i phi -> lvl_below i b -> lvl_below i (tconcat phi b).
Proof.
  intros i phi [] Hphi Hb; simpl in *; fold_all; rewrite lvl_below_tele_app; tauto.
Qed.

Lemma lvl_below_mk_pi : forall i phi psi b,
  lvl_below_tele i phi -> lvl_below_tele i psi -> lvl_below i b ->
  lvl_below i (mk_pi phi psi b).
Proof.
  intros i phi [|a psi'] b Hphi Hpsi Hb; unfold mk_pi.
  - apply lvl_below_tconcat; assumption.
  - destruct Hpsi as [Ha Hpsi'].
    destruct b; unfold mk_pi; simpl in *; fold_all; try tauto.
    destruct phi0; unfold mk_pi; simpl in *; fold_all; [rewrite lvl_below_tele_app; simpl; tauto | tauto].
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold subst_idx_tele in *.
  - exact I.
  - destruct H1; split; [eapply H; eauto | eapply H0; [eassumption | apply (upn_sub_lvl_below 1); assumption]].
  - apply lvl_below_tconcat; [eapply H; eauto | apply upn_sub_lvl_below; assumption].
  - destruct H0; split; [eapply H; eauto | assumption].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_sub_lvl_below; auto]
                       | eapply H1; [exact Hp | apply upn_sub_lvl_below; auto]].
  - eapply H; eauto.
  - destruct H1 as [Hphi Hm]; repeat split;
      [eapply H; eauto | eapply H0; [exact Hm | apply upn_sub_lvl_below; auto]].
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    apply lvl_below_mk_pi.
    + eapply H; eauto.
    + simpl; split; [eapply H0; [exact Ha | apply upn_sub_lvl_below; auto] |].
      eapply H1; [exact Hpsi | rewrite <- upn_sub_S; apply (upn_sub_lvl_below (S (length phi))); auto].
    + eapply H2; [exact Hb | apply upn_sub_lvl_below; rewrite <- upn_sub_S; apply (upn_sub_lvl_below (S (length phi))); auto].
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
  rewrite upn_sub_S, <- up_sub_single_sub.
  apply up_sub_ext, IH.
Qed.

Lemma sub_idx_eq_subst_idx : forall p t k,
  sub_idx p k t = subst_idx (single_sub p k) t.
Proof.
  intros p.
  refine (tm_ind_mut
    (fun t => forall k, sub_idx p k t = subst_idx (single_sub p k) t)
    (fun ts => forall k, sub_idx_tele p k ts = subst_idx_tele (single_sub p k) ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold subst_idx_tele in *.
  - reflexivity.
  - rewrite H, H0; f_equal; symmetry; apply subst_idx_tele_ext, up_sub_single_sub.
  - rewrite H, upn_sub_single_sub; unfold single_sub.
    destruct (Nat.ltb y (length phi + k)); [simpl; rewrite app_nil_r; reflexivity |].
    destruct (Nat.eqb y (length phi + k)); [reflexivity | simpl; rewrite app_nil_r; reflexivity].
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; symmetry; apply subst_idx_ext, upn_sub_single_sub.
  - f_equal; apply H.
  - rewrite H, H0; f_equal; symmetry; apply subst_idx_ext, upn_sub_single_sub.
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

(** *** Single-variable index operations *)

Lemma norm_pi_sub_idx p t k :
  norm_pi p -> norm_pi t -> norm_pi (sub_idx p k t).
Proof.
  intros P T; rewrite sub_idx_eq_subst_idx; apply norm_pi_subst_idx; [exact T|].
  intros y; unfold single_sub; destruct (y <? k), (Nat.eqb y k);
    simpl; auto using norm_pi_lift_idx.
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

Local Ltac index_cases :=
  repeat first
    [ progress cbn [ren_idx subst_idx upn_ren upn_sub length tconcat]
    | match goal with
      | |- context [if ?a <? ?b then _ else _] => destruct (Nat.ltb_spec0 a b)
      | |- context [if Nat.eqb ?a ?b then _ else _] => destruct (Nat.eqb_spec a b)
      end ];
  rewrite ?tconcat_nil; try reflexivity; try lia; try solve [f_equal; lia].

Lemma lift_idx_sub_idx_ge : forall q m p c k,
  c <= k ->
  lift_idx m c (sub_idx p k q) = sub_idx p (m + k) (lift_idx m c q).
Proof.
  intros q m p c k Hck.
  rewrite !lift_idx_eq_ren_idx, !sub_idx_eq_subst_idx, ren_subst_idx, subst_ren_idx.
  apply subst_idx_ext; intros y; unfold single_sub, lift_ren.
  index_cases.
  fold (lift_ren m c); rewrite <- lift_idx_eq_ren_idx, lift_idx_comp by lia; f_equal; lia.
Qed.

Lemma lift_idx_sub_idx_le : forall q m p d k,
  lift_idx m (d + k) (sub_idx p k q) =
  sub_idx (lift_idx m d p) k (lift_idx m (S (d + k)) q).
Proof.
  intros q m p d k.
  rewrite !sub_idx_eq_subst_idx.
  rewrite (lift_idx_eq_ren_idx m _ (d + k)), (lift_idx_eq_ren_idx m _ (S (d + k))).
  rewrite ren_subst_idx, subst_ren_idx.
  apply subst_idx_ext; intros y; unfold single_sub, lift_ren; index_cases.
  fold (lift_ren m (d + k)); rewrite <- lift_idx_eq_ren_idx.
  replace (d + k) with (k + d) by lia.
  apply lift_idx_comm; lia.
Qed.

Theorem sub_idx_sub_idx : forall q p1 p2 d k,
  norm_pi p2 ->
  sub_idx p2 (d + k) (sub_idx p1 k q) =
  sub_idx (sub_idx p2 d p1) k (sub_idx p2 (S (d + k)) q).
Proof.
  intros q p1 p2 d k Hn2.
  rewrite (sub_idx_eq_subst_idx p1 q k), (sub_idx_eq_subst_idx p2 _ (d + k)),
          (sub_idx_eq_subst_idx p2 q (S (d + k))), (sub_idx_eq_subst_idx (sub_idx p2 d p1) _ k).
  rewrite !subst_subst_idx.
  apply subst_idx_ext; intros y; unfold single_sub; index_cases.
  - fold (single_sub p2 (d + k)); rewrite <- sub_idx_eq_subst_idx.
    replace (d + k) with (k + d) by lia.
    symmetry; apply lift_idx_sub_idx_ge; lia.
  - fold (single_sub (sub_idx p2 d p1) k); rewrite <- sub_idx_eq_subst_idx.
    replace (S (d + k)) with ((d + k) + 1) by lia.
    rewrite <- (lift_idx_comp p2 (d + k) 1 0 k) by lia.
    rewrite sub_idx_lift_cancel by (apply norm_pi_lift_idx; exact Hn2); reflexivity.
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
  | TLvl theta l => TLvl (go theta) l
  | TUOp theta op u => TUOp (go theta) op (subst_lvl_par rho u)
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

Lemma upn_ren_fixed n k xi :
  (forall y, y < k -> xi y = y) ->
  forall y, y < n + k -> upn_ren n xi y = y.
Proof.
  intros H; induction n; simpl; [exact H|].
  rewrite upn_ren_S; intros [|y] Hy; simpl; [reflexivity | f_equal; apply IHn; lia].
Qed.

Lemma upn_sub_fixed n k s :
  (forall y, y < k -> s y = TBVar [] y) ->
  forall y, y < n + k -> upn_sub n s y = TBVar [] y.
Proof.
  intros H; induction n; simpl; [exact H|].
  rewrite upn_sub_S; intros [|y] Hy; simpl; [reflexivity | rewrite IHn by lia; reflexivity].
Qed.

Lemma ren_idx_lc_id : forall t k xi,
  lc_at k t -> (forall y, y < k -> xi y = y) -> ren_idx xi t = t.
Proof.
  refine (tm_ind_mut
    (fun t => forall k xi, lc_at k t -> (forall y, y < k -> xi y = y) -> ren_idx xi t = t)
    (fun ts => forall k xi, lc_at_tele k ts -> (forall y, y < k -> xi y = y) -> ren_idx_tele xi ts = ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem ren_idx_tele_fold.
  - reflexivity.
  - destruct H1 as [Hu Hus]; f_equal; [eapply H; eauto |].
    eapply H0; [exact Hus | intros [|z] Hz; simpl; [reflexivity | f_equal; apply H2; lia]].
  - destruct H0 as [Hphi Hy]; f_equal; [eapply H; eauto |].
    exact (upn_ren_fixed (length phi) _ _ H1 _ Hy).
  - f_equal; eapply H; eauto.
  - destruct H2 as [Hphi [Hm Hp]].
    pose proof (upn_ren_fixed (length phi) _ _ H3) as Hup.
    f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto].
  - f_equal; eapply H; eauto.
  - destruct H1 as [Hphi Hm].
    pose proof (upn_ren_fixed (length phi) _ _ H2) as Hup.
    f_equal; [eapply H; eauto | eapply H0; eauto].
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]].
    pose proof (upn_ren_fixed (length phi) _ _ H4) as Hup1.
    pose proof (upn_ren_fixed 1 _ _ Hup1) as Hup2; simpl in Hup2.
    f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto |].
    eapply H2; [exact Hb |].
    replace (S (length psi + (length phi + k))) with (length psi + S (length phi + k)) by lia.
    apply upn_ren_fixed, Hup2.
  - destruct H1; f_equal; eapply H; eauto.
  - destruct H1; f_equal; eapply H; eauto.
Qed.

Lemma subst_idx_lc_id : forall q k s,
  norm_pi q -> lc_at k q -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx s q = q.
Proof.
  refine (tm_ind_mut
    (fun q => forall k s, norm_pi q -> lc_at k q -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx s q = q)
    (fun ts => forall k s, norm_pi_tele ts -> lc_at_tele k ts -> (forall y, y < k -> s y = TBVar [] y) -> subst_idx_tele s ts = ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold subst_idx_tele in *.
  - reflexivity.
  - destruct H1, H2; f_equal; [eapply H; eauto |].
    eapply H0; [assumption | eassumption | intros [|z] Hz; simpl; [reflexivity | rewrite H3 by lia; reflexivity]].
  - destruct H1 as [Hphi Hy].
    pose proof (upn_sub_fixed (length phi) _ _ H2) as Hup.
    rewrite (Hup y Hy), (H k s H0 Hphi H2); simpl; rewrite app_nil_r; reflexivity.
  - f_equal; eapply H; eauto.
  - destruct H2 as [Hn1 [Hn2 Hn3]], H3 as [Hl1 [Hl2 Hl3]].
    pose proof (upn_sub_fixed (length phi) _ _ H4) as Hup.
    f_equal; [eapply H; eauto | eapply H0; eauto | eapply H1; eauto].
  - f_equal; eapply H; eauto.
  - destruct H1 as [Hn1 Hn2], H2 as [Hl1 Hl2].
    pose proof (upn_sub_fixed (length phi) _ _ H3) as Hup.
    f_equal; [eapply H; eauto | eapply H0; eauto].
  - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]].
    pose proof (upn_sub_fixed (length phi) _ _ H5) as Hup1.
    pose proof (upn_sub_fixed 1 _ _ Hup1) as Hup2; simpl in Hup2.
    pose proof (upn_sub_fixed (length psi) _ _ Hup2) as Hup3.
    rewrite Nat.add_succ_r in Hup3.
    rewrite (H _ _ Hn1 Hl1 H5), (H0 _ _ Hn2 Hl2 Hup1), (H1 _ _ Hn3 Hl3 Hup2), (H2 _ _ Hn4 Hl4 Hup3).
    apply mk_pi_eq_TPi; exact Hnp.
  - destruct H1, H2; f_equal; eapply H; eauto.
  - destruct H1, H2; f_equal; eapply H; eauto.
Qed.

Lemma subst_idx_lc0_id t sigma :
  norm_pi t -> lc_at 0 t -> subst_idx sigma t = t.
Proof. intros; eapply subst_idx_lc_id; eauto; lia. Qed.

Lemma lift_idx_zero c t : lift_idx 0 c t = t.
Proof.
  rewrite lift_idx_eq_ren_idx; apply ren_idx_id; unfold lift_ren.
  intros y; destruct (y <? c); lia.
Qed.

Theorem lift_idx_lc_id t n m c :
  lc_at n t -> n <= c -> lift_idx m c t = t.
Proof.
  intros H L; rewrite lift_idx_eq_ren_idx; eapply ren_idx_lc_id; [exact H |].
  intros y Hy; unfold lift_ren; destruct (Nat.ltb_spec0 y c); lia.
Qed.

Theorem sub_idx_lc_id q n p k :
  norm_pi q -> lc_at n q -> n <= k -> sub_idx p k q = q.
Proof.
  intros N H L; rewrite sub_idx_eq_subst_idx; eapply subst_idx_lc_id; [exact N | exact H |].
  intros y Hy; unfold single_sub; destruct (Nat.ltb_spec0 y k); [reflexivity|lia].
Qed.

Theorem shift_lvl_ren_idx_comm : forall (r : Z) (t : tm) (xi : nat -> nat),
  shift_lvl r (ren_idx xi t) = ren_idx xi (shift_lvl r t).
Proof.
  intros r.
  refine (tm_ind_mut
    (fun t => forall xi, shift_lvl r (ren_idx xi t) = ren_idx xi (shift_lvl r t))
    (fun ts => forall xi, shift_lvl_tele r (ren_idx_tele xi ts) = ren_idx_tele xi (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem ren_idx_tele_fold;
    rewrite ?shift_lvl_tele_length; f_equal; auto.
Qed.

Lemma map_upn_sub (f : tm -> tm) :
  f (TBVar [] 0) = TBVar [] 0 ->
  (forall t, f (ren_idx S t) = ren_idx S (f t)) ->
  forall n sigma y, f (upn_sub n sigma y) = upn_sub n (fun z => f (sigma z)) y.
Proof.
  intros Z R; induction n as [|n IH]; intros sigma y; simpl; [reflexivity|].
  rewrite IH; apply upn_sub_ext; intros [|z]; simpl; auto.
Qed.

Theorem shift_lvl_subst_idx_comm : forall (r : Z) (t : tm) (sigma : nat -> tm),
  shift_lvl r (subst_idx sigma t) = subst_idx (fun y => shift_lvl r (sigma y)) (shift_lvl r t).
Proof.
  intros r.
  pose proof (map_upn_sub (shift_lvl r) eq_refl (fun t => shift_lvl_ren_idx_comm r t S)) as Hup.
  refine (tm_ind_mut
    (fun t => forall sigma, shift_lvl r (subst_idx sigma t) = subst_idx (fun y => shift_lvl r (sigma y)) (shift_lvl r t))
    (fun ts => forall sigma, shift_lvl_tele r (subst_idx_tele sigma ts) = subst_idx_tele (fun y => shift_lvl r (sigma y)) (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold subst_idx_tele in *;
    rewrite ?shift_lvl_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|z]; simpl; [reflexivity | apply shift_lvl_ren_idx_comm].
  - rewrite shift_lvl_tconcat, H, Hup; reflexivity.
  - f_equal; apply H.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply Hup.
  - f_equal; apply H.
  - rewrite H, H0; f_equal; apply subst_idx_ext; intros y; apply Hup.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem ren_idx_tele_fold; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - rewrite ren_idx_tconcat, subst_lvl_par_tele_length, H, (ren_idx_lc_id (rho x) 0) by (apply Hlc || intros; lia).
    reflexivity.
  - f_equal; auto.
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
  pose proof (map_upn_sub (subst_lvl_par rho) eq_refl
    (fun t => subst_lvl_par_ren_idx_comm rho t S Hlc)) as Hup.
  revert t sigma.
  refine (tm_ind_mut
    (fun t => forall sigma,
                subst_lvl_par rho (subst_idx sigma t) =
                subst_idx (fun y => subst_lvl_par rho (sigma y)) (subst_lvl_par rho t))
    (fun ts => forall sigma,
                subst_lvl_par_tele rho (subst_idx_tele sigma ts) =
                subst_idx_tele (fun y => subst_lvl_par rho (sigma y)) (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold subst_idx_tele in *; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - reflexivity.
  - rewrite H, H0; f_equal; apply subst_idx_tele_ext; intros [|z]; simpl;
      [reflexivity | apply subst_lvl_par_ren_idx_comm; exact Hlc].
  - rewrite subst_lvl_par_tconcat, H, Hup; reflexivity.
  - rewrite subst_idx_tconcat, subst_lvl_par_tele_length, H, (subst_idx_lc0_id (rho x)) by auto.
    reflexivity.
  - rewrite H, H0, H1; f_equal; apply subst_idx_ext; intros y; apply Hup.
  - f_equal; apply H.
  - rewrite H, H0; f_equal; apply subst_idx_ext; intros y; apply Hup.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_all; fold_lem subst_lvl_par_tele_fold;
    try solve [f_equal; auto].
  - unfold single_lvl_sub; rewrite H.
    destruct (d_ltb x x0); [simpl; rewrite app_nil_r; reflexivity |].
    destruct (d_eqb x x0); [reflexivity | simpl; rewrite app_nil_r; reflexivity].
  - f_equal; [exact H | f_equal; [exact H0 | exact H1] | exact H2].
Qed.

Theorem shift_lvl_lift_idx_comm k m c t :
  shift_lvl k (lift_idx m c t) = lift_idx m c (shift_lvl k t).
Proof. rewrite !lift_idx_eq_ren_idx; apply shift_lvl_ren_idx_comm. Qed.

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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold.
  - exact I.
  - destruct H1; split; auto.
  - auto.
  - apply norm_pi_tconcat; auto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; auto.
  - auto.
  - destruct H1 as [Hphi Hm]; repeat split; auto.
  - destruct H3 as [Hphi [Ha [Hpsi [Hb _]]]]; apply norm_pi_mk_pi; [auto | simpl; split; auto | auto].
  - destruct H1; split; auto.
  - destruct H1; split; auto.
Qed.

Lemma norm_pi_sub_lvl p x t :
  norm_pi p -> norm_pi t -> norm_pi (sub_lvl p x t).
Proof.
  intros P T; rewrite sub_lvl_eq_subst_lvl_par; apply norm_pi_subst_lvl_par; [exact T|].
  intros z; unfold single_lvl_sub; destruct (d_ltb z x), (d_eqb z x); auto; exact I.
Qed.

Lemma lc_at_mono : forall t n1 n2,
  lc_at n1 t -> n1 <= n2 -> lc_at n2 t.
Proof.
  intros t n1 n2 Hlc Hle.
  rewrite <- (ren_idx_id t (fun y => y)) by reflexivity.
  eapply lc_at_ren_idx; [exact Hlc | intros y Hy; lia].
Qed.

Lemma lc_at_subst_lvl_par : forall q n rho,
  lc_at n q -> (forall x, lc_at 0 (rho x)) -> lc_at n (subst_lvl_par rho q).
Proof.
  refine (tm_ind_mut
    (fun q => forall n rho, lc_at n q -> (forall x, lc_at 0 (rho x)) -> lc_at n (subst_lvl_par rho q))
    (fun ts => forall n rho, lc_at_tele n ts -> (forall x, lc_at 0 (rho x)) -> lc_at_tele n (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold;
    rewrite ?subst_lvl_par_tele_length.
  - exact I.
  - destruct H1; split; eauto.
  - destruct H0; split; [eapply H; eauto | assumption].
  - apply lc_at_tconcat; [eapply H; eauto | eapply lc_at_mono; [apply H1 | lia]].
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H1 as [Hphi Hm]; repeat split; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; apply lc_at_mk_pi; simpl; rewrite ?subst_lvl_par_tele_length; [eapply H; eauto | simpl; split; eauto | simpl; eapply H2; eauto].
  - destruct H1; split; eauto.
  - destruct H1 as [Hphi [Hlc Hpf]]; repeat split; [eapply H; eauto | exact Hlc | exact Hpf].
Qed.

Lemma lvl_below_subst_lvl_par : forall q i j rho,
  lvl_below i q -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below j (subst_lvl_par rho q).
Proof.
  refine (tm_ind_mut
    (fun q => forall i j rho, lvl_below i q -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below j (subst_lvl_par rho q))
    (fun ts => forall i j rho, lvl_below_tele i ts -> (forall x, d_lt x i -> lvl_below j (rho x)) -> lvl_below_tele j (subst_lvl_par_tele rho ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold.
  - exact I.
  - destruct H1; split; eauto.
  - eapply H; eauto.
  - destruct H0; apply lvl_below_tconcat; eauto.
  - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
  - eapply H; eauto.
  - destruct H1 as [Hphi Hm]; repeat split; eauto.
  - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; apply lvl_below_mk_pi; [eapply H; eauto | simpl; split; eauto | eapply H2; eauto].
  - destruct H1; split; eauto.
  - destruct H1; split; [eapply H; eauto | assumption].
Qed.

Lemma lc_at_shift_forward : forall r t n, lc_at n t -> lc_at n (shift_lvl r t).
Proof.
  intros r.
  refine (tm_ind_mut
    (fun t => forall n, lc_at n t -> lc_at n (shift_lvl r t))
    (fun ts => forall n, lc_at_tele n ts -> lc_at_tele n (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; rewrite ?shift_lvl_tele_length;
    intuition auto.
Qed.

Lemma lc_at_shift_lvl : forall k n t,
  lc_at n t <-> lc_at n (shift_lvl k t).
Proof.
  intros k.
  intros n t; split; [apply lc_at_shift_forward | intros H; rewrite <- (shift_lvl_zero t); replace 0%Z with (k + (-k))%Z by lia; rewrite <- shift_lvl_add; apply lc_at_shift_forward, H].
Qed.

Lemma lvl_below_shift_forward : forall r i t, lvl_below i t -> lvl_below (d_shift i r) (shift_lvl r t).
Proof.
  intros r i.
  refine (tm_ind_mut
    (fun t => lvl_below i t -> lvl_below (d_shift i r) (shift_lvl r t))
    (fun ts => lvl_below_tele i ts -> lvl_below_tele (d_shift i r) (shift_lvl_tele r ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try tauto.
  destruct H0; split; [auto | apply d_lt_shift_iff; assumption].
Qed.

Lemma lvl_below_shift_lvl : forall k i t,
  lvl_below i t <-> lvl_below (d_shift i k) (shift_lvl k t).
Proof.
  intros k.
  intros i t; split; [apply lvl_below_shift_forward |].
  intros H; rewrite <- (shift_lvl_zero t), <- (d_shift_zero i).
  replace 0%Z with (k + (-k))%Z by lia; rewrite <- shift_lvl_add, <- d_shift_add.
  apply lvl_below_shift_forward, H.
Qed.

Lemma pfree_lvl_below : forall i t,
  pfree t -> lvl_below i t.
Proof.
  intros i.
  refine (tm_ind_mut
    (fun t => pfree t -> lvl_below i t)
    (fun ts => pfree_tele ts -> lvl_below_tele i ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try contradiction; try tauto.
Qed.

Lemma lvl_below_mono : forall t i1 i2,
  lvl_below i1 t -> d_le i1 i2 -> lvl_below i2 t.
Proof.
  refine (tm_ind_mut
      (fun t => forall i1 i2, lvl_below i1 t -> d_le i1 i2 -> lvl_below i2 t)
      (fun ts => forall i1 i2, lvl_below_tele i1 ts -> d_le i1 i2 -> lvl_below_tele i2 ts)
      _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
    - exact I.
    - destruct H1; split; eauto.
    - eapply H; eauto.
    - destruct H0; split; [eapply H; eauto | eapply d_lt_le_trans; eauto].
    - destruct H2 as [Hphi [Hm Hp]]; repeat split; eauto.
    - eapply H; eauto.
    - destruct H1; split; eauto.
    - destruct H3 as [Hphi [Ha [Hpsi Hb]]]; repeat split; eauto.
    - destruct H1; split; eauto.
    - destruct H1; split; [eapply H; eauto | assumption].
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
  | TLvl phi _        => go phi
  | TUOp phi _ u       => go phi /\ no_fvar_in_lc_seal i u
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - reflexivity.
  - destruct H1; rewrite H, H0 by assumption; reflexivity.
  - apply H; assumption.
  - destruct H0 as [Hphi Hneq]; rewrite H by exact Hphi; simpl.
    destruct (d_eqb x i) eqn:E; [apply d_eqb_spec in E; contradiction | reflexivity].
  - destruct H2 as [Hphi [Hm Hp]]; rewrite H, H0, H1 by assumption; reflexivity.
  - apply H; assumption.
  - destruct H1 as [Hphi Hm]; rewrite H, H0 by assumption; reflexivity.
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
  - destruct phi; [contradiction |].
    unfold mk_pi; destruct (close_at i (S (length psi + (length (t :: phi) + k))) b); try exact I; destruct phi0; exact I.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem no_fvar_in_lc_seal_tele_fold.
  - reflexivity.
  - destruct H1, H2, H3; f_equal; auto.
  - destruct H1 as [Hphi Hy].
    assert (Nat.ltb y (length phi + k) = true) as E by (apply Nat.ltb_lt; exact Hy).
    rewrite E; simpl; fold_all; rewrite close_at_tele_length, E; f_equal; auto.
  - destruct (d_eqb x i) eqn:E; simpl; fold_all; rewrite ?close_at_tele_length.
    + apply d_eqb_spec in E; subst x.
      rewrite Nat.ltb_irrefl, Nat.eqb_refl; simpl; rewrite app_nil_r; f_equal; auto.
    + f_equal; auto.
  - destruct H2 as [Hn1 [Hn2 Hn3]], H3 as [Hl1 [Hl2 Hl3]], H4 as [Hs1 [Hs2 Hs3]].
    rewrite close_at_tele_length; f_equal; auto.
  - f_equal; auto.
  - destruct H1 as [Hn1 Hn2], H2 as [Hl1 Hl2], H3 as [Hs1 Hs2].
    rewrite close_at_tele_length; f_equal; auto.
  - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]], H5 as [Hs1 [Hs2 [Hs3 Hs4]]].
    rewrite mk_pi_eq_TPi by (apply close_at_preserves_not_pure_pi; assumption).
    simpl; fold_all; rewrite !close_at_tele_length, H2 by assumption.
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
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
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
  - destruct H1 as [Hn1 Hn2], H2 as [Hl1 Hl2], H3 as [Hf1 Hf2].
    rewrite sub_idx_tele_length.
    replace (length phi + S k) with (S (length phi + k)) in * by lia.
    f_equal; auto.
  - destruct H3 as [Hn1 [Hn2 [Hn3 [Hn4 Hnp]]]], H4 as [Hl1 [Hl2 [Hl3 Hl4]]], H5 as [Hf1 [Hf2 [Hf3 Hf4]]].
    replace (length phi + S k) with (S (length phi + k)) in * by lia.
    replace (length psi + S (length phi + k)) with (S (length psi + (length phi + k))) in * by lia.
    rewrite mk_pi_eq_TPi by (apply open_fvar_preserves_not_pure_pi; exact Hnp).
    simpl; fold_all; rewrite !sub_idx_tele_length, H2 by assumption.
    rewrite mk_pi_eq_TPi by assumption; f_equal; auto.
  - destruct H1, H2, H3 as [Hf1 Hf2].
    rewrite (fvar_not_in_false i l Hf2); f_equal; auto.
  - destruct H1, H2, H3; f_equal; auto.
Qed.

Theorem close_open_id : forall i r,
  norm_pi r -> lc_at 1 r -> fvar_not_in i r ->
  close_at i 0 (open_at i r) = r.
Proof.
  intros i r Hn Hlc Hf; apply close_open_id_gen; assumption.
Qed.

(** Scope lemmas for parallel and single-coordinate operations. *)

Lemma peel1_iff m : peel1 m <> None <-> tm_len m > 0.
Proof.
  rewrite <- peel1_some_iff; destruct (peel1 m).
  - split; [eauto | discriminate].
  - split; [contradiction | intros [? E]; discriminate].
Qed.

Theorem subst_lvl_par_ext t rho tau :
  (forall x, rho x = tau x) -> subst_lvl_par rho t = subst_lvl_par tau t.
Proof.
  intros E; revert t.
  refine (tm_ind_mut
    (fun t => subst_lvl_par rho t = subst_lvl_par tau t)
    (fun ts => subst_lvl_par_tele rho ts = subst_lvl_par_tele tau ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl; fold_lem subst_lvl_par_tele_fold;
    try rewrite E; congruence.
Qed.

Lemma lvl_below_all_pfree t : (forall i, lvl_below i t) -> pfree t.
Proof.
  revert t; refine (tm_ind_mut
    (fun t => (forall i, lvl_below i t) -> pfree t)
    (fun ts => (forall i, lvl_below_tele i ts) -> pfree_tele ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - split; [apply H | apply H0]; intros i; specialize (H1 i); fold_all; apply H1.
  - apply H; intros i; specialize (H0 i); fold_all; exact H0.
  - exact (d_lt_irrefl x (proj2 (H0 x))).
  - repeat split; [apply H | apply H0 | apply H1]; intros i; specialize (H2 i); fold_all; apply H2.
  - apply H; intros i; specialize (H0 i); fold_all; exact H0.
  - repeat split; [apply H | apply H0]; intros i; specialize (H1 i); fold_all; apply H1.
  - repeat split; [apply H | apply H0 | apply H1 | apply H2]; intros i; specialize (H3 i); fold_all; apply H3.
  - split; [apply H | apply H0]; intros i; specialize (H1 i); fold_all; apply H1.
  - split; [apply H; intros i; specialize (H1 i); fold_all; apply H1 | exact (proj2 (H1 (mkD 0%Z)))].
Qed.

Lemma pfree_subst_idx t sigma :
  pfree t -> (forall y, pfree (sigma y)) -> pfree (subst_idx sigma t).
Proof.
  intros H E; apply lvl_below_all_pfree; intros i.
  apply lvl_below_subst_idx; auto using pfree_lvl_below.
Qed.

Lemma pfree_sub_idx p k q :
  pfree p -> pfree q -> pfree (sub_idx p k q).
Proof.
  intros; apply lvl_below_all_pfree; intros i.
  apply lvl_below_sub_idx; auto using pfree_lvl_below.
Qed.

Lemma subst_lvl_par_pfree_id t rho :
  norm_pi t -> pfree t -> subst_lvl_par rho t = t.
Proof.
  revert t; refine (tm_ind_mut
    (fun t => norm_pi t -> pfree t -> subst_lvl_par rho t = t)
    (fun ts => norm_pi_tele ts -> pfree_tele ts -> subst_lvl_par_tele rho ts = ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold;
    repeat match goal with A : _ /\ _ |- _ => destruct A end;
    try contradiction; try solve [f_equal; auto].
  rewrite H, H0, H1, H2 by assumption; apply mk_pi_eq_TPi; assumption.
Qed.

Lemma norm_pi_open_at i t : norm_pi t -> norm_pi (open_at i t).
Proof. intros; apply norm_pi_sub_idx; auto; exact I. Qed.

Lemma lc_at_open_at i n t : lc_at (S n) t -> lc_at n (open_at i t).
Proof. intros; apply lc_at_sub_idx; [lia | exact I | assumption]. Qed.

Lemma lvl_below_open_at i j t :
  d_lt i j -> lvl_below j t -> lvl_below j (open_at i t).
Proof. intros; apply lvl_below_sub_idx; simpl; auto. Qed.

Lemma norm_pi_close_at i k t : norm_pi t -> norm_pi (close_at i k t).
Proof.
  revert t k; refine (tm_ind_mut
    (fun t => forall k, norm_pi t -> norm_pi (close_at i k t))
    (fun ts => forall k, norm_pi_tele ts -> norm_pi_tele (close_at_tele i k ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H1; split; simpl; fold_all; auto.
  - destruct (y <? length phi + k); simpl; fold_all; auto.
  - destruct (d_eqb x i); simpl; fold_all; auto.
  - destruct H2 as [? [? ?]]; simpl; fold_all; auto.
  - auto.
  - destruct H1 as [? ?]; simpl; fold_all; auto.
  - destruct H3 as [? [? [? [? _]]]]; apply norm_pi_mk_pi; simpl; simpl; fold_all; auto.
  - destruct H1; destruct (fvar_in_b i l); [apply norm_pi_tconcat | simpl]; simpl; fold_all; auto.
  - destruct H1; simpl; fold_all; auto.
Qed.

Lemma lc_at_close_at i t k n :
  k <= n -> lc_at n t -> lc_at (S n) (close_at i k t).
Proof.
  revert t k n; refine (tm_ind_mut
    (fun t => forall k n, k <= n -> lc_at n t -> lc_at (S n) (close_at i k t))
    (fun ts => forall k n, k <= n -> lc_at_tele n ts -> lc_at_tele (S n) (close_at_tele i k ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H2; split; [auto | apply H0; [lia|assumption]].
  - destruct H1; destruct (y <? length phi + k); simpl; fold_all; rewrite close_at_tele_length;
      split; [auto | lia | auto | lia].
  - destruct (d_eqb x i); simpl; fold_all; [rewrite close_at_tele_length; split; [auto|lia] | auto].
  - destruct H3 as [? [? ?]]; rewrite close_at_tele_length, Nat.add_succ_r.
    repeat split; [auto | apply H0 | apply H1]; auto; lia.
  - auto.
  - destruct H2 as [? ?]; rewrite close_at_tele_length, Nat.add_succ_r.
    repeat split; [auto | apply H0]; auto; lia.
  - destruct H4 as [? [? [? ?]]]; apply lc_at_mk_pi; simpl;
      rewrite ?close_at_tele_length, ?Nat.add_succ_r.
    + auto.
    + split; [apply H0 | apply H1]; auto; lia.
    + apply H2; auto; lia.
  - destruct H2; destruct (fvar_in_b i l); [apply lc_at_tconcat; [auto|] | simpl; fold_all; auto].
    rewrite close_at_tele_length, Nat.add_succ_r.
    apply H0; [lia | eapply lc_at_mono; [eassumption|lia]].
  - destruct H2; auto.
Qed.

Lemma below_predecessor x i :
  d_lt x (d_shift i 1) -> d_eqb x i = false -> d_lt x i.
Proof.
  unfold d_lt, d_eqb; rewrite d_diff_shift_left, Z.eqb_neq; lia.
Qed.

Lemma lvl_below_fresh i t :
  lvl_below (d_shift i 1) t -> fvar_in_b i t = false -> lvl_below i t.
Proof.
  revert t; refine (tm_ind_mut
    (fun t => lvl_below (d_shift i 1) t -> fvar_in_b i t = false -> lvl_below i t)
    (fun ts => lvl_below_tele (d_shift i 1) ts -> fvar_in_b_tele i ts = false -> lvl_below_tele i ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all;
    repeat rewrite Bool.orb_false_iff in *; intuition eauto using below_predecessor.
Qed.

Lemma lvl_below_close_at i k t :
  lvl_below (d_shift i 1) t -> lvl_below i (close_at i k t).
Proof.
  revert t k; refine (tm_ind_mut
    (fun t => forall k, lvl_below (d_shift i 1) t -> lvl_below i (close_at i k t))
    (fun ts => forall k, lvl_below_tele (d_shift i 1) ts -> lvl_below_tele i (close_at_tele i k ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all.
  - exact I.
  - destruct H1; auto.
  - destruct (y <? length phi + k); simpl; fold_all; auto.
  - destruct H0; destruct (d_eqb x i) eqn:E; simpl; fold_all; auto using below_predecessor.
  - destruct H2 as [? [? ?]]; auto.
  - auto.
  - destruct H1 as [? ?]; auto.
  - destruct H3 as [? [? [? ?]]]; apply lvl_below_mk_pi; simpl; auto.
  - destruct H1; destruct (fvar_in_b i l) eqn:E.
    + apply lvl_below_tconcat; auto.
    + simpl; fold_all; auto using lvl_below_fresh.
  - destruct H1; auto.
Qed.

(** Contracting the innermost binder is natural in both environments. *)

Definition head_sub (p : tm) (y : nat) :=
  match y with 0 => p | S z => TBVar [] z end.

Lemma sub_idx_0 p b : sub_idx p 0 b = subst_idx (head_sub p) b.
Proof.
  rewrite sub_idx_eq_subst_idx; apply subst_idx_ext; intros [|y]; simpl.
  - apply lift_idx_zero.
  - unfold single_sub; simpl; rewrite Nat.sub_0_r; reflexivity.
Qed.

Lemma ren_idx_sub_idx0 xi p b :
  ren_idx xi (sub_idx p 0 b) = sub_idx (ren_idx xi p) 0 (ren_idx (up_ren xi) b).
Proof.
  rewrite !sub_idx_0, ren_subst_idx, subst_ren_idx.
  apply subst_idx_ext; intros [|y]; reflexivity.
Qed.

Lemma subst_idx_sub_idx0 sigma p b :
  (forall y, norm_pi (sigma y)) ->
  subst_idx sigma (sub_idx p 0 b) =
  sub_idx (subst_idx sigma p) 0 (subst_idx (up_sub sigma) b).
Proof.
  intros N; rewrite !sub_idx_0, !subst_subst_idx.
  apply subst_idx_ext; intros [|y]; simpl; rewrite ?tconcat_nil; [reflexivity|].
  rewrite subst_ren_idx; symmetry; apply subst_idx_id; [auto | reflexivity].
Qed.

Lemma subst_lvl_par_sub_idx0 rho p b :
  (forall x, norm_pi (rho x)) -> (forall x, lc_at 0 (rho x)) ->
  subst_lvl_par rho (sub_idx p 0 b) =
  sub_idx (subst_lvl_par rho p) 0 (subst_lvl_par rho b).
Proof.
  intros N C; rewrite !sub_idx_0, subst_lvl_par_subst_idx_comm by assumption.
  apply subst_idx_ext; intros [|y]; reflexivity.
Qed.

Lemma shift_lvl_eq_subst_lvl_par r t :
  norm_pi t ->
  shift_lvl r t = subst_lvl_par (fun x => TFVar [] (d_shift x r)) t.
Proof.
  revert t; set (rho := fun x => TFVar [] (d_shift x r)).
  refine (tm_ind_mut
    (fun t => norm_pi t -> shift_lvl r t = subst_lvl_par rho t)
    (fun ts => norm_pi_tele ts -> shift_lvl_tele r ts = subst_lvl_par_tele rho ts)
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; fold_lem subst_lvl_par_tele_fold;
    repeat match goal with A : _ /\ _ |- _ => destruct A end;
    try solve [f_equal; auto].
  - unfold rho; simpl; rewrite app_nil_r; f_equal; auto.
  - rewrite <- H, <- H0, <- H1, <- H2 by assumption.
    symmetry; apply mk_pi_eq_TPi.
    destruct b; simpl in *; try exact I; destruct phi0; [contradiction|exact I].
Qed.

Lemma lc_at_lift_lvl r x n t : lc_at n t -> lc_at n (lift_lvl r x t).
Proof.
  revert t n; refine (tm_ind_mut
    (fun t => forall n, lc_at n t -> lc_at n (lift_lvl r x t))
    (fun ts => forall n, lc_at_tele n ts -> lc_at_tele n (lift_lvl_tele r x ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all;
    rewrite ?lift_lvl_tele_length; try solve [intuition auto].
  destruct (d_ltb x0 x); simpl; fold_all; auto.
Qed.

Lemma norm_pi_lift_lvl r x t : norm_pi t -> norm_pi (lift_lvl r x t).
Proof.
  revert t; refine (tm_ind_mut
    (fun t => norm_pi t -> norm_pi (lift_lvl r x t))
    (fun ts => norm_pi_tele ts -> norm_pi_tele (lift_lvl_tele r x ts))
    _ _ _ _ _ _ _ _ _ _); intros; simpl in *; fold_all; try solve [tauto].
  - destruct (d_ltb x0 x); simpl; fold_all; auto.
  - destruct H3 as [? [? [? [? Hb]]]]; repeat split; auto.
    destruct b; simpl in *; try exact I.
    + destruct (d_ltb x0 x); exact I.
    + destruct phi0; [contradiction|exact I].
Qed.
