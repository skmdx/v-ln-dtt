From Stdlib Require Import ZArith Lia PeanoNat.

(** * Orthogonal 2-Axis Coordinate Space [D x N]
    - [D]: Ordered Z-torsor for outer free parameters (level axis).
      No privileged origin or coordinate multiplication is exposed in the
      torsor interface: only translation [d_shift], relative difference
      [d_diff], and the induced strict/non-strict orders [d_lt]/[d_le].
    - [nat]: Initial-object-equipped scope stack for local binders (index axis),
      with truncated subtraction [monus]. *)

Record OrderedZTorsor := {
  carrier : Type;
  translate : carrier -> Z -> carrier;
  difference : carrier -> carrier -> Z;
  translate_zero : forall i, translate i 0%Z = i;
  translate_add : forall i k l, translate (translate i k) l = translate i (k+l)%Z;
  difference_translate : forall i k, difference (translate i k) i = k;
  translate_difference : forall i j, translate i (difference j i) = j
}.

(** Concrete axiom-free realization of the ordered Z-torsor [D]. *)
Record D : Type := mkD { d_hidden_coord : Z }.

Definition d_shift (i : D) (k : Z) : D :=
  mkD (d_hidden_coord i + k)%Z.

Definition d_diff (j i : D) : Z :=
  (d_hidden_coord j - d_hidden_coord i)%Z.

Definition d_lt (x y : D) : Prop := (0 < d_diff y x)%Z.
Definition d_le (x y : D) : Prop := (0 <= d_diff y x)%Z.

Definition d_eqb (x y : D) : bool := Z.eqb (d_diff y x) 0%Z.
Definition d_ltb (x y : D) : bool := Z.ltb 0%Z (d_diff y x).
Definition d_leb (x y : D) : bool := Z.leb 0%Z (d_diff y x).

Definition d_max (x y : D) : D :=
  if d_leb x y then y else x.

Lemma d_shift_zero : forall i : D, d_shift i 0%Z = i.
Proof.
  intros [z]; unfold d_shift; simpl; f_equal; lia.
Qed.

Lemma d_shift_add : forall (i : D) (k1 k2 : Z),
  d_shift (d_shift i k1) k2 = d_shift i (k1 + k2)%Z.
Proof.
  intros [z] k1 k2; unfold d_shift; simpl; f_equal; lia.
Qed.

Lemma d_diff_shift : forall (i : D) (k : Z),
  d_diff (d_shift i k) i = k.
Proof.
  intros [z] k; unfold d_diff, d_shift; simpl; lia.
Qed.

Lemma d_shift_diff : forall i j : D,
  d_shift i (d_diff j i) = j.
Proof.
  intros [z1] [z2]; unfold d_shift, d_diff; simpl; f_equal; lia.
Qed.

Definition d_ordered_z_torsor : OrderedZTorsor :=
  Build_OrderedZTorsor D d_shift d_diff d_shift_zero d_shift_add
    d_diff_shift d_shift_diff.

(** All subsequent properties of [D] are derived purely from the 4 torsor laws. *)

Lemma d_shift_inj : forall (i : D) (k1 k2 : Z),
  d_shift i k1 = d_shift i k2 -> k1 = k2.
Proof.
  intros i k1 k2 H.
   rewrite <- (d_diff_shift i k1), <- (d_diff_shift i k2), H.
  reflexivity.
Qed.

Lemma d_diff_self : forall i : D, d_diff i i = 0%Z.
Proof.
  intros i.
  rewrite <- (d_shift_zero i) at 1.
  apply d_diff_shift.
Qed.

Lemma d_diff_trans : forall i j l : D,
  (d_diff l j + d_diff j i)%Z = d_diff l i.
Proof.
  intros i j l.
  apply (d_shift_inj i).
  rewrite Z.add_comm, <- d_shift_add, !d_shift_diff.
  reflexivity.
Qed.

Lemma d_diff_shift_both : forall (i j : D) (k : Z),
  d_diff (d_shift j k) (d_shift i k) = d_diff j i.
Proof.
  intros i j k.
  apply (d_shift_inj (d_shift i k)).
  rewrite d_shift_diff, !d_shift_add, Z.add_comm, <- d_shift_add, d_shift_diff.
  reflexivity.
Qed.

Lemma d_diff_shift_left : forall (i j : D) (k : Z),
  d_diff (d_shift j k) i = (d_diff j i + k)%Z.
Proof.
  intros i j k.
  apply (d_shift_inj i).
  rewrite d_shift_diff, <- d_shift_add, d_shift_diff.
  reflexivity.
Qed.

Lemma d_diff_shift_right : forall (i j : D) (k : Z),
  d_diff j (d_shift i k) = (d_diff j i - k)%Z.
Proof.
  intros i j k.
  apply (d_shift_inj (d_shift i k)).
  rewrite d_shift_diff, d_shift_add.
  replace (k + (d_diff j i - k))%Z with (d_diff j i) by lia.
  symmetry; apply d_shift_diff.
Qed.

Lemma d_eqb_spec : forall x y : D, d_eqb x y = true <-> x = y.
Proof.
  intros x y; unfold d_eqb; rewrite Z.eqb_eq; split; intros H.
  - rewrite <- (d_shift_diff x y), H, d_shift_zero; reflexivity.
  - subst y; apply d_diff_self.
Qed.

Lemma d_eq_dec : forall x y : D, {x = y} + {x <> y}.
Proof.
  intros x y.
  destruct (d_eqb x y) eqn:E.
  - left; apply d_eqb_spec; exact E.
  - right; intros H; apply d_eqb_spec in H; congruence.
Qed.

Lemma d_ltb_spec : forall x y : D, d_ltb x y = true <-> d_lt x y.
Proof.
  intros x y; unfold d_ltb, d_lt; apply Z.ltb_lt.
Qed.

Lemma d_leb_spec : forall x y : D, d_leb x y = true <-> d_le x y.
Proof.
  intros x y; unfold d_leb, d_le; apply Z.leb_le.
Qed.

Lemma d_le_refl : forall x : D, d_le x x.
Proof.
  intros x; unfold d_le; rewrite d_diff_self; lia.
Qed.

Lemma d_le_trans : forall x y z : D, d_le x y -> d_le y z -> d_le x z.
Proof.
  intros x y z Hxy Hyz; unfold d_le in *.
  rewrite <- (d_diff_trans x y z); lia.
Qed.

Lemma d_le_antisym : forall x y : D, d_le x y -> d_le y x -> x = y.
Proof.
  intros x y Hxy Hyx; unfold d_le in *.
  pose proof (d_diff_trans x y x) as Ht.
  rewrite d_diff_self in Ht.
  assert (d_diff y x = 0%Z) by lia.
  apply d_eqb_spec; unfold d_eqb; rewrite Z.eqb_eq; exact H.
Qed.

Lemma d_lt_le_incl : forall x y : D, d_lt x y -> d_le x y.
Proof.
  intros x y H; unfold d_lt, d_le in *; lia.
Qed.

Lemma d_lt_le_trans : forall x y z : D, d_lt x y -> d_le y z -> d_lt x z.
Proof.
  intros x y z Hxy Hyz; unfold d_lt, d_le in *.
  rewrite <- (d_diff_trans x y z); lia.
Qed.

Lemma d_le_lt_trans : forall x y z : D, d_le x y -> d_lt y z -> d_lt x z.
Proof.
  intros x y z Hxy Hyz; unfold d_lt, d_le in *.
  rewrite <- (d_diff_trans x y z); lia.
Qed.

Lemma d_lt_irrefl : forall x : D, ~ d_lt x x.
Proof.
  intros x H; unfold d_lt in H; rewrite d_diff_self in H; lia.
Qed.

Lemma d_lt_not_le : forall x y : D, d_lt x y -> ~ d_le y x.
Proof.
  intros x y Hlt Hle; unfold d_lt, d_le in *.
  pose proof (d_diff_trans x y x) as Ht; rewrite d_diff_self in Ht; lia.
Qed.

Lemma d_le_or_lt : forall x y : D, {d_le x y} + {d_lt y x}.
Proof.
  intros x y.
  destruct (d_leb x y) eqn:E.
  - left; apply d_leb_spec; exact E.
  - right; unfold d_leb in E; rewrite Z.leb_gt in E.
    unfold d_lt; pose proof (d_diff_trans x y x) as Ht.
    rewrite d_diff_self in Ht; lia.
Qed.

Lemma d_lt_shift_iff : forall (x y : D) (k : Z),
  d_lt (d_shift x k) (d_shift y k) <-> d_lt x y.
Proof.
  intros x y k; unfold d_lt; rewrite d_diff_shift_both; tauto.
Qed.

Lemma d_le_shift_iff : forall (x y : D) (k : Z),
  d_le (d_shift x k) (d_shift y k) <-> d_le x y.
Proof.
  intros x y k; unfold d_le; rewrite d_diff_shift_both; tauto.
Qed.

Lemma d_max_le_l : forall x y : D, d_le x (d_max x y).
Proof.
  intros x y; unfold d_max.
  destruct (d_leb x y) eqn:E.
  - apply d_leb_spec; exact E.
  - apply d_le_refl.
Qed.

Lemma d_max_le_r : forall x y : D, d_le y (d_max x y).
Proof.
  intros x y; unfold d_max.
  destruct (d_leb x y) eqn:E.
  - apply d_le_refl.
  - unfold d_leb in E; rewrite Z.leb_gt in E.
    unfold d_le; pose proof (d_diff_trans x y x) as Ht.
    rewrite d_diff_self in Ht; lia.
Qed.

(** Directedness of the orthogonal 2-axis poset [D x nat]. *)
Definition state_le (s1 s2 : D * nat) : Prop :=
  d_le (fst s1) (fst s2) /\ (snd s1 <= snd s2)%nat.

Lemma directed_D_N : forall s1 s2 : D * nat,
  exists u : D * nat, state_le s1 u /\ state_le s2 u.
Proof.
  intros [i1 n1] [i2 n2].
  exists (d_max i1 i2, Nat.max n1 n2).
  unfold state_le; simpl; split; split.
  - apply d_max_le_l.
  - apply Nat.le_max_l.
  - apply d_max_le_r.
  - apply Nat.le_max_r.
Qed.

(** ** Index-axis truncated subtraction (monus) and Galois connection *)

Definition monus (n m : nat) : nat := n - m.

Lemma monus_assoc : forall n j k : nat,
  monus (monus n j) k = monus n (j + k).
Proof.
  intros n j k; unfold monus; lia.
Qed.

Lemma monus_add_cancel : forall n k : nat,
  monus (n + k) k = n.
Proof.
  intros n k; unfold monus; lia.
Qed.

Lemma monus_galois : forall m n k : nat,
  monus m k <= n <-> m <= n + k.
Proof.
  intros m n k; unfold monus; lia.
Qed.

Lemma monus_zero_iff : forall n k : nat,
  k >= n -> monus n k = 0.
Proof.
  intros n k H; unfold monus; lia.
Qed.
