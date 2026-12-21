From Stdlib Require Import ZArith Lia PeanoNat.
From VLN Require Import Torsor.

(** * Covariant presheaves on the level and index axes

    All equality of maps is pointwise in the target setoid. In particular,
    transport along an order proof respects changes of that proof. Primitive
    projections make reindexing by identities and composites compute by eta. *)
Local Set Primitive Projections.

Record Preorder : Type := {
  po_car   : Type;
  po_le    : po_car -> po_car -> Prop;
  po_refl  : forall x, po_le x x;
  po_trans : forall x y z, po_le x y -> po_le y z -> po_le x z
}.

Record Psh (C : Preorder) : Type := {
  psh_ty         : po_car C -> Type;
  psh_eqv        : forall c, psh_ty c -> psh_ty c -> Prop;
  psh_eqv_refl   : forall c (x : psh_ty c), psh_eqv c x x;
  psh_eqv_sym    : forall c (x y : psh_ty c), psh_eqv c x y -> psh_eqv c y x;
  psh_eqv_trans  : forall c (x y z : psh_ty c),
                     psh_eqv c x y -> psh_eqv c y z -> psh_eqv c x z;
  psh_act        : forall c1 c2, po_le C c1 c2 -> psh_ty c1 -> psh_ty c2;
  psh_act_proper : forall c1 c2 (H1 H2 : po_le C c1 c2) x y,
                     psh_eqv c1 x y ->
                     psh_eqv c2 (psh_act c1 c2 H1 x) (psh_act c1 c2 H2 y);
  psh_act_id     : forall c (H : po_le C c c) x,
                     psh_eqv c (psh_act c c H x) x;
  psh_act_comp   : forall c1 c2 c3 (H12 : po_le C c1 c2) (H23 : po_le C c2 c3)
                          (H13 : po_le C c1 c3) x,
                     psh_eqv c3 (psh_act c2 c3 H23 (psh_act c1 c2 H12 x))
                                (psh_act c1 c3 H13 x)
}.

Arguments psh_ty {C} _ _.
Arguments psh_eqv {C} _ _ _ _.
Arguments psh_act {C} _ _ _ _ _.

Lemma psh_act_roundtrip {C : Preorder} (A : Psh C) (a b : po_car C)
  (h : po_le C a b) (k : po_le C b a) (x : psh_ty A a) :
  psh_eqv A a (psh_act A b a k (psh_act A a b h x)) x.
Proof.
  eapply psh_eqv_trans.
  - exact (psh_act_comp C A a b a h k (po_refl C a) x).
  - apply psh_act_id.
Qed.

Lemma psh_act_square {C : Preorder} (A : Psh C) (a b c d : po_car C)
  (ab : po_le C a b) (bd : po_le C b d) (ac : po_le C a c) (cd : po_le C c d) x :
  psh_eqv A d (psh_act A b d bd (psh_act A a b ab x))
              (psh_act A c d cd (psh_act A a c ac x)).
Proof.
  eapply psh_eqv_trans.
  - apply (psh_act_comp C A a b d ab bd (po_trans C a b d ab bd)).
  - apply psh_eqv_sym, psh_act_comp.
Qed.

Record NatTrans {C : Preorder} (A B : Psh C) : Type := {
  nt_map    : forall c, psh_ty A c -> psh_ty B c;
  nt_proper : forall c x y, psh_eqv A c x y -> psh_eqv B c (nt_map c x) (nt_map c y);
  nt_nat    : forall c1 c2 (H : po_le C c1 c2) x,
                psh_eqv B c2 (psh_act B c1 c2 H (nt_map c1 x))
                             (nt_map c2 (psh_act A c1 c2 H x))
}.

Arguments nt_map {C A B} _ _ _.

Definition nt_eqv {C : Preorder} {A B : Psh C} (f g : NatTrans A B) : Prop :=
  forall c (x : psh_ty A c), psh_eqv B c (nt_map f c x) (nt_map g c x).

Definition nt_id {C : Preorder} (A : Psh C) : NatTrans A A.
Proof.
  refine {| nt_map := fun c x => x |}.
  - intros c x y H; exact H.
  - intros c1 c2 H x; apply psh_eqv_refl.
Defined.

Definition nt_comp {C : Preorder} {A B E : Psh C}
  (g : NatTrans B E) (f : NatTrans A B) : NatTrans A E.
Proof.
  refine {| nt_map := fun c x => nt_map g c (nt_map f c x) |}.
  - intros c x y Hxy; apply nt_proper, nt_proper; exact Hxy.
  - intros c1 c2 H x.
    eapply psh_eqv_trans; [apply nt_nat | apply nt_proper, nt_nat].
Defined.

Record NatIso {C : Preorder} (A B : Psh C) : Type := {
  iso_to      : NatTrans A B;
  iso_from    : NatTrans B A;
  iso_to_from : nt_eqv (nt_comp iso_to iso_from) (nt_id B);
  iso_from_to : nt_eqv (nt_comp iso_from iso_to) (nt_id A)
}.

Definition nat_iso_refl {C : Preorder} (A : Psh C) : NatIso A A.
Proof.
  refine {| iso_to := nt_id A; iso_from := nt_id A |};
    intros c x; simpl; apply psh_eqv_refl.
Defined.

Definition nat_iso_sym {C : Preorder} {A B : Psh C} (I : NatIso A B) : NatIso B A :=
  {| iso_to := iso_from A B I;
     iso_from := iso_to A B I;
     iso_to_from := iso_from_to A B I;
     iso_from_to := iso_to_from A B I |}.

Definition nat_iso_trans {C : Preorder} {A B E : Psh C}
  (I1 : NatIso A B) (I2 : NatIso B E) : NatIso A E.
Proof.
  refine {|
    iso_to := nt_comp (iso_to B E I2) (iso_to A B I1);
    iso_from := nt_comp (iso_from A B I1) (iso_from B E I2)
  |}.
  - intros c z; simpl.
    eapply psh_eqv_trans; [apply nt_proper, (iso_to_from A B I1) | apply (iso_to_from B E I2)].
  - intros c x; simpl.
    eapply psh_eqv_trans; [apply nt_proper, (iso_from_to B E I2) | apply (iso_from_to A B I1)].
Defined.

(** A pointwise inverse of a natural map is automatically natural. *)
Definition nat_iso_of_inverse {C : Preorder} {A B : Psh C} (f : NatTrans A B)
  (g : forall c, psh_ty B c -> psh_ty A c)
  (proper : forall c x y, psh_eqv B c x y -> psh_eqv A c (g c x) (g c y))
  (fg : forall c y, psh_eqv B c (nt_map f c (g c y)) y)
  (gf : forall c x, psh_eqv A c (g c (nt_map f c x)) x) : NatIso A B.
Proof.
  refine (@Build_NatIso _ A B f (@Build_NatTrans _ B A g proper _) fg gf).
  intros c d h y.
  eapply psh_eqv_trans; [apply psh_eqv_sym, gf |].
  apply proper; eapply psh_eqv_trans; [apply psh_eqv_sym, nt_nat |].
  apply psh_act_proper, fg.
Defined.

Definition PshTerminal (C : Preorder) : Psh C.
Proof.
  refine {|
    psh_ty := fun _ => unit;
    psh_eqv := fun _ _ _ => True;
    psh_act := fun _ _ _ _ => tt
  |}; intros; exact I.
Defined.

Record PullbackCarrier {C : Preorder} {X Y Z : Psh C}
  (f : NatTrans X Z) (g : NatTrans Y Z) (c : po_car C) : Type := {
  pb_fst : psh_ty X c;
  pb_snd : psh_ty Y c;
  pb_coh : psh_eqv Z c (nt_map f c pb_fst) (nt_map g c pb_snd)
}.

Definition pullback_move {C : Preorder} {X Y Z : Psh C}
  {f : NatTrans X Z} {g : NatTrans Y Z} {c d : po_car C}
  (h : po_le C c d) (u : PullbackCarrier f g c) : PullbackCarrier f g d.
Proof.
  refine (@Build_PullbackCarrier C X Y Z f g d
    (psh_act X c d h (pb_fst f g c u)) (psh_act Y c d h (pb_snd f g c u)) _).
  eapply psh_eqv_trans; [apply psh_eqv_sym, nt_nat |].
  eapply psh_eqv_trans; [apply psh_act_proper, (pb_coh f g c u) | apply nt_nat].
Defined.

Definition PshPullback {C : Preorder} {X Y Z : Psh C}
  (f : NatTrans X Z) (g : NatTrans Y Z) : Psh C.
Proof.
  refine {|
    psh_ty := PullbackCarrier f g;
    psh_eqv := fun c u v =>
      psh_eqv X c (pb_fst f g c u) (pb_fst f g c v) /\
      psh_eqv Y c (pb_snd f g c u) (pb_snd f g c v);
    psh_act := fun c d h => pullback_move h
  |}.
  - intros c u; split; apply psh_eqv_refl.
  - intros c u v [H1 H2]; split; apply psh_eqv_sym; assumption.
  - intros c u v w [H1 H2] [H3 H4]; split; eapply psh_eqv_trans; eauto.
  - intros c1 c2 H1 H2 u v [Hu Hv]; simpl; split; apply psh_act_proper; assumption.
  - intros c H u; simpl; split; apply psh_act_id.
  - intros c1 c2 c3 H12 H23 H13 u; simpl; split; apply psh_act_comp.
Defined.

Definition pullback_pair {C : Preorder} {X Y Z W : Psh C}
  (f : NatTrans X Z) (g : NatTrans Y Z) (a : NatTrans W X) (b : NatTrans W Y)
  (H : nt_eqv (nt_comp f a) (nt_comp g b)) : NatTrans W (PshPullback f g).
Proof.
  refine (@Build_NatTrans _ W (PshPullback f g)
    (fun c x => @Build_PullbackCarrier C X Y Z f g c (nt_map a c x) (nt_map b c x) (H c x)) _ _).
  - intros c x y E; split; [exact (nt_proper _ _ a c x y E) | exact (nt_proper _ _ b c x y E)].
  - intros c d h x; split; [exact (nt_nat _ _ a c d h x) | exact (nt_nat _ _ b c d h x)].
Defined.

(** Transposition is a setoid isomorphism natural in both arguments.
    We give one naturality square in each direction. The inverse laws
    give the opposite squares, and determine the two actions on maps. *)
Record Adjunction {C1 C2 : Preorder}
  (F : Psh C1 -> Psh C2) (G : Psh C2 -> Psh C1) : Type := {
  adj_r_tr : forall A B, NatTrans (F A) B -> NatTrans A (G B);
  adj_l_tr : forall A B, NatTrans A (G B) -> NatTrans (F A) B;
  adj_rl_id : forall A B u, nt_eqv (adj_l_tr A B (adj_r_tr A B u)) u;
  adj_lr_id : forall A B v, nt_eqv (adj_r_tr A B (adj_l_tr A B v)) v;
  adj_r_proper : forall A B u v, nt_eqv u v -> nt_eqv (adj_r_tr A B u) (adj_r_tr A B v);
  adj_l_proper : forall A B u v, nt_eqv u v -> nt_eqv (adj_l_tr A B u) (adj_l_tr A B v);
  adj_fmap : forall {X A}, NatTrans X A -> NatTrans (F X) (F A);
  adj_gmap : forall {B Y}, NatTrans B Y -> NatTrans (G B) (G Y);
  adj_r_pre : forall X A B (h : NatTrans X A) u,
    nt_eqv (adj_r_tr X B (nt_comp u (adj_fmap h))) (nt_comp (adj_r_tr A B u) h);
  adj_l_post : forall A B Y (h : NatTrans B Y) v,
    nt_eqv (adj_l_tr A Y (nt_comp (adj_gmap h) v)) (nt_comp h (adj_l_tr A B v))
}.

(** ** Reindexing along monotone maps *)

Record MonotoneMap (C1 C2 : Preorder) : Type := {
  mm_fn   : po_car C1 -> po_car C2;
  mm_mono : forall c1 c2, po_le C1 c1 c2 -> po_le C2 (mm_fn c1) (mm_fn c2)
}.

Arguments mm_fn {C1 C2} _ _.
Arguments mm_mono {C1 C2} _ _ _ _.

Definition mm_id (C : Preorder) : MonotoneMap C C := {|
  mm_fn := fun c => c;
  mm_mono := fun _ _ H => H
|}.

Definition mm_comp {C1 C2 C3 : Preorder}
  (g : MonotoneMap C2 C3) (f : MonotoneMap C1 C2) : MonotoneMap C1 C3 := {|
  mm_fn := fun c => mm_fn g (mm_fn f c);
  mm_mono := fun c1 c2 H => mm_mono g _ _ (mm_mono f c1 c2 H)
|}.

Definition Precomp {C1 C2 : Preorder} (f : MonotoneMap C1 C2) (A : Psh C2) : Psh C1.
Proof.
  refine {|
    psh_ty := fun c => psh_ty A (mm_fn f c);
    psh_eqv := fun c => psh_eqv A (mm_fn f c);
    psh_act := fun c1 c2 H => psh_act A (mm_fn f c1) (mm_fn f c2) (mm_mono f c1 c2 H)
  |}.
  - intros c x; apply psh_eqv_refl.
  - intros c x y; apply psh_eqv_sym.
  - intros c x y z; apply psh_eqv_trans.
  - intros c1 c2 H1 H2 x y; apply psh_act_proper.
  - intros c H x; apply psh_act_id.
  - intros c1 c2 c3 H12 H23 H13 x; apply psh_act_comp.
Defined.

Definition Precomp_nt {C1 C2 : Preorder} (f : MonotoneMap C1 C2)
  {A B : Psh C2} (alpha : NatTrans A B) : NatTrans (Precomp f A) (Precomp f B).
Proof.
  refine (@Build_NatTrans C1 (Precomp f A) (Precomp f B)
    (fun c x => nt_map alpha (mm_fn f c) x) _ _).
  - intros c x y; simpl; apply (nt_proper A B alpha (mm_fn f c)).
  - intros c1 c2 H x; simpl; apply (nt_nat A B alpha _ _ (mm_mono f c1 c2 H)).
Defined.

Definition Precomp_iso_map {C1 C2 : Preorder} (f : MonotoneMap C1 C2)
  {A B : Psh C2} (I : NatIso A B) : NatIso (Precomp f A) (Precomp f B).
Proof.
  refine {|
    iso_to := Precomp_nt f (iso_to A B I);
    iso_from := Precomp_nt f (iso_from A B I)
  |}.
  - intros c y; simpl; apply (iso_to_from A B I (mm_fn f c) y).
  - intros c x; simpl; apply (iso_from_to A B I (mm_fn f c) x).
Defined.

(** Covariance turns pointwise order into a natural transformation. *)
Definition Precomp_le_nt {C1 C2 : Preorder} (f g : MonotoneMap C1 C2)
  (Hle : forall c, po_le C2 (mm_fn f c) (mm_fn g c))
  (A : Psh C2) : NatTrans (Precomp f A) (Precomp g A).
Proof.
  refine (@Build_NatTrans C1 (Precomp f A) (Precomp g A)
    (fun c x => psh_act A (mm_fn f c) (mm_fn g c) (Hle c) x) _ _).
  - intros c x y; simpl; apply (psh_act_proper C2 A).
  - intros c1 c2 H x; apply (psh_act_square A (mm_fn f c1) (mm_fn g c1)
      (mm_fn f c2) (mm_fn g c2)).
Defined.

(** Mutual order suffices even on a non-antisymmetric base. *)
Theorem Precomp_bimonotone_iso : forall {C1 C2 : Preorder}
  (f g : MonotoneMap C1 C2)
  (Hfg : forall c, po_le C2 (mm_fn f c) (mm_fn g c))
  (Hgf : forall c, po_le C2 (mm_fn g c) (mm_fn f c))
  (A : Psh C2),
  NatIso (Precomp f A) (Precomp g A).
Proof.
  intros C1 C2 f g Hfg Hgf A.
  refine {|
    iso_to := Precomp_le_nt f g Hfg A;
    iso_from := Precomp_le_nt g f Hgf A
  |}.
  - intros c y; apply (psh_act_roundtrip A).
  - intros c x; apply (psh_act_roundtrip A).
Defined.

Corollary Precomp_ext_iso : forall {C1 C2 : Preorder}
  (f g : MonotoneMap C1 C2)
  (Heq : forall c, mm_fn f c = mm_fn g c)
  (A : Psh C2),
  NatIso (Precomp f A) (Precomp g A).
Proof.
  intros C1 C2 f g Heq A.
  apply Precomp_bimonotone_iso; intros c; rewrite Heq; apply po_refl.
Defined.

Definition Precomp_id_iso {C : Preorder} (A : Psh C) :
  NatIso (Precomp (mm_id C) A) A := nat_iso_refl A.

Definition Precomp_comp_iso {C1 C2 C3 : Preorder}
  (g : MonotoneMap C2 C3) (f : MonotoneMap C1 C2) (A : Psh C3) :
  NatIso (Precomp (mm_comp g f) A) (Precomp f (Precomp g A)) :=
  nat_iso_refl (Precomp (mm_comp g f) A).

Corollary Precomp_comm_iso : forall {C : Preorder}
  (f g : MonotoneMap C C)
  (Hcomm : forall c, mm_fn f (mm_fn g c) = mm_fn g (mm_fn f c))
  (A : Psh C),
  NatIso (Precomp g (Precomp f A)) (Precomp f (Precomp g A)).
Proof.
  intros C f g Hcomm A.
  exact (Precomp_ext_iso (mm_comp f g) (mm_comp g f) Hcomm A).
Defined.

(** A Galois connection [l -| r] lifts to [Precomp r -| Precomp l]. *)
Record GaloisConnection {C1 C2 : Preorder}
  (l : MonotoneMap C1 C2) (r : MonotoneMap C2 C1) : Type := {
  gc_iff : forall c1 c2, po_le C2 (mm_fn l c1) c2 <-> po_le C1 c1 (mm_fn r c2)
}.

Theorem Precomp_galois_adj {C1 C2 : Preorder}
  (l : MonotoneMap C1 C2) (r : MonotoneMap C2 C1) (gc : GaloisConnection l r) :
  Adjunction (Precomp r) (Precomp l).
Proof.
  pose (eta := fun a => proj1 (gc_iff l r gc a _) (po_refl C2 (mm_fn l a))).
  pose (eps := fun b => proj2 (gc_iff l r gc _ b) (po_refl C1 (mm_fn r b))).
  refine (@Build_Adjunction C1 C2 (Precomp r) (Precomp l)
    (fun A B u => nt_comp (Precomp_nt l u)
      (Precomp_le_nt (mm_id C1) (mm_comp r l) eta A))
    (fun A B v => nt_comp
      (Precomp_le_nt (mm_comp l r) (mm_id C2) eps B) (Precomp_nt r v))
    _ _ _ _ (@Precomp_nt _ _ r) (@Precomp_nt _ _ l) _ _).
  - intros A B u b y.
    eapply (psh_eqv_trans C2 B); [apply (nt_nat _ _ u _ _ (eps b)) |].
    apply (nt_proper _ _ u b), (psh_act_roundtrip A).
  - intros A B v a x.
    eapply (psh_eqv_trans C2 B).
    + apply (psh_act_proper C2 B _ _ (eps _) (eps _)), psh_eqv_sym, (nt_nat _ _ v _ _ (eta a)).
    + apply (psh_act_roundtrip B).
  - intros A B u v H a x; apply (H (mm_fn l a)).
  - intros A B u v H b y; apply (psh_act_proper C2 B), (H (mm_fn r b)).
  - intros X A B h u a x; apply (nt_proper _ _ u (mm_fn l a)).
    apply (psh_eqv_sym C1 A), (nt_nat _ _ h).
  - intros A B Y h v b y; apply (nt_nat _ _ h).
Defined.

(** ** The four modes and their base maps *)

Definition UnitPreorder : Preorder := {|
  po_car := unit;
  po_le := fun _ _ => True;
  po_refl := fun _ => I;
  po_trans := fun _ _ _ _ _ => I
|}.

Definition DPreorder : Preorder := {|
  po_car := D;
  po_le := d_le;
  po_refl := d_le_refl;
  po_trans := d_le_trans
|}.

Definition NatPreorder : Preorder := {|
  po_car := nat;
  po_le := le;
  po_refl := Nat.le_refl;
  po_trans := Nat.le_trans
|}.

Definition dn_le := state_le.

Lemma dn_le_refl : forall s, dn_le s s.
Proof.
  intros [i n]; split; [apply d_le_refl | apply Nat.le_refl].
Qed.

Lemma dn_le_trans : forall s1 s2 s3, dn_le s1 s2 -> dn_le s2 s3 -> dn_le s1 s3.
Proof.
  intros [i1 n1] [i2 n2] [i3 n3] [Hd1 Hn1] [Hd2 Hn2]; split;
    [eapply d_le_trans; eauto | eapply Nat.le_trans; eauto].
Qed.

Definition DNPreorder : Preorder := {|
  po_car := D * nat;
  po_le := dn_le;
  po_refl := dn_le_refl;
  po_trans := dn_le_trans
|}.

Definition ModeG := Psh UnitPreorder.
Definition ModeL := Psh DPreorder.
Definition ModeB := Psh NatPreorder.
Definition ModeM := Psh DNPreorder.

Definition mm_fst_DN :=
  @Build_MonotoneMap DNPreorder DPreorder fst (fun _ _ '(conj h _) => h).

Definition mm_zero_DN :=
  @Build_MonotoneMap DPreorder DNPreorder (fun i => (i, 0))
    (fun _ _ Hd => conj Hd (Nat.le_refl 0)).

Definition mm_snd_DN :=
  @Build_MonotoneMap DNPreorder NatPreorder snd (fun _ _ '(conj _ p) => p).

Definition mm_unit_L :=
  @Build_MonotoneMap DPreorder UnitPreorder (fun _ => tt) (fun _ _ _ => I).

Definition mm_sh_lvl (k : Z) :=
  @Build_MonotoneMap DNPreorder DNPreorder (fun s => (d_shift (fst s) k, snd s))
    (fun s t '(conj h p) => conj (proj2 (d_le_shift_iff _ _ k) h) p).

Definition NatMap := MonotoneMap NatPreorder NatPreorder.

Definition mm_lift_idx (g : NatMap) :=
  @Build_MonotoneMap DNPreorder DNPreorder (fun s => (fst s, mm_fn g (snd s)))
    (fun s t H => conj (mm_mono mm_fst_DN s t H)
      (mm_mono g _ _ (mm_mono mm_snd_DN s t H))).

Definition add_idx (m : nat) :=
  @Build_MonotoneMap NatPreorder NatPreorder (fun n => n + m)
    (fun n p => proj1 (Nat.add_le_mono_r n p m)).

Definition monus_idx (m : nat) :=
  @Build_MonotoneMap NatPreorder NatPreorder (fun n => monus n m)
    (fun n p => Nat.sub_le_mono_r n p m).

Definition zero_idx :=
  @Build_MonotoneMap NatPreorder NatPreorder (fun _ => 0) (fun _ _ _ => Nat.le_refl 0).

Definition open_idx :=
  @Build_MonotoneMap NatPreorder NatPreorder (Nat.max 1)
    (fun n p => Nat.max_le_compat_l n p 1).

Definition mm_next_idx m := mm_lift_idx (add_idx m).
Definition mm_fresh_idx m := mm_lift_idx (monus_idx m).
Definition mm_box_idx := mm_comp mm_zero_DN mm_fst_DN.
Definition mm_open_idx1 := mm_lift_idx open_idx.

(** ** The index adjunctions and the two level limits *)

Definition Delta_idx_LM : ModeL -> ModeM := Precomp mm_fst_DN.
Definition Glob_idx_ML  : ModeM -> ModeL := Precomp mm_zero_DN.
Definition Delta_lvl_BM : ModeB -> ModeM := Precomp mm_snd_DN.

(** The right extension from depth zero is terminal at every positive depth. *)
Definition closed_slice (L : ModeL) (n : nat) : ModeL :=
  match n with 0 => L | S _ => PshTerminal DPreorder end.

Definition closed_act (L : ModeL) (i j : D) (h : d_le i j)
  (n m : nat) (p : n <= m) :
  psh_ty (closed_slice L n) i -> psh_ty (closed_slice L m) j.
Proof.
  destruct m as [|m].
  - destruct n as [|n].
    + exact (psh_act L i j h).
    + exact (False_rect _ (Nat.nle_succ_0 n p)).
  - exact (fun _ => tt).
Defined.

Definition Codisc_idx_LM (L : ModeL) : ModeM.
Proof.
  refine (@Build_Psh DNPreorder
    (fun s => psh_ty (closed_slice L (snd s)) (fst s))
    (fun s => psh_eqv (closed_slice L (snd s)) (fst s))
    _ _ _
    (fun s t H => closed_act L _ _ (mm_mono mm_fst_DN s t H)
      _ _ (mm_mono mm_snd_DN s t H)) _ _ _).
  - intros; apply psh_eqv_refl.
  - intros; apply psh_eqv_sym; assumption.
  - intros; eapply psh_eqv_trans; eassumption.
  - intros [i n] [j [|m]] [h p] [k q] x y E; [|exact I].
    destruct n; [apply (psh_act_proper _ L); exact E | inversion p].
  - intros [i [|n]] H x; [apply (psh_act_id _ L) | exact I].
  - intros [i n] [j m] [k [|r]] [h p] [l q] H x; [|exact I].
    destruct m; [destruct n | inversion q]; [apply (psh_act_comp _ L) | inversion p].
Defined.

(** Directed colimit [Colim_idx_ML] along [(N, <=)]. *)
Record ColimIdxCarrier (A : ModeM) (i : D) : Type := {
  colim_stage : nat;
  colim_val   : psh_ty A (i, colim_stage)
}.

Definition colim_at {A : ModeM} {i : D} (u : ColimIdxCarrier A i)
  (k : nat) (p : colim_stage A i u <= k) :=
  psh_act A (i, colim_stage A i u) (i, k) (conj (d_le_refl i) p) (colim_val A i u).

Definition colim_idx_eqv (A : ModeM) (i : D) (u v : ColimIdxCarrier A i) : Prop :=
  exists k p q, psh_eqv A (i, k) (colim_at u k p) (colim_at v k q).

Lemma colim_later {A : ModeM} {i : D} (u v : ColimIdxCarrier A i)
  (k l : nat) (h : k <= l) p q r s :
  psh_eqv A (i, k) (colim_at u k p) (colim_at v k q) ->
  psh_eqv A (i, l) (colim_at u l r) (colim_at v l s).
Proof.
  intro E; unfold colim_at in *.
  eapply psh_eqv_trans.
  - apply psh_eqv_sym, (psh_act_comp _ A (i, colim_stage A i u) (i, k) (i, l)
      (conj (d_le_refl i) p) (conj (d_le_refl i) h)).
  - eapply psh_eqv_trans; [apply (psh_act_proper _ A (i, k) (i, l) _ (conj (d_le_refl i) h)), E |].
    apply psh_act_comp.
Qed.

Definition colim_move {A : ModeM} {i j : D} (h : d_le i j)
  (u : ColimIdxCarrier A i) : ColimIdxCarrier A j :=
  Build_ColimIdxCarrier A j (colim_stage A i u)
    (psh_act A (i, colim_stage A i u) (j, colim_stage A i u)
      (conj h (Nat.le_refl _)) (colim_val A i u)).

Lemma colim_at_move {A : ModeM} {i j : D} (h : d_le i j)
  (u : ColimIdxCarrier A i) k p :
  psh_eqv A (j, k) (colim_at (colim_move h u) k p)
    (psh_act A (i, k) (j, k) (conj h (Nat.le_refl k)) (colim_at u k p)).
Proof. apply (psh_act_square A (i, _) (j, _) (i, k) (j, k)). Qed.

Definition Colim_idx_ML (A : ModeM) : ModeL.
Proof.
  refine (@Build_Psh DPreorder (ColimIdxCarrier A) (colim_idx_eqv A) _ _ _
    (fun i j h => colim_move h) _ _ _).
  - intros i [n x]; exists n, (Nat.le_refl n), (Nat.le_refl n); apply psh_eqv_refl.
  - intros i u v [k [p [q E]]]; exists k, q, p; apply psh_eqv_sym, E.
  - intros i u v w [k [p [q E]]] [l [r [s F]]].
    pose (h := Nat.le_max_l k l); pose (j := Nat.le_max_r k l).
    exists (Nat.max k l), (Nat.le_trans _ _ _ p h), (Nat.le_trans _ _ _ s j).
    eapply psh_eqv_trans.
    + apply (colim_later u v k _ h p q _ (Nat.le_trans _ _ _ q h)), E.
    + apply (colim_later v w l _ j r s), F.
  - intros i j h h' u v [k [p [q E]]]; exists k, p, q.
    eapply psh_eqv_trans; [apply (colim_at_move h u) |].
    eapply psh_eqv_trans; [|apply psh_eqv_sym, (colim_at_move h' v)].
    apply psh_act_proper, E.
  - intros i h [n x]; exists n, (Nat.le_refl n), (Nat.le_refl n).
    apply (psh_act_proper _ A), (psh_act_id _ A).
  - intros i j k h l p [n x]; exists n, (Nat.le_refl n), (Nat.le_refl n).
    apply (psh_act_proper _ A), (psh_act_comp _ A).
Defined.

(** Both level limits are sets of compatible sections. The action on
    sections is also used to move between slices of the product. *)
Record Sections {C : Preorder} (L : Psh C) : Type := {
  sec : forall i, psh_ty L i;
  sec_coh : forall i j h, psh_eqv L j (psh_act L i j h (sec i)) (sec j)
}.
Arguments sec {C L} _ _.
Arguments sec_coh {C L} _ _ _ _.

Definition map_sections {C : Preorder} {L K : Psh C}
  (f : NatTrans L K) (s : Sections L) : Sections K.
Proof.
  refine {| sec := fun i => nt_map f i (sec s i) |}.
  intros i j h; eapply psh_eqv_trans; [apply nt_nat | apply nt_proper, sec_coh].
Defined.

Definition mm_slice (n : nat) :=
  @Build_MonotoneMap DPreorder DNPreorder (fun i => (i, n))
    (fun _ _ h => conj h (Nat.le_refl n)).

Definition Glob_lvl_MB (A : ModeM) : ModeB.
Proof.
  refine (@Build_Psh NatPreorder
    (fun n => Sections (Precomp (mm_slice n) A))
    (fun n s t => forall i, psh_eqv A (i, n) (sec s i) (sec t i))
    _ _ _
    (fun n m h => map_sections (Precomp_le_nt (mm_slice n) (mm_slice m)
      (fun i => conj (d_le_refl i) h) A)) _ _ _).
  - intros n s i; apply psh_eqv_refl.
  - intros n s t E i; apply psh_eqv_sym, E.
  - intros n s t u E F i; eapply psh_eqv_trans; [apply E | apply F].
  - intros n m h k s t E i; apply (psh_act_proper _ A), E.
  - intros n h s i; apply (psh_act_id _ A).
  - intros n m l h k p s i; apply (psh_act_comp _ A (i,n) (i,m) (i,l)).
Defined.

Definition Delta_GL : ModeG -> ModeL := Precomp mm_unit_L.

Definition Glob_LG (L : ModeL) : ModeG.
Proof.
  refine (@Build_Psh UnitPreorder (fun _ => Sections L)
    (fun _ s t => forall i, psh_eqv L i (sec s i) (sec t i))
    _ _ _ (fun _ _ _ s => s) _ _ _).
  - intros u s i; apply psh_eqv_refl.
  - intros u s t E i; apply psh_eqv_sym, E.
  - intros u s t v E F i; eapply psh_eqv_trans; [apply E | apply F].
  - intros u v h k s t E; exact E.
  - intros u h s i; apply psh_eqv_refl.
  - intros u v w h k p s i; apply psh_eqv_refl.
Defined.

(** Cross-mode adjunction proofs *)

Definition colim_unit (A : ModeM) : NatTrans A (Delta_idx_LM (Colim_idx_ML A)).
Proof.
  refine (@Build_NatTrans _ A (Delta_idx_LM (Colim_idx_ML A))
    (fun s => match s as t return psh_ty A t -> ColimIdxCarrier A (fst t) with
              | (i,n) => Build_ColimIdxCarrier A i n end) _ _).
  - intros [i n] x y E; exists n, (Nat.le_refl n), (Nat.le_refl n).
    apply (psh_act_proper _ A), E.
  - intros [i n] [j m] [h p] x; exists m, p, (Nat.le_refl m).
    eapply psh_eqv_trans.
    + apply (psh_act_comp _ A (i,n) (j,n) (j,m) _ _ (conj h p)).
    + apply psh_eqv_sym, (psh_act_id _ A).
Defined.

Lemma colim_stage_eq {A : ModeM} {L : ModeL} (g : NatTrans A (Delta_idx_LM L))
  (i : D) (u : ColimIdxCarrier A i) k p :
  psh_eqv L i (nt_map g (i, colim_stage A i u) (colim_val A i u))
              (nt_map g (i,k) (colim_at u k p)).
Proof.
  eapply psh_eqv_trans; [apply psh_eqv_sym, (psh_act_id _ L i (d_le_refl i)) |].
  exact (nt_nat _ _ g (i, colim_stage A i u) (i,k) (conj (d_le_refl i) p) (colim_val A i u)).
Qed.

Definition colim_desc {A : ModeM} {L : ModeL} (g : NatTrans A (Delta_idx_LM L)) :
  NatTrans (Colim_idx_ML A) L.
Proof.
  refine (@Build_NatTrans _ (Colim_idx_ML A) L
    (fun i u => nt_map g (i, colim_stage A i u) (colim_val A i u)) _ _).
  - intros i u v [k [p [q E]]].
    eapply psh_eqv_trans; [apply (colim_stage_eq g i u k p) |].
    eapply psh_eqv_trans; [|apply psh_eqv_sym, (colim_stage_eq g i v k q)].
    apply (nt_proper _ _ g (i,k)), E.
  - intros i j h [n x]; exact (nt_nat _ _ g (i,n) (j,n) (conj h (Nat.le_refl n)) x).
Defined.

Theorem adj_colim_delta_idx : Adjunction Colim_idx_ML Delta_idx_LM.
Proof.
  refine (@Build_Adjunction _ _ Colim_idx_ML Delta_idx_LM
    (fun A L f => nt_comp (Precomp_nt mm_fst_DN f) (colim_unit A))
    (fun A L => @colim_desc A L)
    _ _ _ _
    (fun X A h => colim_desc (nt_comp (colim_unit A) h))
    (@Precomp_nt _ _ mm_fst_DN) _ _).
  - intros A L f i [n x]; apply (psh_eqv_refl _ L).
  - intros A L g [i n] x; apply (psh_eqv_refl _ L).
  - intros A L f g E [i n] x; apply (E i).
  - intros A L f g E i [n x]; apply (E (i,n)).
  - intros X A L h f [i n] x; apply (psh_eqv_refl _ L).
  - intros A L K h g i [n x]; apply (psh_eqv_refl _ K).
Defined.

Theorem adj_delta_glob_idx : Adjunction Delta_idx_LM Glob_idx_ML.
Proof.
  apply Precomp_galois_adj; constructor; intros i [j n]; split.
  - exact (@proj1 (d_le i j) (0 <= n)).
  - intro h; exact (conj h (Nat.le_0_l n)).
Defined.

Definition codisc_lift {A : ModeM} {L : ModeL} (f : NatTrans (Glob_idx_ML A) L) :
  NatTrans A (Codisc_idx_LM L).
Proof.
  refine (@Build_NatTrans _ A (Codisc_idx_LM L)
    (fun s => match s as t return psh_ty A t -> psh_ty (Codisc_idx_LM L) t with
              | (i,0) => nt_map f i
              | (_,S _) => fun _ => tt
              end) _ _).
  - intros [i [|n]] x y H; [exact (nt_proper _ _ f i x y H) | exact I].
  - intros [i n] [j [|m]] [h p] x; [|exact I].
    destruct n; [|inversion p].
    eapply psh_eqv_trans; [apply (nt_nat _ _ f i j h) |].
    apply (nt_proper _ _ f j), (psh_act_proper _ A), psh_eqv_refl.
Defined.

Definition codisc_lower {A : ModeM} {L : ModeL} (g : NatTrans A (Codisc_idx_LM L)) :
  NatTrans (Glob_idx_ML A) L :=
  @Build_NatTrans _ (Glob_idx_ML A) L
    (fun i => nt_map g (i,0)) (fun i => nt_proper _ _ g (i,0))
    (fun i j h => nt_nat _ _ g (i,0) (j,0) (conj h (Nat.le_refl 0))).

Theorem adj_glob_codisc_idx : Adjunction Glob_idx_ML Codisc_idx_LM.
Proof.
  refine (@Build_Adjunction _ _ Glob_idx_ML Codisc_idx_LM
    (fun A L => @codisc_lift A L) (fun A L => @codisc_lower A L)
    _ _ _ _ (@Precomp_nt _ _ mm_zero_DN)
    (fun L K h => codisc_lift (nt_comp h (codisc_lower (nt_id (Codisc_idx_LM L))))) _ _).
  - intros A L f i x; apply (psh_eqv_refl _ L).
  - intros A L g [i [|n]] x; [apply (psh_eqv_refl _ L) | exact I].
  - intros A L f g E [i [|n]] x; [apply (E i) | exact I].
  - intros A L f g E i x; apply (E (i,0)).
  - intros X A L h f [i [|n]] x; [apply (psh_eqv_refl _ L) | exact I].
  - intros A L K h g i x; apply (psh_eqv_refl _ K).
Defined.

(** Evaluation and currying for the two level limits. *)
Definition Box_lvl (A : ModeM) : ModeM := Delta_lvl_BM (Glob_lvl_MB A).

Definition counit_box_lvl (A : ModeM) : NatTrans (Box_lvl A) A.
Proof.
  refine (@Build_NatTrans _ (Box_lvl A) A
    (fun s => match s as t return psh_ty (Box_lvl A) t -> psh_ty A t with
              | (i,n) => fun u => sec u i end) _ _).
  - intros [i n] u v E; exact (E i).
  - intros [i n] [j m] [h p] u.
    eapply psh_eqv_trans.
    + apply psh_eqv_sym, (psh_act_comp _ A (i,n) (j,n) (j,m)
        (conj h (Nat.le_refl n)) (conj (d_le_refl j) p)).
    + apply (psh_act_proper _ A), (sec_coh u i j h).
Defined.

Definition lvl_curry {B : ModeB} {A : ModeM} (f : NatTrans (Delta_lvl_BM B) A) :
  NatTrans B (Glob_lvl_MB A).
Proof.
  unshelve refine (@Build_NatTrans _ B (Glob_lvl_MB A)
    (fun n x => @Build_Sections _ (Precomp (mm_slice n) A)
      (fun i => nt_map f (i,n) x) _) _ _).
  - intros i j h.
    eapply (psh_eqv_trans _ A (j,n)).
    + apply (nt_nat _ _ f (i,n) (j,n) (conj h (Nat.le_refl n))).
    + apply (nt_proper _ _ f (j,n)), (psh_act_id _ B).
  - intros n x y E i; exact (nt_proper _ _ f (i,n) x y E).
  - intros n m p x i; exact (nt_nat _ _ f (i,n) (i,m) (conj (d_le_refl i) p) x).
Defined.

Theorem adj_delta_glob_lvl : Adjunction Delta_lvl_BM Glob_lvl_MB.
Proof.
  refine (@Build_Adjunction _ _ Delta_lvl_BM Glob_lvl_MB
    (fun B A => @lvl_curry B A)
    (fun B A g => nt_comp (counit_box_lvl A) (Precomp_nt mm_snd_DN g))
    _ _ _ _ (@Precomp_nt _ _ mm_snd_DN)
    (fun A Y h => lvl_curry (nt_comp h (counit_box_lvl A))) _ _).
  - intros B A f [i n] x; apply psh_eqv_refl.
  - intros B A g n x i; apply psh_eqv_refl.
  - intros B A f g E n x i; exact (E (i,n) x).
  - intros B A f g E [i n] x; exact (E n x i).
  - intros X B A h f n x i; apply psh_eqv_refl.
  - intros B A Y h g [i n] x; apply psh_eqv_refl.
Defined.

Definition global_eval (L : ModeL) : NatTrans (Delta_GL (Glob_LG L)) L :=
  @Build_NatTrans _ (Delta_GL (Glob_LG L)) L (fun i s => sec s i)
    (fun i s t E => E i) (fun i j h s => sec_coh s i j h).

Definition global_curry {X : ModeG} {L : ModeL} (f : NatTrans (Delta_GL X) L) :
  NatTrans X (Glob_LG L).
Proof.
  unshelve refine (@Build_NatTrans _ X (Glob_LG L)
    (fun u => match u as t return psh_ty X t -> Sections L with
              | tt => fun x => @Build_Sections _ L (fun i => nt_map f i x) _
              end) _ _).
  - intros i j h; eapply psh_eqv_trans; [apply (nt_nat _ _ f i j h) |].
    apply (nt_proper _ _ f j), (psh_act_id _ X).
  - intros [] x y E i; exact (nt_proper _ _ f i x y E).
  - intros [] [] h x i; apply psh_eqv_sym, (nt_proper _ _ f i), (psh_act_id _ X).
Defined.

Theorem adj_delta_glob_GL : Adjunction Delta_GL Glob_LG.
Proof.
  refine (@Build_Adjunction _ _ Delta_GL Glob_LG
    (fun X L => @global_curry X L)
    (fun X L g => nt_comp (global_eval L) (Precomp_nt mm_unit_L g))
    _ _ _ _ (@Precomp_nt _ _ mm_unit_L)
    (fun L K h => global_curry (nt_comp h (global_eval L))) _ _).
  - intros X L f i x; apply psh_eqv_refl.
  - intros X L g [] x i; apply psh_eqv_refl.
  - intros X L f g E [] x i; exact (E i x).
  - intros X L f g E i x; exact (E tt x i).
  - intros W X L h f [] x i; apply psh_eqv_refl.
  - intros X L K h g i x; apply psh_eqv_refl.
Defined.

(** ** Principal-mode modalities *)

Definition Sh_lvl (k : Z) : ModeM -> ModeM := Precomp (mm_sh_lvl k).
Definition Fresh_lvl (r : nat) : ModeM -> ModeM := Sh_lvl (- Z.of_nat r)%Z.
Definition Next_idx (m : nat) : ModeM -> ModeM := Precomp (mm_next_idx m).
Definition Fresh_idx (m : nat) : ModeM -> ModeM := Precomp (mm_fresh_idx m).
Definition Box_idx : ModeM -> ModeM := Precomp mm_box_idx.
Definition Sharp_idx (A : ModeM) : ModeM := Codisc_idx_LM (Glob_idx_ML A).
Definition Open_idx1 : ModeM -> ModeM := Precomp mm_open_idx1.
Definition Box_tot (A : ModeM) : ModeM := Box_lvl (Box_idx A).

(** Level translations act by the additive group of integers. *)
Theorem sh_lvl_zero_iso : forall A, NatIso (Sh_lvl 0%Z A) A.
Proof.
  intros A; eapply nat_iso_trans; [| apply Precomp_id_iso].
  apply Precomp_ext_iso; intros [i n]; simpl; rewrite d_shift_zero; reflexivity.
Qed.

Theorem sh_lvl_add_iso : forall k1 k2 A,
  NatIso (Sh_lvl k1 (Sh_lvl k2 A)) (Sh_lvl (k1 + k2)%Z A).
Proof.
  intros k1 k2 A; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; simpl; rewrite d_shift_add; reflexivity.
Qed.

Theorem adj_sh_lvl : forall k : Z, Adjunction (Sh_lvl k) (Sh_lvl (- k)%Z).
Proof.
  intro k; apply Precomp_galois_adj; constructor; intros [i n] [j m].
  change (d_le (d_shift i (-k)%Z) j /\ n <= m <-> d_le i (d_shift j k) /\ n <= m).
  rewrite <- (d_le_shift_iff (d_shift i (-k)%Z) j k), d_shift_add,
    Z.add_opp_diag_l, d_shift_zero; reflexivity.
Defined.

Theorem adj_next_fresh_idx : forall m : nat, Adjunction (Next_idx m) (Fresh_idx m).
Proof.
  intro m; apply Precomp_galois_adj; constructor; intros [i n] [j p].
  change (d_le i j /\ monus n m <= p <-> d_le i j /\ n <= p + m).
  rewrite monus_galois; reflexivity.
Defined.

(** Bicyclic cancellation. *)
Theorem bicyclic_cancel_ge : forall j k A,
  k <= j -> NatIso (Next_idx j (Fresh_idx k A)) (Next_idx (j - k) A).
Proof.
  intros j k A Hkj; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; simpl; unfold monus; f_equal; lia.
Qed.

Theorem bicyclic_cancel_le : forall j k A,
  j <= k -> NatIso (Next_idx j (Fresh_idx k A)) (Fresh_idx (k - j) A).
Proof.
  intros j k A Hjk; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; simpl; unfold monus; f_equal; lia.
Qed.

Corollary bicyclic_next_fresh_id : forall m A,
  NatIso (Next_idx m (Fresh_idx m A)) A.
Proof.
  intros m A.
  refine (Precomp_ext_iso (mm_comp (mm_fresh_idx m) (mm_next_idx m))
    (mm_id DNPreorder) _ A).
  intros [i n]; simpl; rewrite monus_add_cancel; reflexivity.
Qed.

Lemma fresh_next_at_zero : forall (A : ModeM) (i : D),
  psh_ty (Fresh_idx 1 (Next_idx 1 A)) (i, 0) = psh_ty A (i, 1).
Proof.
  reflexivity.
Qed.

(** The subterminal presheaf supported at positive depth separates the
    reverse composite from the identity at every level. *)
Definition PositiveDepth : ModeM.
Proof.
  refine (@Build_Psh DNPreorder (fun s => 0 < snd s) (fun _ _ _ => True)
    _ _ _ (fun s t h x => Nat.lt_le_trans _ _ _ x (proj2 h)) _ _ _);
    intros; exact I.
Defined.

Theorem fresh_next_not_iso :
  ~ inhabited (NatIso (Fresh_idx 1 (Next_idx 1 PositiveDepth)) PositiveDepth).
Proof.
  intros [e].
  exact (Nat.lt_irrefl 0 (nt_map (iso_to _ _ e) (mkD 0%Z,0) (Nat.lt_0_succ 0))).
Qed.

Theorem finite_depth_stabilization : forall (m : nat) (A : ModeM) (i : D) (n : nat),
  n <= m -> psh_ty (Fresh_idx m A) (i, n) = psh_ty (Box_idx A) (i, n).
Proof.
  intros m A i n H; simpl; rewrite (monus_zero_iff n m H); reflexivity.
Qed.

(** Cohesive idempotence, absorption, and [Next]-[Sharp] annihilation laws. *)
Theorem box_idx_idemp : forall A, NatIso (Box_idx (Box_idx A)) (Box_idx A).
Proof.
  intros A; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; reflexivity.
Qed.

Theorem open_idx1_idemp : forall A, NatIso (Open_idx1 (Open_idx1 A)) (Open_idx1 A).
Proof.
  intros A; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i [|n]]; reflexivity.
Qed.

Theorem box_sharp_idx_absorb : forall A, NatIso (Box_idx (Sharp_idx A)) (Box_idx A).
Proof.
  intros A; apply nat_iso_refl.
Qed.

Theorem sharp_box_idx_absorb : forall A, NatIso (Sharp_idx (Box_idx A)) (Sharp_idx A).
Proof.
  intros A; apply nat_iso_refl.
Qed.

Theorem next_sharp_annihilate : forall j A,
  NatIso (Next_idx (S j) (Sharp_idx A)) (PshTerminal DNPreorder).
Proof.
  intros j A.
  pose (positive := @Build_MonotoneMap NatPreorder NatPreorder
    (fun n => S (n + j)) (fun n p h => proj1 (Nat.succ_le_mono _ _)
      (proj1 (Nat.add_le_mono_r n p j) h))).
  eapply nat_iso_trans.
  - refine (Precomp_ext_iso (mm_next_idx (S j)) (mm_lift_idx positive) _ (Sharp_idx A)).
    intros [i n]; simpl; rewrite Nat.add_succ_r; reflexivity.
  - refine {|
      iso_to := @Build_NatTrans _ (Precomp (mm_lift_idx positive) (Sharp_idx A))
        (PshTerminal DNPreorder) (fun _ _ => tt) (fun _ _ _ _ => I) (fun _ _ _ _ => I);
      iso_from := @Build_NatTrans _ (PshTerminal DNPreorder)
        (Precomp (mm_lift_idx positive) (Sharp_idx A)) (fun _ _ => tt)
        (fun _ _ _ _ => I) (fun _ _ _ _ => I)
    |}; intros s x; exact I.
Qed.

(** Canonical 2-Cell Filtration on [ModeM]:
    [Box_tot A => Box_idx A => Fresh_idx (S m) A => Fresh_idx m A => A => Next_idx m A => Next_idx (S m) A]
    and [A => Sharp_idx A], [A => Open_idx1 A]. *)

Definition counit_box_tot_to_box_idx (A : ModeM) : NatTrans (Box_tot A) (Box_idx A) :=
  counit_box_lvl (Box_idx A).

Definition idx_le_nt (f g : NatMap) (h : forall n, mm_fn f n <= mm_fn g n) (A : ModeM) :
  NatTrans (Precomp (mm_lift_idx f) A) (Precomp (mm_lift_idx g) A) :=
  Precomp_le_nt (mm_lift_idx f) (mm_lift_idx g)
    (fun s => conj (d_le_refl (fst s)) (h (snd s))) A.

Definition nt_box_to_fresh (m : nat) (A : ModeM) : NatTrans (Box_idx A) (Fresh_idx m A).
Proof.
  apply Precomp_le_nt; intros [i n]; exact (conj (d_le_refl i) (Nat.le_0_l _)).
Defined.

Definition nt_fresh_step (m : nat) (A : ModeM) : NatTrans (Fresh_idx (S m) A) (Fresh_idx m A) :=
  idx_le_nt (monus_idx (S m)) (monus_idx m) (fun n => Nat.sub_le_mono_l _ _ n (Nat.le_succ_diag_r m)) A.

Definition counit_fresh_idx (m : nat) (A : ModeM) : NatTrans (Fresh_idx m A) A.
Proof.
  refine (Precomp_le_nt (mm_fresh_idx m) (mm_id DNPreorder) _ A).
  intros [i n]; exact (conj (d_le_refl i) (Nat.le_sub_l n m)).
Defined.

Definition unit_next_idx (m : nat) (A : ModeM) : NatTrans A (Next_idx m A).
Proof.
  refine (Precomp_le_nt (mm_id DNPreorder) (mm_next_idx m) _ A).
  intros [i n]; exact (conj (d_le_refl i) (Nat.le_add_r n m)).
Defined.

Definition nt_next_step (m : nat) (A : ModeM) : NatTrans (Next_idx m A) (Next_idx (S m) A) :=
  idx_le_nt (add_idx m) (add_idx (S m))
    (fun n => proj1 (Nat.add_le_mono_l _ _ n) (Nat.le_succ_diag_r m)) A.

Definition unit_open_idx1 (A : ModeM) : NatTrans A (Open_idx1 A).
Proof.
  refine (Precomp_le_nt (mm_id DNPreorder) mm_open_idx1 _ A).
  intros [i n]; exact (conj (d_le_refl i) (Nat.le_max_r 1 n)).
Defined.

Definition unit_sharp_idx (A : ModeM) : NatTrans A (Sharp_idx A) :=
  codisc_lift (nt_id (Glob_idx_ML A)).

Definition sharp_idx_nt {A B : ModeM} (f : NatTrans A B) :
  NatTrans (Sharp_idx A) (Sharp_idx B) :=
  codisc_lift (nt_comp (Precomp_nt mm_zero_DN f) (codisc_lower (nt_id (Sharp_idx A)))).

(** ** Commutation between the two axes *)

Theorem comm_sh_next : forall k m A,
  NatIso (Sh_lvl k (Next_idx m A)) (Next_idx m (Sh_lvl k A)).
Proof.
  intros k m A; apply Precomp_comm_iso; intros [i n]; reflexivity.
Qed.

Theorem comm_sh_fresh : forall k m A,
  NatIso (Sh_lvl k (Fresh_idx m A)) (Fresh_idx m (Sh_lvl k A)).
Proof.
  intros k m A; apply Precomp_comm_iso; intros [i n]; reflexivity.
Qed.

Theorem comm_sh_box_idx : forall k A,
  NatIso (Sh_lvl k (Box_idx A)) (Box_idx (Sh_lvl k A)).
Proof.
  intros k A; apply Precomp_comm_iso; intros [i n]; reflexivity.
Qed.

Theorem comm_sh_open_idx1 : forall k A,
  NatIso (Sh_lvl k (Open_idx1 A)) (Open_idx1 (Sh_lvl k A)).
Proof.
  intros k A; apply Precomp_comm_iso; intros [i n]; reflexivity.
Qed.

Theorem comm_sh_sharp_idx : forall k A,
  NatIso (Sh_lvl k (Sharp_idx A)) (Sharp_idx (Sh_lvl k A)).
Proof.
  intros k A.
  refine (nat_iso_of_inverse
    (@codisc_lift (Sh_lvl k (Sharp_idx A)) (Glob_idx_ML (Sh_lvl k A))
      (nt_id (Glob_idx_ML (Sh_lvl k A))))
    (fun s => match s as t return psh_ty (Sharp_idx (Sh_lvl k A)) t ->
                                   psh_ty (Sh_lvl k (Sharp_idx A)) t with
              | (_,0) => fun x => x
              | (_,S _) => fun _ => tt
              end) _ _ _).
  - intros [i [|n]] x y E; [exact E | exact I].
  - intros [i [|n]] x; [apply (psh_eqv_refl _ A) | exact I].
  - intros [i [|n]] x; [apply (psh_eqv_refl _ A) | exact I].
Qed.

(** Index reindexing leaves the level sections unchanged. The reflexive
    index arrows on the two sides may have different order witnesses. *)
Lemma comm_box_lvl_idx_map (g : NatMap) (A : ModeM) :
  NatIso (Box_lvl (Precomp (mm_lift_idx g) A)) (Precomp (mm_lift_idx g) (Box_lvl A)).
Proof.
  pose (B := Precomp (mm_lift_idx g) A).
  unshelve refine (@Build_NatIso _ (Box_lvl B) (Precomp (mm_lift_idx g) (Box_lvl A))
    (@Build_NatTrans _ (Box_lvl B) (Precomp (mm_lift_idx g) (Box_lvl A))
      (fun s u => @Build_Sections _ (Precomp (mm_slice (mm_fn g (snd s))) A) (sec u) _)
      (fun s u v E => E) _)
    (@Build_NatTrans _ (Precomp (mm_lift_idx g) (Box_lvl A)) (Box_lvl B)
      (fun s u => @Build_Sections _ (Precomp (mm_slice (snd s)) B) (sec u) _)
      (fun s u v E => E) _) _ _).
  - intros i j h; eapply (psh_eqv_trans _ A); [|exact (sec_coh u i j h)].
    apply (psh_act_proper _ A), psh_eqv_refl.
  - intros s t h u i; apply (psh_act_proper _ A), psh_eqv_refl.
  - intros i j h; eapply (psh_eqv_trans _ A); [|exact (sec_coh u i j h)].
    apply (psh_act_proper _ A), psh_eqv_refl.
  - intros s t h u i; apply (psh_act_proper _ A), psh_eqv_refl.
  - intros s u i; apply (psh_eqv_refl _ A).
  - intros s u i; apply (psh_eqv_refl _ A).
Defined.

Theorem comm_box_lvl_next_idx : forall m A,
  NatIso (Box_lvl (Next_idx m A)) (Next_idx m (Box_lvl A)).
Proof. intros m A; exact (comm_box_lvl_idx_map (add_idx m) A). Qed.

Theorem comm_box_lvl_fresh_idx : forall m A,
  NatIso (Box_lvl (Fresh_idx m A)) (Fresh_idx m (Box_lvl A)).
Proof. intros m A; exact (comm_box_lvl_idx_map (monus_idx m) A). Qed.

Theorem comm_box_lvl_box_idx : forall A,
  NatIso (Box_lvl (Box_idx A)) (Box_idx (Box_lvl A)).
Proof. exact (comm_box_lvl_idx_map zero_idx). Qed.

Theorem comm_box_lvl_open_idx1 : forall A,
  NatIso (Box_lvl (Open_idx1 A)) (Open_idx1 (Box_lvl A)).
Proof. exact (comm_box_lvl_idx_map open_idx). Qed.

Theorem comm_box_lvl_sharp_idx : forall A,
  NatIso (Box_lvl (Sharp_idx A)) (Sharp_idx (Box_lvl A)).
Proof.
  intro A.
  refine (nat_iso_of_inverse
    (@codisc_lift (Box_lvl (Sharp_idx A)) (Glob_idx_ML (Box_lvl A))
      (@Build_NatTrans _ (Glob_idx_ML (Box_lvl (Sharp_idx A))) (Glob_idx_ML (Box_lvl A))
        (fun _ x => x) (fun _ _ _ E => E)
        (fun _ _ _ _ j => psh_eqv_refl _ A (j,0) _)))
    (fun s => match s as t return psh_ty (Sharp_idx (Box_lvl A)) t ->
                                   psh_ty (Box_lvl (Sharp_idx A)) t with
              | (_,0) => fun x => x
              | (_,S n) => fun _ => @Build_Sections _
                  (Precomp (mm_slice (S n)) (Sharp_idx A)) (fun _ => tt) (fun _ _ _ => I)
              end) _ _ _).
  - intros [i [|n]] x y E j; [exact (E j) | exact I].
  - intros [i [|n]] x; [intro j; apply (psh_eqv_refl _ A) | exact I].
  - intros [i [|n]] x j; [apply (psh_eqv_refl _ A) | exact I].
Qed.

(** In a level-constant diagram, two components of a section agree at
    their common upper bound. No origin in the torsor is needed. *)
Lemma constant_section {B : ModeB} {n : nat}
  (u : psh_ty (Glob_lvl_MB (Delta_lvl_BM B)) n) (i j : D) :
  psh_eqv B n (sec u i) (sec u j).
Proof.
  eapply psh_eqv_trans; [apply psh_eqv_sym, (psh_act_id _ B n (Nat.le_refl n)) |].
  eapply psh_eqv_trans; [exact (sec_coh u i _ (d_max_le_l i j)) |].
  eapply psh_eqv_trans; [apply psh_eqv_sym; exact (sec_coh u j _ (d_max_le_r i j)) |].
  apply psh_act_id.
Qed.

Lemma box_lvl_delta_iso (B : ModeB) : NatIso (Box_lvl (Delta_lvl_BM B)) (Delta_lvl_BM B).
Proof.
  refine {|
    iso_to := counit_box_lvl (Delta_lvl_BM B);
    iso_from := Precomp_nt mm_snd_DN (lvl_curry (nt_id (Delta_lvl_BM B)))
  |}.
  - intros [i n] x; apply (psh_eqv_refl _ B).
  - intros [i n] u j; exact (constant_section u i j).
Qed.

Theorem box_lvl_idemp : forall A, NatIso (Box_lvl (Box_lvl A)) (Box_lvl A).
Proof. intro A; exact (box_lvl_delta_iso (Glob_lvl_MB A)). Qed.

Theorem box_tot_idemp : forall A, NatIso (Box_tot (Box_tot A)) (Box_tot A).
Proof.
  intro A.
  eapply nat_iso_trans.
  - exact (box_lvl_delta_iso (Precomp zero_idx (Glob_lvl_MB (Box_idx A)))).
  - exact (nat_iso_sym (comm_box_lvl_box_idx (Box_idx A))).
Qed.

(** ** Artin gluing

    Glue the closed boundary at depth zero to the open interior at
    positive depths over [Sharp_idx (Open_idx1 A)]. *)

Definition fracture_left (A : ModeM) :
  NatTrans (Sharp_idx A) (Sharp_idx (Open_idx1 A)) :=
  sharp_idx_nt (unit_open_idx1 A).

Definition fracture_right (A : ModeM) :
  NatTrans (Open_idx1 A) (Sharp_idx (Open_idx1 A)) :=
  unit_sharp_idx (Open_idx1 A).

Definition FracturePullback (A : ModeM) : ModeM :=
  PshPullback (fracture_left A) (fracture_right A).

Definition fracture_pair (A : ModeM) : NatTrans A (FracturePullback A).
Proof.
  refine (pullback_pair (fracture_left A) (fracture_right A)
    (unit_sharp_idx A) (unit_open_idx1 A) _).
  intros [i [|n]] x; [apply (psh_eqv_refl _ A) | exact I].
Defined.

(** At zero the gluing equation supplies the open component. At every
    positive depth the closed component is terminal and max(1,n) = n. *)
Theorem artin_gluing_fracture_iso : forall A : ModeM,
  NatIso A (FracturePullback A).
Proof.
  intro A.
  refine (nat_iso_of_inverse (fracture_pair A)
    (fun s => match s as t return psh_ty (FracturePullback A) t -> psh_ty A t with
              | (i,0) => pb_fst (fracture_left A) (fracture_right A) (i,0)
              | (i,S n) => pb_snd (fracture_left A) (fracture_right A) (i,S n)
              end) _ _ _).
  - intros [i [|n]] u v [E F]; [exact E | exact F].
  - intros [i [|n]] u; split.
    + apply (psh_eqv_refl _ A).
    + exact (pb_coh (fracture_left A) (fracture_right A) (i,0) u).
    + exact I.
    + apply (psh_act_id _ A (i,S n)).
  - intros [i [|n]] x; [apply (psh_eqv_refl _ A) | apply (psh_act_id _ A (i,S n))].
Qed.
