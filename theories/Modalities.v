From Stdlib Require Import ZArith Lia PeanoNat.
From VLN Require Import Torsor.

(** * Presheaf Semantics of the Orthogonal 2-Axis Mode Theory [M_{D x N}]
    Built on a general, axiom-free preorder & Galois-connection master engine:
    1. Setoid-enriched covariant presheaves [Psh C], natural transformations
       [NatTrans], natural isomorphisms [NatIso], pullbacks [PshPullback],
       and adjunctions [Adjunction].
    2. Master Precomposition Engine:
       - [Precomp f : Psh C2 -> Psh C1] for any [MonotoneMap C1 C2]
       - [Precomp_le_nt]: pointwise order [f <= g] induces a 2-cell [f^* A => g^* A]
       - [Precomp_bimonotone_iso] & [Precomp_ext_iso]: mutual order / pointwise
         equality induces [f^* A ~= g^* A] without [eq_rect] or [FunctionalExtensionality]
       - [Precomp_comm_iso]: commuting monotone maps induce commuting modalities
       - [Precomp_galois_adj]: any Galois connection [l -| r] on preorders lifts
         automatically to a presheaf adjunction [r^* -| l^*].
    3. Full 4-Mode Lattice ([ModeG], [ModeL], [ModeB], [ModeM]), cohesive
       quadruple [Colim_idx -| Delta_idx -| Glob_idx -| Codisc_idx], level limit
       [Delta_lvl -| Glob_lvl], bicyclic monoid laws, absorptions, annihilation,
       finite-depth stabilization, orthogonal 2-axis commutativity, and the
       Artin gluing open/closed fracture pullback square. *)

(** ** 1. Preorders and Setoid-Enriched Covariant Presheaves *)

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

Record NatTrans {C : Preorder} (A B : Psh C) : Type := {
  nt_map    : forall c, psh_ty A c -> psh_ty B c;
  nt_proper : forall c x y, psh_eqv A c x y -> psh_eqv B c (nt_map c x) (nt_map c y);
  nt_nat    : forall c1 c2 (H : po_le C c1 c2) x,
                psh_eqv B c2 (psh_act B c1 c2 H (nt_map c1 x))
                             (nt_map c2 (psh_act A c1 c2 H x))
}.

Arguments nt_map {C A B} _ _ _.

Local Notation mk_nt M := (@Build_NatTrans _ _ _ M _ _).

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

Definition PshPullback {C : Preorder} {X Y Z : Psh C}
  (f : NatTrans X Z) (g : NatTrans Y Z) : Psh C.
Proof.
  assert (Hcoh : forall c1 c2 (H : po_le C c1 c2) (u : PullbackCarrier f g c1),
    psh_eqv Z c2
      (nt_map f c2 (psh_act X c1 c2 H (pb_fst f g c1 u)))
      (nt_map g c2 (psh_act Y c1 c2 H (pb_snd f g c1 u)))).
  { intros c1 c2 H u.
    eapply psh_eqv_trans; [apply psh_eqv_sym, nt_nat |].
    eapply psh_eqv_trans; [apply psh_act_proper, (pb_coh f g c1 u) | apply nt_nat]. }
  refine {|
    psh_ty := PullbackCarrier f g;
    psh_eqv := fun c u v =>
      psh_eqv X c (pb_fst f g c u) (pb_fst f g c v) /\
      psh_eqv Y c (pb_snd f g c u) (pb_snd f g c v);
    psh_act := fun c1 c2 H u => {|
      pb_fst := psh_act X c1 c2 H (pb_fst f g c1 u);
      pb_snd := psh_act Y c1 c2 H (pb_snd f g c1 u);
      pb_coh := Hcoh c1 c2 H u
    |}
  |}.
  - intros c u; split; apply psh_eqv_refl.
  - intros c u v [H1 H2]; split; apply psh_eqv_sym; assumption.
  - intros c u v w [H1 H2] [H3 H4]; split; eapply psh_eqv_trans; eauto.
  - intros c1 c2 H1 H2 u v [Hu Hv]; simpl; split; apply psh_act_proper; assumption.
  - intros c H u; simpl; split; apply psh_act_id.
  - intros c1 c2 c3 H12 H23 H13 u; simpl; split; apply psh_act_comp.
Defined.

Record Adjunction {C1 C2 : Preorder}
  (F : Psh C1 -> Psh C2) (G : Psh C2 -> Psh C1) : Type := {
  adj_r_tr  : forall (A : Psh C1) (B : Psh C2), NatTrans (F A) B -> NatTrans A (G B);
  adj_l_tr  : forall (A : Psh C1) (B : Psh C2), NatTrans A (G B) -> NatTrans (F A) B;
  adj_rl_id : forall A B (u : NatTrans (F A) B), nt_eqv (adj_l_tr A B (adj_r_tr A B u)) u;
  adj_lr_id : forall A B (v : NatTrans A (G B)), nt_eqv (adj_r_tr A B (adj_l_tr A B v)) v
}.

(** ** 2. Master Precomposition & Galois-Connection Engine *)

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

(** Master Precomposition Functor [f^* : Psh C2 -> Psh C1]. *)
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

(** Master 2-Cell Generator: Pointwise order [f <= g] yields [f^* A => g^* A]. *)
Definition Precomp_le_nt {C1 C2 : Preorder} (f g : MonotoneMap C1 C2)
  (Hle : forall c, po_le C2 (mm_fn f c) (mm_fn g c))
  (A : Psh C2) : NatTrans (Precomp f A) (Precomp g A).
Proof.
  refine (@Build_NatTrans C1 (Precomp f A) (Precomp g A)
    (fun c x => psh_act A (mm_fn f c) (mm_fn g c) (Hle c) x) _ _).
  - intros c x y; simpl; apply (psh_act_proper C2 A).
  - intros c1 c2 H x; simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C2 A _ _ _ (Hle c1) (mm_mono g c1 c2 H)
               (po_trans C2 _ _ _ (Hle c1) (mm_mono g c1 c2 H))).
    + apply psh_eqv_sym.
      apply (psh_act_comp C2 A _ _ _ (mm_mono f c1 c2 H) (Hle c2)
               (po_trans C2 _ _ _ (Hle c1) (mm_mono g c1 c2 H))).
Defined.

(** Master Isomorphism Generator: Mutual pointwise order [f <= g /\ g <= f]
    yields [f^* A ~= g^* A] with zero dependent casts or axioms. *)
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
  - intros c y; simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C2 A _ _ _ (Hgf c) (Hfg c) (po_refl C2 (mm_fn g c))).
    + apply psh_act_id.
  - intros c x; simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C2 A _ _ _ (Hfg c) (Hgf c) (po_refl C2 (mm_fn f c))).
    + apply psh_act_id.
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
  NatIso (Precomp (mm_id C) A) A.
Proof.
  refine {|
    iso_to := @Build_NatTrans C (Precomp (mm_id C) A) A
                (fun c x => x) (fun c x y H => H)
                (fun c1 c2 H x => psh_eqv_refl C A c2 _);
    iso_from := @Build_NatTrans C A (Precomp (mm_id C) A)
                  (fun c x => x) (fun c x y H => H)
                  (fun c1 c2 H x => psh_eqv_refl C A c2 _)
  |}; intros c x; simpl; apply psh_eqv_refl.
Defined.

Definition Precomp_comp_iso {C1 C2 C3 : Preorder}
  (g : MonotoneMap C2 C3) (f : MonotoneMap C1 C2) (A : Psh C3) :
  NatIso (Precomp (mm_comp g f) A) (Precomp f (Precomp g A)).
Proof.
  refine {|
    iso_to := @Build_NatTrans C1 (Precomp (mm_comp g f) A) (Precomp f (Precomp g A))
                (fun c x => x) (fun c x y H => H)
                (fun c1 c2 H x => psh_eqv_refl C3 A _ _);
    iso_from := @Build_NatTrans C1 (Precomp f (Precomp g A)) (Precomp (mm_comp g f) A)
                  (fun c x => x) (fun c x y H => H)
                  (fun c1 c2 H x => psh_eqv_refl C3 A _ _)
  |}; intros c x; simpl; apply psh_eqv_refl.
Defined.

Corollary Precomp_comm_iso : forall {C : Preorder}
  (f g : MonotoneMap C C)
  (Hcomm : forall c, mm_fn f (mm_fn g c) = mm_fn g (mm_fn f c))
  (A : Psh C),
  NatIso (Precomp g (Precomp f A)) (Precomp f (Precomp g A)).
Proof.
  intros C f g Hcomm A.
  eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  eapply nat_iso_trans; [apply (Precomp_ext_iso (mm_comp f g) (mm_comp g f) Hcomm A) |].
  apply Precomp_comp_iso.
Defined.

(** Master Galois-Connection Theorem:
    Any preorder Galois connection [l -| r] lifts to [Precomp r -| Precomp l]. *)
Record GaloisConnection {C1 C2 : Preorder}
  (l : MonotoneMap C1 C2) (r : MonotoneMap C2 C1) : Type := {
  gc_iff : forall c1 c2, po_le C2 (mm_fn l c1) c2 <-> po_le C1 c1 (mm_fn r c2)
}.

Theorem Precomp_galois_adj : forall {C1 C2 : Preorder}
  (l : MonotoneMap C1 C2) (r : MonotoneMap C2 C1),
  GaloisConnection l r ->
  Adjunction (Precomp r) (Precomp l).
Proof.
  intros C1 C2 l r Hgc.
  assert (Hunit : forall c1, po_le C1 c1 (mm_fn r (mm_fn l c1)))
    by (intros c1; apply (gc_iff l r Hgc); apply po_refl).
  assert (Hcounit : forall c2, po_le C2 (mm_fn l (mm_fn r c2)) c2)
    by (intros c2; apply (gc_iff l r Hgc); apply po_refl).
  unshelve refine (@Build_Adjunction C1 C2 (Precomp r) (Precomp l)
    (fun A B u =>
      @Build_NatTrans C1 A (Precomp l B)
        (fun c1 x => nt_map u (mm_fn l c1) (psh_act A c1 (mm_fn r (mm_fn l c1)) (Hunit c1) x)) _ _)
    (fun A B v =>
      @Build_NatTrans C2 (Precomp r A) B
        (fun c2 y => psh_act B (mm_fn l (mm_fn r c2)) c2 (Hcounit c2) (nt_map v (mm_fn r c2) y)) _ _)
    _ _).
  - intros c1 x y Hxy; simpl; apply (nt_proper _ _ u), psh_act_proper; exact Hxy.
  - intros c1 c1' H x; simpl.
    eapply (psh_eqv_trans C2 B); [apply (nt_nat _ _ u _ _ (mm_mono l c1 c1' H)) |].
    apply (nt_proper _ _ u); simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C1 A _ _ _ (Hunit c1) (mm_mono r _ _ (mm_mono l c1 c1' H))
               (po_trans C1 _ _ _ H (Hunit c1'))).
    + apply psh_eqv_sym.
      apply (psh_act_comp C1 A _ _ _ H (Hunit c1') (po_trans C1 _ _ _ H (Hunit c1'))).
  - intros c2 x y Hxy; simpl in *; apply psh_act_proper, (nt_proper _ _ v); exact Hxy.
  - intros c2 c2' H y; simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C2 B _ _ _ (Hcounit c2) H (po_trans C2 _ _ _ (Hcounit c2) H)).
    + eapply psh_eqv_trans.
      * apply psh_eqv_sym.
        apply (psh_act_comp C2 B _ _ _ (mm_mono l _ _ (mm_mono r c2 c2' H)) (Hcounit c2')
                 (po_trans C2 _ _ _ (Hcounit c2) H)).
      * apply psh_act_proper, (nt_nat _ _ v _ _ (mm_mono r c2 c2' H)).
  - intros A B u c2 y; simpl.
    eapply psh_eqv_trans; [apply (nt_nat _ _ u _ _ (Hcounit c2)) |].
    apply (nt_proper _ _ u); simpl.
    eapply psh_eqv_trans.
    + apply (psh_act_comp C1 A _ _ _ (Hunit (mm_fn r c2)) (mm_mono r _ _ (Hcounit c2))
               (po_refl C1 (mm_fn r c2))).
    + apply psh_act_id.
  - intros A B v c1 x; simpl.
    eapply psh_eqv_trans.
    + apply psh_act_proper, psh_eqv_sym, (nt_nat _ _ v _ _ (Hunit c1)).
    + simpl; eapply psh_eqv_trans.
      * apply (psh_act_comp C2 B _ _ _ (mm_mono l _ _ (Hunit c1)) (Hcounit (mm_fn l c1))
                 (po_refl C2 (mm_fn l c1))).
      * apply psh_act_id.
Defined.

(** ** 3. The 4-Mode Base Preorders: [1], [D], [N], and [D x N] *)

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

Definition dn_le (s1 s2 : D * nat) : Prop :=
  d_le (fst s1) (fst s2) /\ snd s1 <= snd s2.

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

(** ** 4. Base Monotone Maps Between Preorders *)

Definition mm_fst_DN : MonotoneMap DNPreorder DPreorder := {|
  mm_fn := fst;
  mm_mono := fun _ _ H => proj1 H
|}.

Definition mm_zero_DN : MonotoneMap DPreorder DNPreorder := {|
  mm_fn := fun i => (i, 0);
  mm_mono := fun _ _ Hd => conj Hd (Nat.le_refl 0)
|}.

Definition mm_snd_DN : MonotoneMap DNPreorder NatPreorder := {|
  mm_fn := snd;
  mm_mono := fun _ _ H => proj2 H
|}.

Definition mm_sh_lvl (k : Z) : MonotoneMap DNPreorder DNPreorder.
Proof.
  refine {| mm_fn := fun s => (d_shift (fst s) k, snd s) |}.
  intros [i1 n1] [i2 n2] [Hd Hn]; split; [apply d_le_shift_iff; exact Hd | exact Hn].
Defined.

Definition mm_next_idx (m : nat) : MonotoneMap DNPreorder DNPreorder.
Proof.
  refine {| mm_fn := fun s => (fst s, snd s + m) |}.
  intros [i1 n1] [i2 n2] [Hd Hn]; split; [exact Hd | lia].
Defined.

Definition mm_fresh_idx (m : nat) : MonotoneMap DNPreorder DNPreorder.
Proof.
  refine {| mm_fn := fun s => (fst s, snd s - m) |}.
  intros [i1 n1] [i2 n2] [Hd Hn]; split; [exact Hd | lia].
Defined.

Definition mm_box_idx : MonotoneMap DNPreorder DNPreorder :=
  mm_comp mm_zero_DN mm_fst_DN.

Definition mm_open_idx1 : MonotoneMap DNPreorder DNPreorder.
Proof.
  refine {| mm_fn := fun s => (fst s, Nat.max 1 (snd s)) |}.
  intros [i1 n1] [i2 n2] [Hd Hn]; split; [exact Hd | lia].
Defined.

(** ** 5. Cross-Mode Functors & Cohesive / Limit Adjunctions *)

Definition Delta_idx_LM : ModeL -> ModeM := Precomp mm_fst_DN.
Definition Glob_idx_ML  : ModeM -> ModeL := Precomp mm_zero_DN.
Definition Delta_lvl_BM : ModeB -> ModeM := Precomp mm_snd_DN.

(** Right Kan extension [Codisc_idx_LM] along [mm_zero_DN]. *)
Definition Codisc_idx_LM (L : ModeL) : ModeM.
Proof.
  refine {|
    psh_ty := fun s => match snd s with 0 => psh_ty L (fst s) | S _ => unit end;
    psh_eqv := fun s =>
      match snd s as n return
        (match n with 0 => psh_ty L (fst s) | S _ => unit end ->
         match n with 0 => psh_ty L (fst s) | S _ => unit end -> Prop)
      with
      | 0 => psh_eqv L (fst s)
      | S _ => fun _ _ => True
      end;
    psh_act := fun s1 s2 H =>
      match snd s1 as n1, snd s2 as n2 return
        (n1 <= n2 ->
         match n1 with 0 => psh_ty L (fst s1) | S _ => unit end ->
         match n2 with 0 => psh_ty L (fst s2) | S _ => unit end)
      with
      | 0, 0 => fun _ x => psh_act L (fst s1) (fst s2) (proj1 H) x
      | 0, S _ => fun _ _ => tt
      | S _, 0 => fun Hle _ => False_rect _ (Nat.nle_succ_0 _ Hle)
      | S _, S _ => fun _ _ => tt
      end (proj2 H)
  |}.
  - intros [i [|n]] x; simpl; [apply psh_eqv_refl | exact I].
  - intros [i [|n]] x y; simpl; [apply psh_eqv_sym | auto].
  - intros [i [|n]] x y z; simpl; [apply psh_eqv_trans | auto].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd1 Hn1] [Hd2 Hn2] x y Hxy; simpl in *;
      try exact I; try (exfalso; lia); apply psh_act_proper; exact Hxy.
  - intros [i [|n]] [Hd Hn] x; simpl; [apply psh_act_id | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [i3 [|n3]] [Hd12 Hn12] [Hd23 Hn23] [Hd13 Hn13] x;
      simpl in *; try exact I; try (exfalso; lia); apply psh_act_comp.
Defined.

(** Directed colimit [Colim_idx_ML] along [(N, <=)]. *)
Record ColimIdxCarrier (A : ModeM) (i : D) : Type := {
  colim_stage : nat;
  colim_val   : psh_ty A (i, colim_stage)
}.

Definition colim_idx_eqv (A : ModeM) (i : D) (u v : ColimIdxCarrier A i) : Prop :=
  exists (k : nat) (Hu : colim_stage A i u <= k) (Hv : colim_stage A i v <= k),
    psh_eqv A (i, k)
      (psh_act A (i, colim_stage A i u) (i, k) (conj (d_le_refl i) Hu) (colim_val A i u))
      (psh_act A (i, colim_stage A i v) (i, k) (conj (d_le_refl i) Hv) (colim_val A i v)).

Definition Colim_idx_ML (A : ModeM) : ModeL.
Proof.
  refine {|
    psh_ty := ColimIdxCarrier A;
    psh_eqv := colim_idx_eqv A;
    psh_act := fun i1 i2 H u => {|
      colim_stage := colim_stage A i1 u;
      colim_val := psh_act A (i1, colim_stage A i1 u) (i2, colim_stage A i1 u)
                     (conj H (Nat.le_refl _)) (colim_val A i1 u)
    |}
  |}.
  - intros i [n x]; exists n, (Nat.le_refl n), (Nat.le_refl n); apply psh_eqv_refl.
  - intros i u v [k [Hu [Hv Heq]]]; exists k, Hv, Hu; apply psh_eqv_sym; exact Heq.
  - intros i u v w [k1 [Hu1 [Hv1 H12]]] [k2 [Hv2 [Hw2 H23]]].
    set (k := Nat.max k1 k2).
    assert (Hk1 : k1 <= k) by apply Nat.le_max_l.
    assert (Hk2 : k2 <= k) by apply Nat.le_max_r.
    assert (Huk : colim_stage A i u <= k) by lia.
    assert (Hwk : colim_stage A i w <= k) by lia.
    assert (Hvk : colim_stage A i v <= k) by lia.
    exists k, Huk, Hwk.
    eapply psh_eqv_trans.
    + apply psh_eqv_sym, (psh_act_comp DNPreorder A (i, _) (i, k1) (i, k)
        (conj (d_le_refl i) Hu1) (conj (d_le_refl i) Hk1) (conj (d_le_refl i) Huk)).
    + eapply psh_eqv_trans; [apply psh_act_proper, H12 |].
      eapply psh_eqv_trans.
      * apply (psh_act_comp DNPreorder A (i, _) (i, k1) (i, k)
          (conj (d_le_refl i) Hv1) (conj (d_le_refl i) Hk1) (conj (d_le_refl i) Hvk)).
      * eapply psh_eqv_trans.
        -- apply psh_eqv_sym, (psh_act_comp DNPreorder A (i, _) (i, k2) (i, k)
             (conj (d_le_refl i) Hv2) (conj (d_le_refl i) Hk2) (conj (d_le_refl i) Hvk)).
        -- eapply psh_eqv_trans; [apply psh_act_proper, H23 |].
           apply (psh_act_comp DNPreorder A (i, _) (i, k2) (i, k)
             (conj (d_le_refl i) Hw2) (conj (d_le_refl i) Hk2) (conj (d_le_refl i) Hwk)).
  - intros i1 i2 H1 H2 u v [k [Hu [Hv Heq]]]; simpl; exists k, Hu, Hv.
    eapply psh_eqv_trans.
    + apply (psh_act_comp DNPreorder A (i1, _) (i2, _) (i2, k)
        (conj H1 (Nat.le_refl _)) (conj (d_le_refl i2) Hu) (conj H1 Hu)).
    + eapply psh_eqv_trans.
      * apply psh_eqv_sym, (psh_act_comp DNPreorder A (i1, _) (i1, k) (i2, k)
          (conj (d_le_refl i1) Hu) (conj H1 (Nat.le_refl k)) (conj H1 Hu)).
      * eapply psh_eqv_trans.
        -- apply (psh_act_proper DNPreorder A (i1, k) (i2, k)
             (conj H1 (Nat.le_refl k)) (conj H2 (Nat.le_refl k))), Heq.
        -- eapply psh_eqv_trans.
           ++ apply (psh_act_comp DNPreorder A (i1, _) (i1, k) (i2, k)
                (conj (d_le_refl i1) Hv) (conj H2 (Nat.le_refl k)) (conj H2 Hv)).
           ++ apply psh_eqv_sym, (psh_act_comp DNPreorder A (i1, _) (i2, _) (i2, k)
                (conj H2 (Nat.le_refl _)) (conj (d_le_refl i2) Hv) (conj H2 Hv)).
  - intros i H [n x]; simpl; exists n, (Nat.le_refl n), (Nat.le_refl n).
    eapply psh_eqv_trans; [apply psh_act_id |].
    eapply psh_eqv_trans; [apply psh_act_id | apply psh_eqv_sym, psh_act_id].
  - intros i1 i2 i3 H12 H23 H13 [n x]; simpl; exists n, (Nat.le_refl n), (Nat.le_refl n).
    apply psh_act_proper, psh_act_comp.
Defined.

(** Level limit [Glob_lvl_MB : ModeM -> ModeB], [(Glob_lvl_MB A)(n) = lim_{j in D} A(j, n)]. *)
Record LimDCarrier (A : ModeM) (n : nat) : Type := {
  lim_sec : forall j : D, psh_ty A (j, n);
  lim_coh : forall j1 j2 (Hd : d_le j1 j2),
              psh_eqv A (j2, n)
                (psh_act A (j1, n) (j2, n) (conj Hd (Nat.le_refl n)) (lim_sec j1))
                (lim_sec j2)
}.

Definition Glob_lvl_MB (A : ModeM) : ModeB.
Proof.
  assert (Hcoh : forall n1 n2 (Hn : n1 <= n2) (s : LimDCarrier A n1) j1 j2 (Hd : d_le j1 j2),
    psh_eqv A (j2, n2)
      (psh_act A (j1, n2) (j2, n2) (conj Hd (Nat.le_refl n2))
         (psh_act A (j1, n1) (j1, n2) (conj (d_le_refl j1) Hn) (lim_sec A n1 s j1)))
      (psh_act A (j2, n1) (j2, n2) (conj (d_le_refl j2) Hn) (lim_sec A n1 s j2))).
  { intros n1 n2 Hn s j1 j2 Hd.
    eapply psh_eqv_trans.
    + apply (psh_act_comp DNPreorder A (j1, n1) (j1, n2) (j2, n2)
        (conj (d_le_refl j1) Hn) (conj Hd (Nat.le_refl n2)) (conj Hd Hn)).
    + eapply psh_eqv_trans.
      * apply psh_eqv_sym, (psh_act_comp DNPreorder A (j1, n1) (j2, n1) (j2, n2)
          (conj Hd (Nat.le_refl n1)) (conj (d_le_refl j2) Hn) (conj Hd Hn)).
      * apply psh_act_proper, (lim_coh A n1 s j1 j2 Hd). }
  refine {|
    psh_ty := LimDCarrier A;
    psh_eqv := fun n s1 s2 => forall j : D, psh_eqv A (j, n) (lim_sec A n s1 j) (lim_sec A n s2 j);
    psh_act := fun n1 n2 Hn s => {|
      lim_sec := fun j => psh_act A (j, n1) (j, n2) (conj (d_le_refl j) Hn) (lim_sec A n1 s j);
      lim_coh := Hcoh n1 n2 Hn s
    |}
  |}.
  - intros n s j; apply psh_eqv_refl.
  - intros n s1 s2 H j; apply psh_eqv_sym, H.
  - intros n s1 s2 s3 H12 H23 j; eapply psh_eqv_trans; eauto.
  - intros n1 n2 H1 H2 s1 s2 Hs j; simpl; apply psh_act_proper, Hs.
  - intros n H s j; simpl; apply (psh_act_id DNPreorder A (j, n)).
  - intros n1 n2 n3 H12 H23 H13 s j; simpl; apply (psh_act_comp DNPreorder A (j, n1) (j, n2) (j, n3)).
Defined.

(** Global corner [ModeG <-> ModeL]: [Delta_GL -| Glob_LG]. *)
Definition mm_unit_L : MonotoneMap DPreorder UnitPreorder := {|
  mm_fn := fun _ => tt;
  mm_mono := fun _ _ _ => I
|}.

Definition Delta_GL : ModeG -> ModeL := Precomp mm_unit_L.

Record LimLCarrier (L : ModeL) : Type := {
  liml_sec : forall j : D, psh_ty L j;
  liml_coh : forall j1 j2 (Hd : d_le j1 j2),
               psh_eqv L j2 (psh_act L j1 j2 Hd (liml_sec j1)) (liml_sec j2)
}.

Definition Glob_LG (L : ModeL) : ModeG.
Proof.
  refine {|
    psh_ty := fun _ => LimLCarrier L;
    psh_eqv := fun _ s1 s2 => forall j : D, psh_eqv L j (liml_sec L s1 j) (liml_sec L s2 j);
    psh_act := fun _ _ _ s => s
  |}.
  - intros [] s j; apply psh_eqv_refl.
  - intros [] s1 s2 H j; apply psh_eqv_sym, H.
  - intros [] s1 s2 s3 H12 H23 j; eapply psh_eqv_trans; eauto.
  - intros [] [] _ _ s1 s2 Hs j; exact (Hs j).
  - intros [] _ s j; apply psh_eqv_refl.
  - intros [] [] [] _ _ _ s j; apply psh_eqv_refl.
Defined.

(** Cross-mode adjunction proofs *)

Theorem adj_colim_delta_idx : Adjunction Colim_idx_ML Delta_idx_LM.
Proof.
  unshelve refine (@Build_Adjunction DNPreorder DPreorder Colim_idx_ML Delta_idx_LM
    (fun A L f =>
      @Build_NatTrans DNPreorder A (Delta_idx_LM L)
        (fun s x => nt_map f (fst s) {| colim_stage := snd s; colim_val := x |}) _ _)
    (fun A L g =>
      @Build_NatTrans DPreorder (Colim_idx_ML A) L
        (fun i u => nt_map g (i, colim_stage A i u) (colim_val A i u)) _ _)
    _ _).
  - intros [i n] x y Hxy; simpl; apply (nt_proper _ _ f i).
    exists n, (Nat.le_refl n), (Nat.le_refl n); apply psh_act_proper; exact Hxy.
  - intros [i1 n1] [i2 n2] [Hd Hn] x; simpl.
    eapply psh_eqv_trans; [apply (nt_nat _ _ f i1 i2 Hd) |].
    apply (nt_proper _ _ f i2); simpl; exists n2, Hn, (Nat.le_refl n2).
    eapply psh_eqv_trans.
    + apply (psh_act_comp DNPreorder A (i1, n1) (i2, n1) (i2, n2)
        (conj Hd (Nat.le_refl n1)) (conj (d_le_refl i2) Hn) (conj Hd Hn)).
    + apply psh_eqv_sym, psh_act_id.
  - intros i [n1 x1] [n2 x2] [k [H1 [H2 Heq]]]; simpl.
    eapply psh_eqv_trans; [apply psh_eqv_sym, (psh_act_id DPreorder L i (d_le_refl i)) |].
    eapply psh_eqv_trans; [apply (nt_nat _ _ g (i, n1) (i, k) (conj (d_le_refl i) H1)) |].
    eapply psh_eqv_trans; [apply (nt_proper _ _ g (i, k)), Heq |].
    eapply psh_eqv_trans; [apply psh_eqv_sym, (nt_nat _ _ g (i, n2) (i, k) (conj (d_le_refl i) H2)) |].
    apply (psh_act_id DPreorder L i (d_le_refl i)).
  - intros i1 i2 Hd [n x]; simpl; apply (nt_nat _ _ g (i1, n) (i2, n) (conj Hd (Nat.le_refl n))).
  - intros A L f i [n x]; simpl; apply psh_eqv_refl.
  - intros A L g [i n] x; simpl; apply psh_eqv_refl.
Qed.

(** [Delta_idx_LM -| Glob_idx_ML] is a 3-line corollary of [Precomp_galois_adj]! *)
Theorem adj_delta_glob_idx : Adjunction Delta_idx_LM Glob_idx_ML.
Proof.
  apply Precomp_galois_adj; constructor; intros i [j n]; unfold dn_le; simpl; split.
  - intros [Hd _]; exact Hd.
  - intros Hd; split; [exact Hd | lia].
Qed.

Theorem adj_glob_codisc_idx : Adjunction Glob_idx_ML Codisc_idx_LM.
Proof.
  unshelve refine (@Build_Adjunction DNPreorder DPreorder Glob_idx_ML Codisc_idx_LM
    (fun A L f =>
      @Build_NatTrans DNPreorder A (Codisc_idx_LM L)
        (fun s =>
          match snd s as n return (psh_ty A (fst s, n) -> psh_ty (Codisc_idx_LM L) (fst s, n)) with
          | 0 => fun x => nt_map f (fst s) x
          | S _ => fun _ => tt
          end) _ _)
    (fun A L g =>
      @Build_NatTrans DPreorder (Glob_idx_ML A) L
        (fun i x => nt_map g (i, 0) x)
        (fun i x y H => nt_proper _ _ g (i, 0) x y H)
        (fun i1 i2 Hd x => nt_nat _ _ g (i1, 0) (i2, 0) (conj Hd (Nat.le_refl 0)) x))
    _ _).
  - intros [i [|n]] x y Hxy; simpl; [apply (nt_proper _ _ f i); exact Hxy | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] x; simpl; try exact I; try (exfalso; lia).
    apply (nt_nat _ _ f i1 i2 Hd).
  - intros A L f i x; simpl; apply psh_eqv_refl.
  - intros A L g [i [|n]] x; simpl; [apply psh_eqv_refl | exact I].
Qed.

Theorem adj_delta_glob_lvl : Adjunction Delta_lvl_BM Glob_lvl_MB.
Proof.
  unshelve refine (@Build_Adjunction NatPreorder DNPreorder Delta_lvl_BM Glob_lvl_MB
    (fun B A f =>
      @Build_NatTrans NatPreorder B (Glob_lvl_MB A)
        (fun n x => {|
          lim_sec := fun j => nt_map f (j, n) x;
          lim_coh := fun j1 j2 Hd =>
            psh_eqv_trans _ A (j2, n) _ _ _
              (nt_nat _ _ f (j1, n) (j2, n) (conj Hd (Nat.le_refl n)) x)
              (nt_proper _ _ f (j2, n) _ _ (psh_act_id NatPreorder B n (Nat.le_refl n) x))
        |})
        (fun n x y Hxy j => nt_proper _ _ f (j, n) x y Hxy)
        (fun n1 n2 Hn x j => nt_nat _ _ f (j, n1) (j, n2) (conj (d_le_refl j) Hn) x))
    (fun B A g =>
      @Build_NatTrans DNPreorder (Delta_lvl_BM B) A
        (fun s x => lim_sec A (snd s) (nt_map g (snd s) x) (fst s))
        (fun s x y Hxy => nt_proper _ _ g (snd s) x y Hxy (fst s))
        _)
    _ _).
  - intros [i1 n1] [i2 n2] [Hd Hn] x; simpl.
    eapply psh_eqv_trans.
    + apply psh_eqv_sym, (psh_act_comp DNPreorder A (i1, n1) (i1, n2) (i2, n2)
        (conj (d_le_refl i1) Hn) (conj Hd (Nat.le_refl n2)) (conj Hd Hn)).
    + eapply psh_eqv_trans.
      * apply psh_act_proper, (nt_nat _ _ g n1 n2 Hn x i1).
      * apply (lim_coh A n2 (nt_map g n2 (psh_act B n1 n2 Hn x)) i1 i2 Hd).
  - intros B A f [i n] x; simpl; apply psh_eqv_refl.
  - intros B A g n x j; simpl; apply psh_eqv_refl.
Qed.

Theorem adj_delta_glob_GL : Adjunction Delta_GL Glob_LG.
Proof.
  refine (@Build_Adjunction UnitPreorder DPreorder Delta_GL Glob_LG
    (fun X L f =>
      @Build_NatTrans UnitPreorder X (Glob_LG L)
        (fun _ x => {|
          liml_sec := fun j => nt_map f j x;
          liml_coh := fun j1 j2 Hd =>
            psh_eqv_trans _ L j2 _ _ _
              (nt_nat _ _ f j1 j2 Hd x)
              (nt_proper _ _ f j2 _ _ (psh_act_id UnitPreorder X tt I x))
        |})
        (fun _ x y Hxy j => nt_proper _ _ f j x y Hxy)
        (fun _ _ _ x j =>
          psh_eqv_sym _ L j _ _ (nt_proper _ _ f j _ _ (psh_act_id UnitPreorder X tt I x))))
    (fun X L g =>
      @Build_NatTrans DPreorder (Delta_GL X) L
        (fun i x => liml_sec L (nt_map g tt x) i)
        (fun i x y Hxy => nt_proper _ _ g tt x y Hxy i)
        (fun i1 i2 Hd x => liml_coh L (nt_map g tt (psh_act X tt tt I x)) i1 i2 Hd))
    _ _).
  - intros X L f i x; simpl; apply psh_eqv_refl.
  - intros X L g [] x j; simpl; apply psh_eqv_refl.
Qed.

(** ** 6. Principal-Mode Modalities on [ModeM] *)

Definition Sh_lvl (k : Z) : ModeM -> ModeM := Precomp (mm_sh_lvl k).
Definition Fresh_lvl (r : nat) : ModeM -> ModeM := Sh_lvl (- Z.of_nat r)%Z.
Definition Box_lvl (A : ModeM) : ModeM := Delta_lvl_BM (Glob_lvl_MB A).

Definition Next_idx (m : nat) : ModeM -> ModeM := Precomp (mm_next_idx m).
Definition Fresh_idx (m : nat) : ModeM -> ModeM := Precomp (mm_fresh_idx m).
Definition Box_idx : ModeM -> ModeM := Precomp mm_box_idx.
Definition Sharp_idx (A : ModeM) : ModeM := Codisc_idx_LM (Glob_idx_ML A).
Definition Open_idx1 : ModeM -> ModeM := Precomp mm_open_idx1.
Definition Box_tot (A : ModeM) : ModeM := Box_lvl (Box_idx A).

(** ** 7. Algebraic & Geometric Laws on [ModeM] via the Master Engine *)

(** Level-axis Z-group laws & invertible adjunction. *)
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
  intros k; apply Precomp_galois_adj; constructor; intros [i1 n1] [i2 n2]; unfold dn_le; simpl.
  split; intros [Hd Hn]; split; try exact Hn.
  - rewrite <- (d_shift_zero i1), <- (Z.add_opp_diag_l k), <- d_shift_add.
    apply d_le_shift_iff; exact Hd.
  - rewrite <- (d_shift_zero i2), <- (Z.add_opp_diag_r k), <- d_shift_add.
    apply d_le_shift_iff in Hd; exact Hd.
Qed.

(** Internal adjunction [Next_idx m -| Fresh_idx m] in 3 lines! *)
Theorem adj_next_fresh_idx : forall m : nat, Adjunction (Next_idx m) (Fresh_idx m).
Proof.
  intros m; apply Precomp_galois_adj; constructor; intros [i1 n1] [i2 n2]; unfold dn_le; simpl.
  split; intros [Hd Hn]; split; [exact Hd | lia | exact Hd | lia].
Qed.

(** Bicyclic monoid cancellation laws:
    - [k <= j -> Next_idx j (Fresh_idx k A) ~= Next_idx (j - k) A]
    - [j <= k -> Next_idx j (Fresh_idx k A) ~= Fresh_idx (k - j) A]
    - [Next_idx m (Fresh_idx m A) ~= A] ([Fresh_idx m] is full and faithful!). *)
Theorem bicyclic_cancel_ge : forall j k A,
  k <= j -> NatIso (Next_idx j (Fresh_idx k A)) (Next_idx (j - k) A).
Proof.
  intros j k A Hkj; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; simpl; f_equal; lia.
Qed.

Theorem bicyclic_cancel_le : forall j k A,
  j <= k -> NatIso (Next_idx j (Fresh_idx k A)) (Fresh_idx (k - j) A).
Proof.
  intros j k A Hjk; eapply nat_iso_trans; [apply nat_iso_sym, Precomp_comp_iso |].
  apply Precomp_ext_iso; intros [i n]; simpl; f_equal; lia.
Qed.

Corollary bicyclic_next_fresh_id : forall m A,
  NatIso (Next_idx m (Fresh_idx m A)) A.
Proof.
  intros m A.
  eapply nat_iso_trans; [apply bicyclic_cancel_ge; lia |].
  replace (m - m) with 0 by lia.
  eapply nat_iso_trans; [| apply Precomp_id_iso].
  apply Precomp_ext_iso; intros [i n]; simpl; f_equal; lia.
Qed.

(** Explicit witness of non-commutativity in the reverse order:
    [(Fresh_idx 1 (Next_idx 1 A))(i, 0) = A(i, 1)], NOT [A(i, 0)]! *)
Lemma fresh_next_at_zero : forall (A : ModeM) (i : D),
  psh_ty (Fresh_idx 1 (Next_idx 1 A)) (i, 0) = psh_ty A (i, 1).
Proof.
  reflexivity.
Qed.

(** Finite-depth stabilization: for all [n <= m],
    [(Fresh_idx m A)(i, n)] coincides with [(Box_idx A)(i, n)] = [A(i, 0)]. *)
Theorem finite_depth_stabilization : forall (m : nat) (A : ModeM) (i : D) (n : nat),
  n <= m -> psh_ty (Fresh_idx m A) (i, n) = psh_ty (Box_idx A) (i, n).
Proof.
  intros m A i n Hle; unfold Fresh_idx, Box_idx, Precomp; simpl.
  replace (n - m) with 0 by lia; reflexivity.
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
  apply Precomp_ext_iso; intros [i n]; simpl; f_equal; lia.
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
  assert (Hfrom : forall s : D * nat, unit -> psh_ty (Next_idx (S j) (Sharp_idx A)) s).
  { intros [i n] _; unfold Next_idx, Sharp_idx, Precomp, Codisc_idx_LM; simpl.
    replace (n + S j) with (S (n + j)) by lia; exact tt. }
  refine {|
    iso_to := @Build_NatTrans DNPreorder (Next_idx (S j) (Sharp_idx A)) (PshTerminal DNPreorder)
                (fun _ _ => tt) (fun _ _ _ _ => I) (fun _ _ _ _ => I);
    iso_from := @Build_NatTrans DNPreorder (PshTerminal DNPreorder) (Next_idx (S j) (Sharp_idx A))
                  Hfrom _ _
  |}.
  - intros [i n] _ _ _; unfold Next_idx, Sharp_idx, Precomp, Codisc_idx_LM; simpl.
    destruct (n + S j) eqn:E; [lia | exact I].
  - intros [i1 n1] [i2 n2] [Hd Hn] _; unfold Next_idx, Sharp_idx, Precomp, Codisc_idx_LM; simpl.
    destruct (n2 + S j) eqn:E; [lia | exact I].
  - intros [i n] []; exact I.
  - intros [i n] x; unfold Next_idx, Sharp_idx, Precomp, Codisc_idx_LM in *; simpl in *.
    destruct (n + S j) eqn:E; [lia | exact I].
Qed.

(** Canonical 2-Cell Filtration on [ModeM]:
    [Box_tot A => Box_idx A => Fresh_idx (S m) A => Fresh_idx m A => A => Next_idx m A => Next_idx (S m) A]
    and [A => Sharp_idx A], [A => Open_idx1 A]. *)

Definition counit_box_lvl (A : ModeM) : NatTrans (Box_lvl A) A.
Proof.
  refine (@Build_NatTrans DNPreorder (Box_lvl A) A
    (fun s sec => lim_sec A (snd s) sec (fst s)) _ _).
  - intros [i n] s1 s2 Hs; exact (Hs i).
  - intros [i1 n1] [i2 n2] [Hd Hn] sec; simpl.
    eapply psh_eqv_trans.
    + apply psh_eqv_sym, (psh_act_comp DNPreorder A (i1, n1) (i1, n2) (i2, n2)
        (conj (d_le_refl i1) Hn) (conj Hd (Nat.le_refl n2)) (conj Hd Hn)).
    + apply (lim_coh A n2 _ i1 i2 Hd).
Defined.

Definition counit_box_tot_to_box_idx (A : ModeM) : NatTrans (Box_tot A) (Box_idx A) :=
  counit_box_lvl (Box_idx A).

Definition nt_box_to_fresh (m : nat) (A : ModeM) : NatTrans (Box_idx A) (Fresh_idx m A).
Proof.
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition nt_fresh_step (m : nat) (A : ModeM) : NatTrans (Fresh_idx (S m) A) (Fresh_idx m A).
Proof.
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition counit_fresh_idx (m : nat) (A : ModeM) : NatTrans (Fresh_idx m A) A.
Proof.
  eapply nt_comp; [apply (iso_to _ _ (Precomp_id_iso A)) |].
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition unit_next_idx (m : nat) (A : ModeM) : NatTrans A (Next_idx m A).
Proof.
  eapply nt_comp; [| apply (iso_from _ _ (Precomp_id_iso A))].
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition nt_next_step (m : nat) (A : ModeM) : NatTrans (Next_idx m A) (Next_idx (S m) A).
Proof.
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition unit_open_idx1 (A : ModeM) : NatTrans A (Open_idx1 A).
Proof.
  eapply nt_comp; [| apply (iso_from _ _ (Precomp_id_iso A))].
  apply Precomp_le_nt; intros [i n]; split; [apply d_le_refl | lia].
Defined.

Definition unit_sharp_idx (A : ModeM) : NatTrans A (Sharp_idx A).
Proof.
  refine {|
    nt_map := fun s =>
      match snd s as n return (psh_ty A (fst s, n) -> psh_ty (Sharp_idx A) (fst s, n)) with
      | 0 => fun x => x
      | S _ => fun _ => tt
      end
  |}.
  - intros [i [|n]] x y Hxy; simpl; [exact Hxy | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] x; simpl; try exact I; try (exfalso; lia).
    apply psh_eqv_refl.
Defined.

Definition sharp_idx_nt {A B : ModeM} (f : NatTrans A B) :
  NatTrans (Sharp_idx A) (Sharp_idx B).
Proof.
  refine {|
    nt_map := fun s =>
      match snd s as n return (psh_ty (Sharp_idx A) (fst s, n) -> psh_ty (Sharp_idx B) (fst s, n)) with
      | 0 => fun x => nt_map f (fst s, 0) x
      | S _ => fun _ => tt
      end
  |}.
  - intros [i [|n]] x y Hxy; simpl; [apply (nt_proper _ _ f (i, 0)); exact Hxy | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] x; simpl; try exact I; try (exfalso; lia).
    apply (nt_nat _ _ f (i1, 0) (i2, 0) (conj Hd (Nat.le_refl 0))).
Defined.

(** ** 8. Full Orthogonal 2-Axis Commutativity: [mu_lvl o nu_idx ~= nu_idx o mu_lvl] *)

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

(** Translation invariance of the [lc]-boundary closed modality [Sharp_idx]! *)
Theorem comm_sh_sharp_idx : forall k A,
  NatIso (Sh_lvl k (Sharp_idx A)) (Sharp_idx (Sh_lvl k A)).
Proof.
  intros k A.
  refine {|
    iso_to := @Build_NatTrans DNPreorder (Sh_lvl k (Sharp_idx A)) (Sharp_idx (Sh_lvl k A))
      (fun s =>
        match snd s as n return
          (psh_ty (Sh_lvl k (Sharp_idx A)) (fst s, n) ->
           psh_ty (Sharp_idx (Sh_lvl k A)) (fst s, n))
        with 0 => fun x => x | S _ => fun _ => tt end) _ _;
    iso_from := @Build_NatTrans DNPreorder (Sharp_idx (Sh_lvl k A)) (Sh_lvl k (Sharp_idx A))
      (fun s =>
        match snd s as n return
          (psh_ty (Sharp_idx (Sh_lvl k A)) (fst s, n) ->
           psh_ty (Sh_lvl k (Sharp_idx A)) (fst s, n))
        with 0 => fun x => x | S _ => fun _ => tt end) _ _
  |}.
  - intros [i [|n]] x y Hxy; simpl; [exact Hxy | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] x; simpl; try exact I; try (exfalso; lia); apply psh_eqv_refl.
  - intros [i [|n]] x y Hxy; simpl; [exact Hxy | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] x; simpl; try exact I; try (exfalso; lia); apply psh_eqv_refl.
  - intros [i [|n]] x; simpl; [apply psh_eqv_refl | exact I].
  - intros [i [|n]] x; simpl; [apply psh_eqv_refl | exact I].
Qed.

(** Master Lemma for [Box_lvl] commuting with ANY index-only endomap [g : nat -> nat]! *)
Lemma comm_box_lvl_idx_map : forall (g : MonotoneMap NatPreorder NatPreorder) (A : ModeM),
  let mg : MonotoneMap DNPreorder DNPreorder :=
    {| mm_fn := fun s => (fst s, mm_fn g (snd s));
       mm_mono := fun s1 s2 H => conj (proj1 H) (mm_mono g _ _ (proj2 H)) |}
  in
  NatIso (Box_lvl (Precomp mg A)) (Precomp mg (Box_lvl A)).
Proof.
  intros g A mg.
  refine {|
    iso_to := @Build_NatTrans DNPreorder (Box_lvl (Precomp mg A)) (Precomp mg (Box_lvl A))
      (fun s sec => {|
        lim_sec := fun j => lim_sec (Precomp mg A) (snd s) sec j;
        lim_coh := fun j1 j2 Hd => lim_coh (Precomp mg A) (snd s) sec j1 j2 Hd
      |})
      (fun s s1 s2 Hs j => Hs j)
      (fun s1 s2 H sec j => psh_eqv_refl DNPreorder A _ _);
    iso_from := @Build_NatTrans DNPreorder (Precomp mg (Box_lvl A)) (Box_lvl (Precomp mg A))
      (fun s sec => {|
        lim_sec := fun j => lim_sec A (mm_fn g (snd s)) sec j;
        lim_coh := fun j1 j2 Hd => lim_coh A (mm_fn g (snd s)) sec j1 j2 Hd
      |})
      (fun s s1 s2 Hs j => Hs j)
      (fun s1 s2 H sec j => psh_eqv_refl DNPreorder A _ _)
  |}; intros [i n] sec j; simpl; apply psh_eqv_refl.
Defined.

Theorem comm_box_lvl_next_idx : forall m A,
  NatIso (Box_lvl (Next_idx m A)) (Next_idx m (Box_lvl A)).
Proof.
  intros m A.
  exact (comm_box_lvl_idx_map
    {| mm_fn := fun n => n + m; mm_mono := fun n1 n2 H => Nat.add_le_mono_r n1 n2 m H |} A).
Qed.

Theorem comm_box_lvl_fresh_idx : forall m A,
  NatIso (Box_lvl (Fresh_idx m A)) (Fresh_idx m (Box_lvl A)).
Proof.
  intros m A.
  exact (comm_box_lvl_idx_map
    {| mm_fn := fun n => n - m; mm_mono := fun n1 n2 H => Nat.sub_le_mono_r n1 n2 m H |} A).
Qed.

Theorem comm_box_lvl_box_idx : forall A,
  NatIso (Box_lvl (Box_idx A)) (Box_idx (Box_lvl A)).
Proof.
  intros A.
  exact (comm_box_lvl_idx_map
    {| mm_fn := fun _ => 0; mm_mono := fun _ _ _ => Nat.le_refl 0 |} A).
Qed.

Theorem comm_box_lvl_sharp_idx : forall A,
  NatIso (Box_lvl (Sharp_idx A)) (Sharp_idx (Box_lvl A)).
Proof.
  intros A.
  refine {|
    iso_to := @Build_NatTrans DNPreorder (Box_lvl (Sharp_idx A)) (Sharp_idx (Box_lvl A))
      (fun s =>
        match snd s as n return
          (psh_ty (Box_lvl (Sharp_idx A)) (fst s, n) ->
           psh_ty (Sharp_idx (Box_lvl A)) (fst s, n))
        with
        | 0 => fun sec => {| lim_sec := fun j => lim_sec (Sharp_idx A) 0 sec j;
                             lim_coh := fun j1 j2 Hd => lim_coh (Sharp_idx A) 0 sec j1 j2 Hd |}
        | S _ => fun _ => tt
        end) _ _;
    iso_from := @Build_NatTrans DNPreorder (Sharp_idx (Box_lvl A)) (Box_lvl (Sharp_idx A))
      (fun s =>
        match snd s as n return
          (psh_ty (Sharp_idx (Box_lvl A)) (fst s, n) ->
           psh_ty (Box_lvl (Sharp_idx A)) (fst s, n))
        with
        | 0 => fun sec => {| lim_sec := fun j => lim_sec A 0 sec j;
                             lim_coh := fun j1 j2 Hd => lim_coh A 0 sec j1 j2 Hd |}
        | S n => fun _ => {| lim_sec := fun _ => tt; lim_coh := fun _ _ _ => I |}
        end) _ _
  |}.
  - intros [i [|n]] s1 s2 Hs; simpl; [exact Hs | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] sec; simpl; try exact I; try (exfalso; lia).
    intros j; apply psh_eqv_refl.
  - intros [i [|n]] s1 s2 Hs j; simpl; [exact (Hs j) | exact I].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] sec j; simpl; try exact I; try (exfalso; lia).
    apply psh_eqv_refl.
  - intros [i [|n]] sec; simpl; [intros j; apply psh_eqv_refl | exact I].
  - intros [i [|n]] sec j; simpl; [apply psh_eqv_refl | exact I].
Qed.

(** ** 9. Artin Gluing Open/Closed Fracture Square on [ModeM]
    Every [A : ModeM] is canonically the pullback of its [lc]-boundary closed
    component [Sharp_idx A] (at [n = 0]) and its binder-interior open component
    [Open_idx1 A] (at [n >= 1]) over the gluing corner [Sharp_idx (Open_idx1 A)]. *)

Definition fracture_left (A : ModeM) :
  NatTrans (Sharp_idx A) (Sharp_idx (Open_idx1 A)) :=
  sharp_idx_nt (unit_open_idx1 A).

Definition fracture_right (A : ModeM) :
  NatTrans (Open_idx1 A) (Sharp_idx (Open_idx1 A)) :=
  unit_sharp_idx (Open_idx1 A).

Definition FracturePullback (A : ModeM) : ModeM :=
  PshPullback (fracture_left A) (fracture_right A).

Theorem artin_gluing_fracture_iso : forall A : ModeM,
  NatIso A (FracturePullback A).
Proof.
  intros A.
  assert (H01 : forall i, po_le DNPreorder (i, 0) (i, 1))
    by (intros i; split; [apply d_le_refl | lia]).
  assert (Hto_coh : forall s (x : psh_ty A s),
    psh_eqv (Sharp_idx (Open_idx1 A)) s
      (nt_map (fracture_left A) s (nt_map (unit_sharp_idx A) s x))
      (nt_map (fracture_right A) s (nt_map (unit_open_idx1 A) s x))).
  { intros [i [|n]] x; simpl; [apply psh_eqv_refl | exact I]. }
  refine {|
    iso_to := @Build_NatTrans DNPreorder A (FracturePullback A)
      (fun s x => {|
        pb_fst := nt_map (unit_sharp_idx A) s x;
        pb_snd := nt_map (unit_open_idx1 A) s x;
        pb_coh := Hto_coh s x
      |}) _ _;
    iso_from := @Build_NatTrans DNPreorder (FracturePullback A) A
      (fun s u =>
        match snd s as n return
          (PullbackCarrier (fracture_left A) (fracture_right A) (fst s, n) ->
           psh_ty A (fst s, n))
        with
        | 0 => fun u0 => pb_fst _ _ (fst s, 0) u0
        | S n => fun uS => pb_snd _ _ (fst s, S n) uS
        end u) _ _
  |}.
  - intros [i [|n]] x y Hxy; simpl; split;
      [apply (nt_proper _ _ (unit_sharp_idx A) (i, 0)); exact Hxy
      | apply (nt_proper _ _ (unit_open_idx1 A) (i, 0)); exact Hxy
      | exact I
      | apply (nt_proper _ _ (unit_open_idx1 A) (i, S n)); exact Hxy].
  - intros s1 s2 H x; simpl; split; [apply nt_nat | apply nt_nat].
  - intros [i [|n]] u v [H1 H2]; simpl in *; [exact H1 | exact H2].
  - intros [i1 [|n1]] [i2 [|n2]] [Hd Hn] u; simpl in *; try (exfalso; lia).
    + apply psh_act_proper, psh_eqv_refl.
    + pose proof (pb_coh _ _ (i1, 0) u) as Hcoh; simpl in Hcoh.
      assert (H1S : 1 <= S n2) by lia.
      eapply psh_eqv_trans.
      * apply psh_eqv_sym, (psh_act_comp DNPreorder A (i1, 0) (i1, 1) (i2, S n2)
          (H01 i1) (conj Hd H1S) (conj Hd Hn)).
      * apply psh_act_proper; exact Hcoh.
    + apply psh_act_proper, psh_eqv_refl.
  - intros [i [|n]] u; simpl.
    + split; [apply psh_eqv_refl | exact (pb_coh _ _ (i, 0) u)].
    + split; [exact I | apply (psh_act_id DNPreorder A (i, S n))].
  - intros [i [|n]] x; simpl.
    + apply psh_eqv_refl.
    + apply (psh_act_id DNPreorder A (i, S n)).
Qed.
