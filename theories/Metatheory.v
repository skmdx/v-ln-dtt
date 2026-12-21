From Stdlib Require Import List.
From VLN Require Export Torsor Syntax Reduction Levels Typing Modalities.
Import ListNotations.

(** The syntax presheaf retains proofs of scope in its fibres. Equality
    compares only terms, so weakening acts by identity on representatives. *)
Definition Scoped (s : D * nat) :=
  { t : tm | wf_raw t /\ lvl_below (fst s) t /\ lc_at (snd s) t }.

Definition scope_act s s' (h : dn_le s s') (u : Scoped s) : Scoped s' :=
  exist _ (proj1_sig u)
    (conj (proj1 (proj2_sig u))
      (conj (lvl_below_mono _ _ _ (proj1 (proj2 (proj2_sig u))) (proj1 h))
            (lc_at_mono _ _ _ (proj2 (proj2 (proj2_sig u))) (proj2 h)))).

Definition SyntaxModeM : ModeM.
Proof.
  refine (@Build_Psh DNPreorder Scoped
    (fun _ u v => proj1_sig u = proj1_sig v) _ _ _ scope_act _ _ _);
    intros; simpl in *; congruence.
Defined.

Theorem box_idx_syntax i n t :
  (exists u : psh_ty (Box_idx SyntaxModeM) (i,n), proj1_sig u = t) <->
  wf_raw t /\ lvl_below i t /\ lc_at 0 t.
Proof.
  split; [intros [u <-]; exact (proj2_sig u)|].
  intros W; exists (exist _ t W); reflexivity.
Qed.

(** Every two coordinates have a common upper bound. Coherence therefore
    forces all representatives of a section to be literally the same term. *)
Definition Templates n := Sections (Precomp (mm_slice n) SyntaxModeM).
Lemma template_constant n (s : Templates n) i j :
  proj1_sig (sec s i) = proj1_sig (sec s j).
Proof.
  transitivity (proj1_sig (sec s (d_max i j))).
  - exact (sec_coh s _ _ (d_max_le_l i j)).
  - symmetry; exact (sec_coh s _ _ (d_max_le_r i j)).
Qed.
Definition template n t (W : wf_raw t) (F : pfree t) (C : lc_at n t) : Templates n.
Proof.
  refine (@Build_Sections DPreorder (Precomp (mm_slice n) SyntaxModeM)
    (fun i => exist _ t (conj W (conj (pfree_lvl_below i t F) C))) _).
  intros; reflexivity.
Defined.
Lemma template_scope n (s : Templates n) i :
  let t := proj1_sig (sec s i) in wf_raw t /\ pfree t /\ lc_at n t.
Proof.
  cbn zeta; split; [exact (proj1 (proj2_sig (sec s i)))|].
  split; [|exact (proj2 (proj2 (proj2_sig (sec s i))))].
  apply lvl_below_all_pfree; intro j; rewrite (template_constant n s i j).
  exact (proj1 (proj2 (proj2_sig (sec s j)))).
Qed.

Theorem box_lvl_syntax i n t :
  (exists s : psh_ty (Box_lvl SyntaxModeM) (i,n), proj1_sig (sec s i) = t) <->
  wf_raw t /\ pfree t /\ lc_at n t.
Proof.
  split; [intros [s <-]; exact (template_scope n s i)|].
  intros [W [F C]]; exists (template n t W F C); reflexivity.
Qed.
Theorem box_tot_syntax i n t :
  (exists s : psh_ty (Box_tot SyntaxModeM) (i,n), proj1_sig (sec s i) = t) <->
  wf_raw t /\ pfree t /\ lc_at 0 t.
Proof. exact (box_lvl_syntax i 0 t). Qed.
Theorem template_unique i n (s u : psh_ty (Box_lvl SyntaxModeM) (i,n)) :
  proj1_sig (sec s i) = proj1_sig (sec u i) <->
  psh_eqv (Box_lvl SyntaxModeM) (i,n) s u.
Proof.
  split; [intros E j|intros E; apply (E i)].
  change (proj1_sig (sec s j) = proj1_sig (sec u j)).
  exact (eq_trans (template_constant n s j i) (eq_trans E (template_constant n u i j))).
Qed.

(** A typing derivation supplies a representative in the corresponding
    fibre. Membership itself asserts raw well-formedness and scope. *)
Theorem typed_syntax G d i n t T : HasType G d i n t T ->
  exists u : psh_ty SyntaxModeM (i,n), proj1_sig u = t.
Proof.
  intros M; destruct (term_scope _ _ _ _ _ _ M) as [W [C L]].
  exists (exist _ t (conj W (conj L C))); reflexivity.
Qed.
Theorem lc_payload G i n t T : HasType G [] i 0 t T ->
  exists u : psh_ty (Box_idx SyntaxModeM) (i,n), proj1_sig u = t.
Proof. apply typed_syntax. Qed.
Theorem typed_template d i n t T : HasType lctx_emp d i n t T ->
  exists u : psh_ty (Box_lvl SyntaxModeM) (i,n), proj1_sig (sec u i) = t.
Proof.
  intros M; apply box_lvl_syntax; destruct (term_scope _ _ _ _ _ _ M) as [W [C L]].
  eauto using hastype_emp_pfree.
Qed.
Theorem unbox_payload i n t T : HasType lctx_emp [] d0 0 t T ->
  exists u : psh_ty (Box_tot SyntaxModeM) (i,n), proj1_sig (sec u i) = t.
Proof. intros M; exact (typed_template _ _ _ _ _ (basepoint_independent _ _ _ _ _ M i)). Qed.

(** Closure of the exported development. *)
Print Assumptions d_ordered_z_torsor.
Print Assumptions d_diff_shift_both.
Print Assumptions monus_galois.
Print Assumptions mk_pi_assoc.
Print Assumptions lift_lvl_lift_idx_comm.
Print Assumptions subst_subst_idx.
Print Assumptions subst_lvl_par_subst_idx_comm.
Print Assumptions open_close_id.
Print Assumptions close_open_id.
Print Assumptions pstep_triangle.
Print Assumptions msteps_confluence.
Print Assumptions conv_iff_joinable.
Print Assumptions conv_lvl_inj.
Print Assumptions conv_uop_inj.
Print Assumptions conv_u_inj.
Print Assumptions conv_levellt_inj.
Print Assumptions conv_succ_inj.
Print Assumptions conv_lvl_pi_absurd.
Print Assumptions conv_lvl_uop_absurd.
Print Assumptions conv_uop_pi_absurd.
Print Assumptions conv_u_pi_absurd.
Print Assumptions conv_pi_inj.
Print Assumptions apply_at_conv.
Print Assumptions step_conv.
Print Assumptions wfctx_length.
Print Assumptions hastype_wfctx.
Print Assumptions hastype_wf_raw.
Print Assumptions hastype_lc_lvl.
Print Assumptions hastype_emp_pfree.
Print Assumptions basepoint_independent.
Print Assumptions Typing_mor.
Print Assumptions Typing_ren_idx.
Print Assumptions Typing_subst_idx.
Print Assumptions hastype_weaken_idx.
Print Assumptions hastype_weaken_idx_tele.
Print Assumptions hastype_sub_idx.
Print Assumptions hastype_sub_idx_tele.
Print Assumptions hastype_tconcat.
Print Assumptions hastype_pi_act.
Print Assumptions hastype_mk_pi.
Print Assumptions hastype_weaken_lvl.
Print Assumptions hastype_shift_lvl.
Print Assumptions Typing_subst_lvl_par.
Print Assumptions hastype_sub_lvl.
Print Assumptions hastype_open.
Print Assumptions hastype_close.
Print Assumptions open_close_typing.
Print Assumptions close_open_typing.
Print Assumptions typing_isomorphism.
Print Assumptions hastype_shift_iff.
Print Assumptions Typing_subst_idx_finite.
Print Assumptions Typing_subst_lvl_finite.
Print Assumptions type_validity.
Print Assumptions hastype_type_scope.
Print Assumptions lookup_lvl_scope.
Print Assumptions subject_reduction_pstep.
Print Assumptions subject_reduction_msteps.
Print Assumptions subject_reduction_step.
Print Assumptions hastype_apply_at.
Print Assumptions hastype_eta.
Print Assumptions hastype_eta_zero.
Print Assumptions eta_lift_zero.
Print Assumptions eta_codomain_zero.
Print Assumptions defeq_typed.
Print Assumptions defeq_beta.
Print Assumptions defeq_lc_epsilon.
Print Assumptions defeq_unbox_epsilon.
Print Assumptions defeq_eta_zero.
Print Assumptions I_poly_typed.
Print Assumptions Endo_typed.
Print Assumptions Endo_twice.
Print Assumptions lvl_normal.
Print Assumptions lvl_conv_eq.
Print Assumptions valid_zero.
Print Assumptions lvl_lt_irrefl.
Print Assumptions lvl_upper_bound.
Print Assumptions lvl_common.
Print Assumptions lvl_outer_bound.
Print Assumptions cumul_trans.
Print Assumptions cumul_u_inv.
Print Assumptions cumul_pi_inv.
Print Assumptions cumul_levellt_inv.
Print Assumptions cumul_ren_idx.
Print Assumptions cumul_subst_idx.
Print Assumptions cumul_weaken_lvl.
Print Assumptions cumul_shift_lvl.
Print Assumptions cumul_subst_lvl_par.
Print Assumptions hastype_levellt_iff.
Print Assumptions nonfibrant_levellt.
Print Assumptions inhabited_levellt.
Print Assumptions no_level_codomain.
Print Assumptions no_self_universe.
Print Assumptions lim_lt_lim.
Print Assumptions lim_plus_lt_next.
Print Assumptions nat_lvl_lt_omega.
Print Assumptions usort_in_usort.
Print Assumptions cumul_strict.
Print Assumptions cumul_zero_any.
Print Assumptions univ_succ_poly.
Print Assumptions eta_cumul_codomain.
Print Assumptions Id_poly_ty_typed.
Print Assumptions I_poly_bounded_typed.
Print Assumptions I_poly_omega_typed.
Print Assumptions I_poly_self_app.
Print Assumptions I_poly_omega_self_app.
Print Assumptions hastype_open_lvl.
Print Assumptions adj_delta_glob_idx.
Print Assumptions adj_delta_glob_lvl.
Print Assumptions adj_sh_lvl.
Print Assumptions adj_next_fresh_idx.
Print Assumptions box_idx_idemp.
Print Assumptions box_lvl_idemp.
Print Assumptions box_tot_idemp.
Print Assumptions SyntaxModeM.
Print Assumptions box_idx_syntax.
Print Assumptions box_lvl_syntax.
Print Assumptions box_tot_syntax.
Print Assumptions template_constant.
Print Assumptions template_unique.
Print Assumptions typed_syntax.
Print Assumptions lc_payload.
Print Assumptions typed_template.
Print Assumptions unbox_payload.
