-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Confinement

/-!
# A lower bound on the Gibbs state

If `a ≤ H ≤ b` in the sense of quadratic forms and `dim E ≤ 2ⁿ`, then for `β ≥ 0` the Gibbs state
satisfies `σ_β ≥ e^{-(n log 2 + β (b - a))}`. Indeed the spectrum of `H` lies in `[a, b]`, so
`e^{-β b} ≤ e^{-β H} ≤ e^{-β a}` by the functional calculus. Taking traces, the partition function
`Z = Tr e^{-β H}` is a positive real number at most `dim E · e^{-β a} ≤ 2ⁿ e^{-β a}`, and therefore
`σ_β = Z⁻¹ e^{-β H} ≥ e^{-β b} / (2ⁿ e^{-β a})`. On the zero space both sides vanish.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- For self-adjoint operators the operator order is the order of quadratic forms. -/
lemma h12_le_iff_form {T S : E →L[ℂ] E} (hT : IsSelfAdjoint T) (hS : IsSelfAdjoint S) :
    T ≤ S ↔ ∀ x : E, RCLike.re ⟪T x, x⟫_ℂ ≤ RCLike.re ⟪S x, x⟫_ℂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  simp only [hS.sub hT, true_and, ContinuousLinearMap.reApplyInnerSelf_apply,
    sub_apply, inner_sub_left, map_sub, sub_nonneg]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The quadratic form of a real multiple of the identity. -/
lemma h12_form_algebraMap (r : ℝ) (x : E) :
    RCLike.re ⟪(algebraMap ℝ (E →L[ℂ] E) r) x, x⟫_ℂ = r * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

omit [FiniteDimensional ℂ E] in
lemma h12_isSelfAdjoint_algebraMap (r : ℝ) : IsSelfAdjoint (algebraMap ℝ (E →L[ℂ] E) r) :=
  IsSelfAdjoint.algebraMap _ (.all r)

omit [FiniteDimensional ℂ E] in
/-- An upper quadratic-form bound bounds the spectrum from above. -/
lemma h12_spectrum_le (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {b : ℝ}
    (hhi : ∀ x : E, RCLike.re ⟪H x, x⟫_ℂ ≤ b * ‖x‖ ^ 2) : ∀ t ∈ spectrum ℝ H, t ≤ b := by
  refine (le_algebraMap_iff_spectrum_le hH).1
    ((h12_le_iff_form hH (h12_isSelfAdjoint_algebraMap b)).2 fun x => ?_)
  rw [h12_form_algebraMap]
  exact hhi x

omit [FiniteDimensional ℂ E] in
/-- A lower quadratic-form bound bounds the spectrum from below. -/
lemma h12_spectrum_ge (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {a : ℝ}
    (hlo : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ) : ∀ t ∈ spectrum ℝ H, a ≤ t := by
  refine (algebraMap_le_iff_le_spectrum hH).1
    ((h12_le_iff_form (h12_isSelfAdjoint_algebraMap a) hH).2 fun x => ?_)
  rw [h12_form_algebraMap]
  exact hlo x

/-- For `β ≥ 0` and `H ≤ b`: `e^{-β b} ≤ e^{-β H}`. -/
lemma h12_algebraMap_le_gibbsWeight (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {β b : ℝ}
    (hβ : 0 ≤ β) (hb : ∀ t ∈ spectrum ℝ H, t ≤ b) :
    algebraMap ℝ (E →L[ℂ] E) (Real.exp (-β * b)) ≤ gibbsWeight β H :=
  algebraMap_le_cfc _ _ H
    (fun t ht => Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hb t ht) hβ]))
    (cf_continuousOn _ H) hH

/-- For `β ≥ 0` and `a ≤ H`: `e^{-β H} ≤ e^{-β a}`. -/
lemma h12_gibbsWeight_le_algebraMap (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {β a : ℝ}
    (hβ : 0 ≤ β) (ha : ∀ t ∈ spectrum ℝ H, a ≤ t) :
    gibbsWeight β H ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp (-β * a)) :=
  cfc_le_algebraMap _ _ H
    (fun t ht => Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (ha t ht) hβ]))
    (cf_continuousOn _ H) hH

omit [CompleteSpace E] in
/-- The trace of a real multiple of the identity, as a real number. -/
lemma h12_tr_algebraMap_real (r : ℝ) :
    tr (algebraMap ℝ (E →L[ℂ] E) r) = ((r * Module.finrank ℂ E : ℝ) : ℂ) := by
  rw [cf_tr_algebraMap]
  push_cast
  rfl

/-- The partition function is a positive real number at most `dim E · e^{-β a}`. -/
lemma h12_tr_gibbs_bounds [Nontrivial E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {β a b : ℝ}
    (hβ : 0 ≤ β) (ha : ∀ t ∈ spectrum ℝ H, a ≤ t) (hb : ∀ t ∈ spectrum ℝ H, t ≤ b) :
    ∃ r : ℝ, tr (gibbsWeight β H) = r ∧ 0 < r ∧
      r ≤ Real.exp (-β * a) * Module.finrank ℂ E := by
  have h1 := cf_tr_mono (h12_algebraMap_le_gibbsWeight H hH hβ hb)
  have h2 := cf_tr_mono (h12_gibbsWeight_le_algebraMap H hH hβ ha)
  rw [h12_tr_algebraMap_real, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
  refine ⟨(tr (gibbsWeight β H)).re, Complex.ext (Complex.ofReal_re _).symm ?_, ?_, h2.1⟩
  · rw [Complex.ofReal_im]
    exact h1.2.symm
  · exact lt_of_lt_of_le
      (mul_pos (Real.exp_pos _) (Nat.cast_pos.2 Module.finrank_pos)) h1.1

omit [FiniteDimensional ℂ E] in
/-- The quadratic form of the Gibbs state is that of the Gibbs weight divided by `Z`. -/
lemma h12_form_gibbsState (H : E →L[ℂ] E) {β r : ℝ} (hr : tr (gibbsWeight β H) = r) (x : E) :
    RCLike.re ⟪gibbsState β H x, x⟫_ℂ = r⁻¹ * RCLike.re ⟪gibbsWeight β H x, x⟫_ℂ := by
  rw [gibbsState, hr, ← Complex.ofReal_inv, smul_apply, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- The scalar inequality `e^{-(n log 2 + β (b - a))} r ≤ e^{-β b}` for `r ≤ 2ⁿ e^{-β a}`. -/
lemma h12_scalar (n : ℕ) {β a b r : ℝ} (hr : r ≤ Real.exp (-β * a) * 2 ^ n) :
    Real.exp (-(n * Real.log 2 + β * (b - a))) * r ≤ Real.exp (-β * b) := by
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  calc Real.exp (-(n * Real.log 2 + β * (b - a))) * r
      ≤ Real.exp (-(n * Real.log 2 + β * (b - a))) * (Real.exp (-β * a) * 2 ^ n) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    _ = Real.exp (-β * b) := by
        rw [h2, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- **Lower bound on the Gibbs state.** If `a ≤ H ≤ b` as quadratic forms and `dim E ≤ 2ⁿ`, then
for `β ≥ 0`, `⟨σ_β x, x⟩ ≥ e^{-(n log 2 + β (b - a))} ‖x‖²`. -/
theorem app_b_gibbs_lower_proof (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (β a b : ℝ) (hβ : 0 ≤ β)
    (hlo : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ)
    (hhi : ∀ x : E, RCLike.re ⟪H x, x⟫_ℂ ≤ b * ‖x‖ ^ 2) (x : E) :
    Real.exp (-(n * Real.log 2 + β * (b - a))) * ‖x‖ ^ 2 ≤ RCLike.re ⟪gibbsState β H x, x⟫_ℂ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim x 0]
  have ha := h12_spectrum_ge H hH hlo
  have hb := h12_spectrum_le H hH hhi
  obtain ⟨r, hr, hpos, hle⟩ := h12_tr_gibbs_bounds H hH hβ ha hb
  have hdimR : (Module.finrank ℂ E : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hdim
  have hr2 : r ≤ Real.exp (-β * a) * 2 ^ n :=
    hle.trans (mul_le_mul_of_nonneg_left hdimR (Real.exp_pos _).le)
  have hw : Real.exp (-β * b) * ‖x‖ ^ 2 ≤ RCLike.re ⟪gibbsWeight β H x, x⟫_ℂ := by
    have := (h12_le_iff_form (h12_isSelfAdjoint_algebraMap _) (cfc_predicate _ _)).1
      (h12_algebraMap_le_gibbsWeight H hH hβ hb) x
    rwa [h12_form_algebraMap] at this
  have hc := h12_scalar n (b := b) hr2
  rw [h12_form_gibbsState H hr]
  calc Real.exp (-(n * Real.log 2 + β * (b - a))) * ‖x‖ ^ 2
      = r⁻¹ * ((Real.exp (-(n * Real.log 2 + β * (b - a))) * r) * ‖x‖ ^ 2) := by
        field_simp
    _ ≤ r⁻¹ * (Real.exp (-β * b) * ‖x‖ ^ 2) := by gcongr
    _ ≤ r⁻¹ * RCLike.re ⟪gibbsWeight β H x, x⟫_ℂ := by gcongr

end PassiveMemory
