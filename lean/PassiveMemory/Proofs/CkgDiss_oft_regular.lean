-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Spectral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Regularity of the operator Fourier transform

For `β > 0` and self-adjoint `H`, the operator Fourier transform
`Â(ω) = (2π)^{-1/2} ∫ e^{-iωt} f(t) e^{itH} A e^{-itH} dt` is continuous in `ω`, is bounded by
`‖A‖ ‖f‖₁ (2π)^{-1/2}`, and `γ(ω) ‖Â(ω)‖` is integrable for `γ ∈ {γ_G, γ_M}`.

The bound follows from `‖e^{-iωt}‖ = 1` and `‖A(t)‖ = ‖A‖`; continuity from dominated
convergence with the integrable bound `|f(t)| ‖A‖`; integrability from the frequency-mass
estimate (Corollary 5.4) with `n = 1`, `b = ε = ‖H‖` and `p = 1`, where the spectral projection
`1{H ≤ ‖H‖}` is the identity.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

/-- The phase factor `e^{-iωt}` has modulus one. -/
theorem k1_norm_phase (ω t : ℝ) : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
  rw [show -((ω : ℂ) * t * Complex.I) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is continuous in time. -/
theorem k1_continuous_heis (H S : E →L[ℂ] E) : Continuous fun t : ℝ => heis H S t := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold heis
  fun_prop

omit [FiniteDimensional ℂ E] in
/-- The integrand of the operator Fourier transform has norm `|f(t)| ‖A‖`. -/
theorem k1_norm_integrand {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (β ω t : ℝ) :
    ‖(Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t‖ =
      |ckgFilter β t| * ‖A‖ := by
  rw [norm_smul, norm_mul, k1_norm_phase, Complex.norm_real, Real.norm_eq_abs, norm_heis_eq hH,
    one_mul]

omit [FiniteDimensional ℂ E] in
/-- The operator Fourier transform is bounded by `‖A‖ ‖f‖₁ (2π)^{-1/2}`. -/
theorem k1_norm_oft_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (β ω : ℝ) :
    ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold oft filtTransform
  rw [norm_smul]
  have hc : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hI := norm_integral_le_integral_norm (μ := volume)
    (fun t : ℝ => (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t)
  simp only [k1_norm_integrand hH] at hI
  rw [integral_mul_const] at hI
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
  ring

omit [FiniteDimensional ℂ E] in
/-- For `β > 0` the operator Fourier transform is continuous in the frequency. -/
theorem k1_continuous_oft {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) {β : ℝ}
    (hβ : 0 < β) : Continuous fun ω => oft β H A ω := by
  have hf : Continuous fun t => ckgFilter β t := gaussFilter_continuous β
  have hheis := k1_continuous_heis H A
  have hbd : Integrable fun t => |ckgFilter β t| * ‖A‖ :=
    (gaussFilter_integrable β hβ).abs.mul_const _
  have hint : Continuous fun ω : ℝ =>
      ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t := by
    refine continuous_of_dominated (bound := fun t => |ckgFilter β t| * ‖A‖) (fun ω => ?_)
      (fun ω => Filter.Eventually.of_forall fun t => (k1_norm_integrand hH A β ω t).le)
      hbd (Filter.Eventually.of_forall fun t => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
          heis H A t).aestronglyMeasurable
    · fun_prop
  unfold oft filtTransform
  exact hint.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The energy of a self-adjoint `H` is at least `-‖H‖`: `-‖H‖ ‖v‖² ≤ Re ⟨v, H v⟩`. -/
theorem k1_energy_lower (H : E →L[ℂ] E) (v : E) :
    -(‖H‖ * ((1 : ℕ) : ℝ)) * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re := by
  have h1 : ‖⟪v, H v⟫_ℂ‖ ≤ ‖v‖ * ‖H v‖ := norm_inner_le_norm v (H v)
  have h2 : ‖H v‖ ≤ ‖H‖ * ‖v‖ := H.le_opNorm v
  have h3 : |(⟪v, H v⟫_ℂ).re| ≤ ‖⟪v, H v⟫_ℂ‖ := Complex.abs_re_le_norm _
  have h4 := neg_abs_le (⟪v, H v⟫_ℂ).re
  have h5 : ‖v‖ * ‖H v‖ ≤ ‖v‖ * (‖H‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
  rw [Nat.cast_one, mul_one]
  nlinarith

/-- For `β > 0`, self-adjoint `H` and `γ ∈ {γ_G, γ_M}`, the function `ω ↦ γ(ω) ‖Â(ω)‖` is
integrable (Corollary 5.4 with `n = 1`, `b = ε = ‖H‖`, `p = 1`). -/
theorem k1_integrable_gamma_norm (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Integrable (fun ω => γ ω * ‖oft β H A ω‖) := by
  have h := (cor_5_4_api H A hH 1 β ‖H‖ ‖H‖ 1 hβ (norm_nonneg H) (norm_nonneg H)
    (k1_energy_lower H) γ hγ (Or.inr rfl)).1
  have hP : specProj H (‖H‖ * ((1 : ℕ) : ℝ)) = 1 :=
    specProj_eq_one hH (by rw [Nat.cast_one, mul_one])
  simp only [hP, mul_one, Real.rpow_one] at h
  exact h

/-- Regularity of the operator Fourier transform: for `β > 0` and self-adjoint `H`, `Â(ω)` is
continuous in `ω`, bounded by `‖A‖ ‖f‖₁ (2π)^{-1/2}`, and `γ(ω) ‖Â(ω)‖` is integrable for
`γ ∈ {γ_G, γ_M}`. -/
theorem d55_oft_regular_pf (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Continuous (oft β H A) ∧
      (∀ ω, ‖oft β H A ω‖ ≤
        ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ∧
      Integrable (fun ω => γ ω * ‖oft β H A ω‖) :=
  ⟨k1_continuous_oft hH A hβ, fun ω => k1_norm_oft_le hH A β ω,
    k1_integrable_gamma_norm β hβ H A hH γ hγ⟩

end PassiveMemory
