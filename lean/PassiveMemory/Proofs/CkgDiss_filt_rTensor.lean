-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.GaussFilter
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The filtered transform commutes with `· ⊗ I` and with commutators

For a self-adjoint `H`, the Heisenberg evolution `t ↦ A(t)` is continuous with `‖A(t)‖ = ‖A‖`,
so the integrand `e^{-iωt} f(t) A(t)` of the operator Fourier transform is integrable (it is
bounded by `‖A‖ f(t)`). Hence every linear map `L` out of the (finite-dimensional) operator space
commutes with the filtered transform: `(L ∘ A)^(ω) = L (Â(ω))`. We apply this to `X ↦ φ(X)` and
to `X ↦ [D, φ(X)] P` for a star homomorphism `φ`, and then to `φ(X) = X ⊗ I` on `E ⊗ R`.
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

omit [FiniteDimensional ℂ E] in
/-- The Heisenberg evolution `t ↦ e^{itH} A e^{-itH}` is continuous. -/
theorem k6_heis_continuous (H A : E →L[ℂ] E) : Continuous (heis H A) := by
  have hU : Continuous fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) :=
    continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_exp_smul_const' (Complex.I • H) s).continuousAt
  have hV : Continuous fun s : ℝ => NormedSpace.exp ((-s) • (Complex.I • H)) :=
    hU.comp continuous_neg
  have h : heis H A = fun t : ℝ =>
      NormedSpace.exp (t • (Complex.I • H)) * A * NormedSpace.exp ((-t) • (Complex.I • H)) :=
    funext (heis_eq H A)
  rw [h]
  exact (hU.mul continuous_const).mul hV

/-- The Gaussian filter is continuous. -/
theorem k6_filter_continuous (β : ℝ) : Continuous (ckgFilter β) := by
  unfold ckgFilter
  fun_prop

/-- The Gaussian filter is nonnegative. -/
theorem k6_filter_nonneg (β t : ℝ) : 0 ≤ ckgFilter β t := by
  unfold ckgFilter
  positivity

/-- The scalar factor `e^{-iωt} f(t)` has modulus `f(t)`. -/
theorem k6_factor_norm (β ω t : ℝ) :
    ‖Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)‖ = ckgFilter β t := by
  have h1 : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, h1, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (k6_filter_nonneg β t)]

/-- The scalar factor `e^{-iωt} f(t)` is continuous in `t`. -/
theorem k6_factor_continuous (β ω : ℝ) :
    Continuous fun t : ℝ => Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ) := by
  have hc1 : Continuous fun t : ℝ => Complex.exp (-((ω : ℂ) * t * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
  have hc2 : Continuous fun t : ℝ => ((ckgFilter β t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (k6_filter_continuous β)
  exact hc1.mul hc2

omit [FiniteDimensional ℂ E] in
/-- The integrand `e^{-iωt} f(t) A(t)` of the operator Fourier transform is integrable. -/
theorem k6_integrable (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ω : ℝ) :
    Integrable (fun t : ℝ =>
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t) := by
  have hf : Integrable (fun t : ℝ => ckgFilter β t) := gaussFilter_integrable β hβ
  refine (hf.const_mul ‖A‖).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((k6_factor_continuous β ω).smul (k6_heis_continuous H A)).aestronglyMeasurable
  · rw [norm_smul, k6_factor_norm, norm_heis_eq hH]
    exact (mul_comm _ _).le

omit [FiniteDimensional ℂ G] in
/-- A linear map out of the operators on `E` commutes with the filtered transform of an
integrable family. -/
theorem k6_filt_lin (β : ℝ) (F : ℝ → E →L[ℂ] E) (ω : ℝ)
    (hF : Integrable (fun t : ℝ =>
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t))
    (L : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)) :
    filtTransform β (fun t => L (F t)) ω = L (filtTransform β F ω) := by
  have h := (LinearMap.toContinuousLinearMap L).integral_comp_comm hF
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul] at h
  simp only [filtTransform]
  rw [map_smul, ← h]

omit [FiniteDimensional ℂ G] in
/-- The filtered transform commutes with a star homomorphism `φ` and with `X ↦ [D, φ(X)] P`. -/
theorem k6_filt_pair (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D P : G →L[ℂ] G) (ω : ℝ) :
    filtTransform β (fun t => φ (heis H A t)) ω = φ (oft β H A ω) ∧
      filtTransform β (fun t => (D * φ (heis H A t) - φ (heis H A t) * D) * P) ω =
        (D * φ (oft β H A ω) - φ (oft β H A ω) * D) * P := by
  have hF := k6_integrable β hβ H A hH ω
  let L₁ : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) := φ.toAlgHom.toLinearMap
  let L₂ : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) :=
    (LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ D - LinearMap.mulRight ℂ D).comp L₁)
  have hL₁ : ∀ X, L₁ X = φ X := fun X => rfl
  have hL₂ : ∀ X, L₂ X = (D * φ X - φ X * D) * P := fun X => rfl
  have h₁ := k6_filt_lin β (heis H A) ω hF L₁
  have h₂ := k6_filt_lin β (heis H A) ω hF L₂
  simp only [hL₁] at h₁
  simp only [hL₂] at h₂
  exact ⟨h₁, h₂⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- The evolution `t ↦ φ(A(t))` is continuous for a continuous `φ`. -/
theorem k6_cont_map (H A : E →L[ℂ] E) (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Continuous φ) : Continuous fun t : ℝ => φ (heis H A t) :=
  hφ.comp (k6_heis_continuous H A)

/-- The filtered transform of `t ↦ A(t) ⊗ I` and of `t ↦ [D, A(t) ⊗ I] P` on `E ⊗ R`: the map
`t ↦ A(t) ⊗ I` is continuous with `‖A(t) ⊗ I‖ ≤ ‖A‖`, and the transforms are `Â(ω) ⊗ I` and
`[D, Â(ω) ⊗ I] P`. -/
theorem d55_filt_rTensor_pf (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D P : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    Continuous (fun t : ℝ => (heis H A t).rTensor R) ∧
      (∀ t : ℝ, ‖(heis H A t).rTensor R‖ ≤ ‖A‖) ∧
      ∀ ω : ℝ, filtTransform β (fun t => (heis H A t).rTensor R) ω = (oft β H A ω).rTensor R ∧
        filtTransform β (fun t => (D * (heis H A t).rTensor R - (heis H A t).rTensor R * D) * P) ω =
          (D * (oft β H A ω).rTensor R - (oft β H A ω).rTensor R * D) * P := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hφ : Continuous (referenceLift (E := E) R) :=
    (referenceLift (E := E) R).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  refine ⟨k6_cont_map H A (referenceLift (E := E) R) hφ, fun t => ?_, fun ω => ?_⟩
  · exact (ContinuousLinearMap.norm_rTensor_le R _).trans (norm_heis_eq hH A t).le
  · exact k6_filt_pair β hβ H A hH (referenceLift (E := E) R) D P ω

end PassiveMemory
