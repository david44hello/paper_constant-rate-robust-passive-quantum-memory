-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.Spectral
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.GaussFilter
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The negative-frequency tail of the operator Fourier transform -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ## Eigenprojections -/

/-- The complex spectrum of an operator on a finite-dimensional space is finite. -/
theorem ct_finite_cspec (H : E →L[ℂ] E) : (spectrum ℂ H).Finite := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

/-- The eigenprojections over the spectrum sum to the identity. -/
theorem ct_sum_eig {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) :
    ∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x = 1 := by
  calc ∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x
      = cfc (∑ x ∈ (finite_real_spectrum H).toFinset, fun y : ℝ => if y = x then (1 : ℝ) else 0) H :=
        (cfc_sum _ H _ (fun _ _ => continuousOn_spectrum _ _)).symm
    _ = cfc (fun _ : ℝ => (1 : ℝ)) H := by
        refine cfc_congr fun y hy => ?_
        simp [Finset.sum_apply, hy]
    _ = 1 := cfc_const_one ℝ H hH

/-- An eigenprojection times a function of `H` is the value of the function times the eigenprojection. -/
theorem ct_eig_mul_cfc (H : E →L[ℂ] E) (g : ℝ → ℝ) (x : ℝ) :
    eigProj H x * cfc g H = ((g x : ℝ) : ℂ) • eigProj H x := by
  rw [Complex.coe_smul, eigProj,
    ← cfc_mul _ _ H (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    ← cfc_const_mul _ _ H (continuousOn_spectrum _ _)]
  exact cfc_congr fun y _ => by by_cases h : y = x <;> simp [h]

/-- A function of `H` times an eigenprojection is the value of the function times the eigenprojection. -/
theorem ct_cfc_mul_eig (H : E →L[ℂ] E) (g : ℝ → ℝ) (x : ℝ) :
    cfc g H * eigProj H x = ((g x : ℝ) : ℂ) • eigProj H x := by
  rw [Complex.coe_smul, eigProj,
    ← cfc_mul _ _ H (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    ← cfc_const_mul _ _ H (continuousOn_spectrum _ _)]
  exact cfc_congr fun y _ => by by_cases h : y = x <;> simp [h]

omit [FiniteDimensional ℂ E] in
/-- The exponential of `s H` is the complex functional calculus of `z ↦ e^{s z}`. -/
theorem ct_exp_eq_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) :
    NormedSpace.exp (s • H) = cfc (fun z : ℂ => Complex.exp (s * z)) H := by
  have : IsStarNormal H := hH.isStarNormal
  rw [← CFC.complex_exp_eq_normedSpace_exp (a := s • H), ← cfc_comp_smul s Complex.exp H]
  rfl

omit [FiniteDimensional ℂ E] in
/-- On the eigenspace of `x`, the operator `z ↦ e^{s z}` of `H` acts as `e^{s x}`. -/
theorem ct_eig_cfc_complex {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) (z : ℂ)
    (hz : z ∈ spectrum ℂ H) :
    Complex.exp (s * z) * (((if z.re = x then (1 : ℝ) else 0 : ℝ)) : ℂ) =
      Complex.exp (s * x) * (((if z.re = x then (1 : ℝ) else 0 : ℝ)) : ℂ) := by
  have hz' : z = (z.re : ℂ) := hH.mem_spectrum_eq_re hz
  by_cases h : z.re = x
  · rw [hz', Complex.ofReal_re, h]
  · simp [h]

/-- `e^{s H}` times the eigenprojection of `x` is `e^{s x}` times that eigenprojection. -/
theorem ct_exp_mul_eig {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) :
    NormedSpace.exp (s • H) * eigProj H x = Complex.exp (s * x) • eigProj H x := by
  have : IsStarNormal H := hH.isStarNormal
  have hfin := ct_finite_cspec H
  rw [ct_exp_eq_cfc hH, eigProj, cfc_real_eq_complex _ hH,
    ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_const_mul _ _ H (hfin.continuousOn _)]
  exact cfc_congr fun z hz => ct_eig_cfc_complex hH s x z hz

/-- The eigenprojection of `x` times `e^{s H}` is `e^{s x}` times that eigenprojection. -/
theorem ct_eig_mul_exp {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) :
    eigProj H x * NormedSpace.exp (s • H) = Complex.exp (s * x) • eigProj H x := by
  have : IsStarNormal H := hH.isStarNormal
  have hfin := ct_finite_cspec H
  rw [ct_exp_eq_cfc hH, eigProj, cfc_real_eq_complex _ hH,
    ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_const_mul _ _ H (hfin.continuousOn _)]
  exact cfc_congr fun z hz => (mul_comm _ _).trans (ct_eig_cfc_complex hH s x z hz)

/-! ## The operator Fourier transform in the eigenbasis -/

/-- Every operator is the double sum of its eigenprojection blocks. -/
theorem ct_block_sum {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (X : E →L[ℂ] E) :
    X = ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
      eigProj H x * X * eigProj H y := by
  calc X = (∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x) * X *
        (∑ y ∈ (finite_real_spectrum H).toFinset, eigProj H y) := by
        rw [ct_sum_eig hH, one_mul, mul_one]
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]

/-- The Heisenberg evolution in the eigenbasis: `S(t) = Σ_{x,y} e^{it(x-y)} P_x S P_y`. -/
theorem ct_heis_expand {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (X : E →L[ℂ] E) (t : ℝ) :
    heis H X t = ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
      (Complex.exp (t * Complex.I * x) * Complex.exp (-(t * Complex.I) * y)) •
        (eigProj H x * X * eigProj H y) := by
  unfold heis
  conv_lhs => rw [ct_block_sum hH X]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc NormedSpace.exp ((t * Complex.I) • H) * (eigProj H x * X * eigProj H y) *
        NormedSpace.exp ((-(t * Complex.I)) • H)
      = (NormedSpace.exp ((t * Complex.I) • H) * eigProj H x) * X *
          (eigProj H y * NormedSpace.exp ((-(t * Complex.I)) • H)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [ct_exp_mul_eig hH, ct_eig_mul_exp hH]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring

/-- The scalar factor of one eigenblock in the time integral. -/
theorem ct_phase (β ω t x y : ℝ) :
    Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ) *
        (Complex.exp (t * Complex.I * x) * Complex.exp (-(t * Complex.I) * y)) =
      Complex.exp (-(((ω - (x - y) : ℝ) : ℂ) * t) * Complex.I) *
        ((Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2)) : ℝ) : ℂ) := by
  have h : Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ) *
        (Complex.exp (t * Complex.I * x) * Complex.exp (-(t * Complex.I) * y)) =
      Complex.exp (-((ω : ℂ) * t * Complex.I) + t * Complex.I * x + -(t * Complex.I) * y) *
        (ckgFilter β t : ℂ) := by
    rw [Complex.exp_add, Complex.exp_add]
    ring
  rw [h]
  congr 2
  push_cast
  ring

/-- The operator Fourier transform in the eigenbasis:
`Â(ω) = (2π)^{-1/2} Σ_{x,y} c(ω - (x - y)) P_x A P_y` with the Gaussian Fourier transform `c`. -/
theorem ct_oft_expand {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β)
    (X : E →L[ℂ] E) (ω : ℝ) :
    oft β H X ω = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
        ((Real.sqrt (Real.sqrt (2 * Real.pi) * β) *
            Real.exp (-(β ^ 2 * (ω - (x - y)) ^ 2) / 4) : ℝ) : ℂ) •
          (eigProj H x * X * eigProj H y) := by
  unfold oft filtTransform
  congr 1
  have hfun : (fun t : ℝ => (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
      heis H X t) = fun t : ℝ =>
        ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
          (Complex.exp (-(((ω - (x - y) : ℝ) : ℂ) * t) * Complex.I) *
            ((Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2)) : ℝ) : ℂ)) •
              (eigProj H x * X * eigProj H y) := by
    funext t
    rw [ct_heis_expand hH, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, ct_phase]
  rw [hfun, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ =>
    (gaussFilter_fourier_integrable β hβ _).smul_const _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => (gaussFilter_fourier_integrable β hβ _).smul_const _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_smul_const, gaussFilter_fourier β hβ]

/-! ## The key identity -/

/-- The Gaussian exponent splits as `u² = δ² + (u - δ)² + 2 δ (u - δ)`, written for the eigenblock
coefficients. -/
theorem ct_scalar (β c e ω x y : ℝ) :
    Real.sqrt (Real.sqrt (2 * Real.pi) * β) * Real.exp (-(β ^ 2 * (ω - (x - y)) ^ 2) / 4) *
        (if y ≤ c then (1 : ℝ) else 0) =
      Real.exp (-(β ^ 2 / 4 * (e - c - ω) ^ 2)) *
        (Real.sqrt (Real.sqrt (2 * Real.pi) * β) *
            Real.exp (-(β ^ 2 * (ω + (e - c - ω) - (x - y)) ^ 2) / 4) *
          (Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (x - e))) *
            (if y ≤ c then Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (c - y))) else 0))) := by
  split_ifs with h
  · have hexp : Real.exp (-(β ^ 2 * (ω - (x - y)) ^ 2) / 4) =
        Real.exp (-(β ^ 2 / 4 * (e - c - ω) ^ 2)) *
          Real.exp (-(β ^ 2 * (ω + (e - c - ω) - (x - y)) ^ 2) / 4) *
          Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (x - e))) *
          Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (c - y))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · simp

/-- `Â(ω) Q_c = e^{-β² δ²/4} B̂(ω + δ)` for `B = G A G'`, where `δ = e - c - ω` and `G`, `G'` are the
damping functions `e^{-τ (H - e)}` and `1{H ≤ c} e^{-τ (c - H)}` with `τ = β² δ / 2`. -/
theorem ct_key {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β) (A : E →L[ℂ] E)
    (c e ω : ℝ) :
    oft β H A ω * specProj H c =
      ((Real.exp (-(β ^ 2 / 4 * (e - c - ω) ^ 2)) : ℝ) : ℂ) •
        oft β H (cfc (fun x : ℝ => Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (x - e)))) H * A *
          cfc (fun y : ℝ => if y ≤ c then Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (c - y))) else 0) H)
          (ω + (e - c - ω)) := by
  have hL : ∀ x y : ℝ, eigProj H x * A * eigProj H y * specProj H c =
      (((if y ≤ c then (1 : ℝ) else 0 : ℝ)) : ℂ) • (eigProj H x * A * eigProj H y) := by
    intro x y
    rw [mul_assoc (eigProj H x * A), specProj, ct_eig_mul_cfc, mul_smul_comm]
  have hR : ∀ x y : ℝ, eigProj H x *
      (cfc (fun x : ℝ => Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (x - e)))) H * A *
        cfc (fun y : ℝ => if y ≤ c then Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (c - y))) else 0) H) *
      eigProj H y =
      (((Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (x - e))) : ℝ) : ℂ) *
        (((if y ≤ c then Real.exp (-(β ^ 2 * (e - c - ω) / 2 * (c - y))) else 0 : ℝ)) : ℂ)) •
        (eigProj H x * A * eigProj H y) := by
    intro x y
    simp only [← mul_assoc]
    rw [ct_eig_mul_cfc, mul_assoc _ _ (eigProj H y), ct_cfc_mul_eig]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  rw [ct_oft_expand hH hβ, ct_oft_expand hH hβ, smul_mul_assoc, smul_comm _ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)]
  congr 1
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_assoc, hL, hR]
  simp only [smul_smul]
  congr 1
  exact_mod_cast ct_scalar β c e ω x y

/-! ## Norm bounds -/

/-- Under `⟨v, H v⟩ ≥ Emin ‖v‖²`, every real spectral value of `H` is at least `Emin`. -/
theorem ct_spec_ge {H : E →L[ℂ] E} {Emin : ℝ}
    (hEmin : ∀ v : E, Emin * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    Emin ≤ x := by
  have hc : (x : ℂ) ∈ spectrum ℂ H := by
    rw [← spectrum.preimage_algebraMap ℂ] at hx
    exact hx
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hc
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hHv : H v = (x : ℂ) • v := hv.apply_eq_smul
  have hv0 : 0 < ‖v‖ ^ 2 := by
    have := norm_pos_iff.mpr hv.2
    positivity
  have h := hEmin v
  have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [← RCLike.re_to_complex]
    exact inner_self_eq_norm_sq v
  rw [hHv, inner_smul_right, Complex.re_ofReal_mul, hvv] at h
  exact le_of_mul_le_mul_right h hv0

/-- The damping operator `e^{-τ (H - Emin)}` has norm at most one. -/
theorem ct_norm_damp_left {H : E →L[ℂ] E} {Emin τ : ℝ}
    (hEmin : ∀ v : E, Emin * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re) (hτ : 0 ≤ τ) :
    ‖cfc (fun x : ℝ => Real.exp (-(τ * (x - Emin)))) H‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun x hx => ?_
  have h := ct_spec_ge hEmin hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [mul_nonneg hτ (sub_nonneg.mpr h)]

omit [FiniteDimensional ℂ E] in
/-- The damping operator `1{H ≤ c} e^{-τ (c - H)}` has norm at most one. -/
theorem ct_norm_damp_right (H : E →L[ℂ] E) {c τ : ℝ} (hτ : 0 ≤ τ) :
    ‖cfc (fun y : ℝ => if y ≤ c then Real.exp (-(τ * (c - y))) else 0) H‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun y _ => ?_
  split_ifs with h
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hτ (sub_nonneg.mpr h)]
  · simp

/-- The absolute value of the filter is integrable. -/
theorem ct_abs_filter_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable fun t : ℝ => |ckgFilter β t| :=
  (gaussFilter_integrable β hβ).abs

omit [FiniteDimensional ℂ E] in
/-- `‖X̂(ω)‖ ≤ ‖X‖ ‖f‖₁ (2π)^{-1/2}`. -/
theorem ct_norm_oft_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β)
    (X : E →L[ℂ] E) (ω : ℝ) :
    ‖oft β H X ω‖ ≤ ‖X‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold oft filtTransform
  have h1 : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : ‖∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
      heis H X t‖ ≤ ∫ t : ℝ, ‖X‖ * |ckgFilter β t| := by
    refine norm_integral_le_of_norm_le ((ct_abs_filter_integrable hβ).const_mul _)
      (Filter.Eventually.of_forall fun t => le_of_eq ?_)
    have he : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_smul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_heis_eq hH,
      mul_comm]
  rw [integral_const_mul] at h2
  rw [norm_smul, h1]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ‖∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
        (ckgFilter β t : ℂ)) • heis H X t‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (‖X‖ * ∫ t : ℝ, |ckgFilter β t|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Lemma 5.3(c)** (negative-frequency spectral tail): let `H` be self-adjoint with
`E_min ≥ Emin` (`⟨v, H v⟩ ≥ Emin ‖v‖²`), `β > 0` and `b ≥ 0`. For every `ω < Emin - b n`,
`‖Â(ω) Q_b‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(Emin - b n - ω)²)`. -/
theorem lemma_5_3_c_proof (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b Emin : ℝ)
    (hβ : 0 < β) (hb : 0 ≤ b) (hEmin : ∀ v : E, Emin * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re) (ω : ℝ)
    (hω : ω < Emin - b * n) :
    ‖oft β H A ω * specProj H (b * n)‖ ≤
      ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(β ^ 2 / 4 * (Emin - b * n - ω) ^ 2)) := by
  have hδ : 0 < Emin - b * n - ω := by linarith
  have hτ : 0 ≤ β ^ 2 * (Emin - b * n - ω) / 2 := by positivity
  have hG := ct_norm_damp_left (H := H) hEmin hτ
  have hG' := ct_norm_damp_right H (c := b * n) hτ
  have hI : 0 ≤ ∫ t : ℝ, |ckgFilter β t| := integral_nonneg fun t => abs_nonneg _
  rw [ct_key hH hβ A (b * n) Emin ω, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  set G := cfc (fun x : ℝ => Real.exp (-(β ^ 2 * (Emin - b * n - ω) / 2 * (x - Emin)))) H
  set G' := cfc (fun y : ℝ =>
    if y ≤ b * n then Real.exp (-(β ^ 2 * (Emin - b * n - ω) / 2 * (b * n - y))) else 0) H
  have hX : ‖G * A * G'‖ ≤ ‖A‖ := by
    calc ‖G * A * G'‖ ≤ ‖G‖ * ‖A‖ * ‖G'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := by ring
  have hO := (ct_norm_oft_le hH hβ (G * A * G') (ω + (Emin - b * n - ω))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hI) (by positivity))
  calc Real.exp (-(β ^ 2 / 4 * (Emin - b * n - ω) ^ 2)) *
        ‖oft β H (G * A * G') (ω + (Emin - b * n - ω))‖
      ≤ Real.exp (-(β ^ 2 / 4 * (Emin - b * n - ω) ^ 2)) *
          (‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) :=
        mul_le_mul_of_nonneg_left hO (Real.exp_pos _).le
    _ = _ := by ring

end PassiveMemory
