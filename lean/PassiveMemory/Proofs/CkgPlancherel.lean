-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PassiveMemory.Proofs.GaussFilter
public import Mathlib.Algebra.Order.Chebyshev

/-! # Plancherel for the filtered operator Fourier transform -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

section L2

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- On the real line the inner product pairing is symmetric. -/
lemma cp_innerₗ_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext
  simp only [LinearMap.flip_apply, innerₗ_apply_apply]

/-- The Fourier transform is symmetric: `∫ 𝓕 ψ • g = ∫ ψ • 𝓕 g` for integrable `ψ` and `g`. -/
lemma cp_integral_fourier_smul {ψ : ℝ → ℂ} {g : ℝ → V} (hψ : Integrable ψ) (hg : Integrable g) :
    ∫ ξ, 𝓕 ψ ξ • g ξ = ∫ x, ψ x • 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hψ hg
  rw [cp_innerₗ_flip] at h
  exact h

/-- For `g ∈ L¹ ∩ L²` the `L²` Fourier transform of `g` is a.e. the Fourier integral of `g`. -/
lemma cp_fourier_toLp_ae {g : ℝ → V} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ((𝓕 (hg2.toLp g) : Lp V 2 volume) : ℝ → V) =ᵐ[volume] 𝓕 g := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 (hg2.toLp g) : Lp V 2 volume)).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg1).locallyIntegrable
  · intro φ hφ hφc
    have hc₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hc₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    set ψ : SchwartzMap ℝ ℂ := hc₁.toSchwartzMap hc₂ with hψdef
    have hψ : ∀ x, ψ x = (φ x : ℂ) := fun x => rfl
    have h1 : ∫ x, φ x • ((𝓕 (hg2.toLp g) : Lp V 2 volume) : ℝ → V) x =
        Lp.toTemperedDistribution (𝓕 (hg2.toLp g) : Lp V 2 volume) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      congr 1
    have h2 : ∫ x, φ x • 𝓕 g x = ∫ x, ψ x • 𝓕 g x := by
      congr 1
    rw [h1, h2, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply, ← cp_integral_fourier_smul ψ.integrable hg1]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]

/-- Plancherel for `g, h ∈ L¹ ∩ L²`: `∫ ⟪𝓕 g, 𝓕 h⟫ = ∫ ⟪g, h⟫`, with an integrable integrand. -/
lemma cp_plancherel {g h : ℝ → V} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hh1 : Integrable h) (hh2 : MemLp h 2) :
    Integrable (fun ξ => ⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ) ∧ ∫ ξ, ⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ = ∫ x, ⟪g x, h x⟫_ℂ := by
  have eg := cp_fourier_toLp_ae hg1 hg2
  have eh := cp_fourier_toLp_ae hh1 hh2
  have hae : (fun ξ => ⟪((𝓕 (hg2.toLp g) : Lp V 2 volume) : ℝ → V) ξ,
      ((𝓕 (hh2.toLp h) : Lp V 2 volume) : ℝ → V) ξ⟫_ℂ) =ᵐ[volume]
      (fun ξ => ⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ) := by
    filter_upwards [eg, eh] with ξ h1 h2
    rw [h1, h2]
  refine ⟨(L2.integrable_inner _ _).congr hae, ?_⟩
  have key := Lp.inner_fourier_eq (hg2.toLp g) (hh2.toLp h)
  rw [L2.inner_def, L2.inner_def] at key
  rw [← integral_congr_ae hae, key]
  apply integral_congr_ae
  filter_upwards [hg2.coeFn_toLp, hh2.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [CompleteSpace V] in
/-- The Fourier integral with kernel `e^{-iωt}` is the Fourier transform at `ω / (2π)`. -/
lemma cp_exp_fourier (g : ℝ → V) (w : ℝ) :
    ∫ t : ℝ, Complex.exp (-((w : ℂ) * t * Complex.I)) • g t = 𝓕 g (w / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1; ext t
  congr 2
  push_cast
  field_simp

/-- The normalised transform `(2π)^{-1/2} ∫ e^{-iwt} g(t) dt`. -/
noncomputable def cpHat (g : ℝ → V) (w : ℝ) : V :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t : ℝ, Complex.exp (-((w : ℂ) * t * Complex.I)) • g t

/-- Plancherel for the normalised transform: `∫ ⟪ĝ, ĥ⟫ dw = ∫ ⟪g, h⟫ dt` for `g, h ∈ L¹ ∩ L²`. -/
lemma cp_plancherel_hat {g h : ℝ → V} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hh1 : Integrable h) (hh2 : MemLp h 2) :
    Integrable (fun w => ⟪cpHat g w, cpHat h w⟫_ℂ) ∧
      ∫ w, ⟪cpHat g w, cpHat h w⟫_ℂ = ∫ x, ⟪g x, h x⟫_ℂ := by
  obtain ⟨hI, hE⟩ := cp_plancherel hg1 hg2 hh1 hh2
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hpt : (fun w => ⟪cpHat g w, cpHat h w⟫_ℂ) =
      fun w => ((2 * Real.pi)⁻¹ : ℂ) * (fun ξ => ⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ) (w / (2 * Real.pi)) := by
    ext w
    simp only [cpHat, cp_exp_fourier, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal, ← mul_assoc]
    congr 1
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  rw [hpt]
  refine ⟨(hI.comp_div h2π).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ => ⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ), hE,
    abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc]
  push_cast
  field_simp

end L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]


section Operator

open MeasureTheory

/-- The kernel `e^{-iωt}` has modulus one. -/
lemma cp_kernel_norm (w t : ℝ) : ‖Complex.exp (-((w : ℂ) * t * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- For `β > 0` the filter is integrable. -/
lemma cp_filter_integrable (β : ℝ) (hβ : 0 < β) : Integrable (fun t => ckgFilter β t) :=
  gaussFilter_integrable β hβ

/-- For `β > 0` the filter is positive. -/
lemma cp_filter_pos (β : ℝ) (hβ : 0 < β) (t : ℝ) : 0 < ckgFilter β t :=
  gaussFilter_pos β hβ t

/-- The filter is continuous. -/
lemma cp_filter_continuous (β : ℝ) : Continuous (fun t => ckgFilter β t) :=
  gaussFilter_continuous β

/-- For `β > 0` the filter is square integrable. -/
lemma cp_filter_memLp (β : ℝ) (hβ : 0 < β) : MemLp (fun t => ckgFilter β t) 2 :=
  (memLp_two_iff_integrable_sq (cp_filter_continuous β).aestronglyMeasurable).2
    (gaussFilter_sq_integrable β hβ)

variable {F : ℝ → E →L[ℂ] E} {M : ℝ}

omit [FiniteDimensional ℂ E] in
/-- The operator integrand of the filtered transform is integrable. -/
lemma cp_integrand_integrable (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) (w : ℝ) :
    Integrable (fun t : ℝ => (Complex.exp (-((w : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t) := by
  refine Integrable.mono' ((cp_filter_integrable β hβ).mul_const M) ?_ ?_
  · have hc : Continuous fun t : ℝ =>
        Complex.exp (-((w : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ) := by
      have := cp_filter_continuous β
      fun_prop
    exact hc.aestronglyMeasurable.smul hFm
  · filter_upwards with t
    rw [norm_smul, norm_mul, cp_kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (cp_filter_pos β hβ t)]
    exact mul_le_mul_of_nonneg_left (hM t) (cp_filter_pos β hβ t).le

/-- The filtered vector `t ↦ f(t) F(t) u`. -/
noncomputable def cpVec (β : ℝ) (F : ℝ → E →L[ℂ] E) (u : E) (t : ℝ) : E :=
  (ckgFilter β t : ℂ) • F t u

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The filtered vector is a.e. strongly measurable. -/
lemma cp_vec_aesm (β : ℝ) (hFm : AEStronglyMeasurable F volume) (u : E) :
    AEStronglyMeasurable (cpVec β F u) volume := by
  have h1 : AEStronglyMeasurable (fun t => F t u) volume :=
    (ContinuousLinearMap.apply ℂ E u).continuous.comp_aestronglyMeasurable hFm
  have h2 : Continuous fun t : ℝ => (ckgFilter β t : ℂ) := by
    have := cp_filter_continuous β
    fun_prop
  exact h2.aestronglyMeasurable.smul h1

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The filtered vector is bounded by `M ‖u‖ f(t)`. -/
lemma cp_vec_bound (β : ℝ) (hM : ∀ t, ‖F t‖ ≤ M) (u : E) (t : ℝ) :
    ‖cpVec β F u t‖ ≤ (M * ‖u‖) * ‖ckgFilter β t‖ := by
  rw [cpVec, norm_smul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)))
    (norm_nonneg _)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The filtered vector is integrable. -/
lemma cp_vec_integrable (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) (u : E) : Integrable (cpVec β F u) :=
  Integrable.mono' ((cp_filter_integrable β hβ).norm.const_mul (M * ‖u‖)) (cp_vec_aesm β hFm u)
    (Filter.Eventually.of_forall (cp_vec_bound β hM u))

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The filtered vector is square integrable. -/
lemma cp_vec_memLp (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) (u : E) : MemLp (cpVec β F u) 2 :=
  (cp_filter_memLp β hβ).of_le_mul (cp_vec_aesm β hFm u)
    (Filter.Eventually.of_forall (cp_vec_bound β hM u))

omit [FiniteDimensional ℂ E] in
/-- The filtered transform applied to a vector is the normalised transform of `t ↦ f(t) F(t) u`. -/
lemma cp_filtTransform_apply (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) (w : ℝ) (u : E) :
    filtTransform β F w u = cpHat (cpVec β F u) w := by
  rw [filtTransform, smul_apply,
    ContinuousLinearMap.integral_apply (cp_integrand_integrable β hβ hFm hM w), cpHat]
  congr 1
  congr 1
  ext t
  rw [smul_apply, mul_smul, cpVec]

omit [FiniteDimensional ℂ E] in
/-- The filtered transform is continuous in the frequency. -/
lemma cp_filtTransform_continuous (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) : Continuous (filtTransform β F) := by
  have hI : Continuous fun w : ℝ =>
      ∫ t : ℝ, (Complex.exp (-((w : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t := by
    refine continuous_of_dominated
      (fun w => (cp_integrand_integrable β hβ hFm hM w).aestronglyMeasurable)
      (fun w => ?_) ((cp_filter_integrable β hβ).mul_const M) ?_
    · filter_upwards with t
      rw [norm_smul, norm_mul, cp_kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (cp_filter_pos β hβ t)]
      exact mul_le_mul_of_nonneg_left (hM t) (cp_filter_pos β hβ t).le
    · filter_upwards with t
      have hc : Continuous fun w : ℝ =>
          Complex.exp (-((w : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ) := by fun_prop
      exact hc.smul continuous_const
  exact hI.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The operator norm is at most the sum of the norms of the images of an orthonormal basis. -/
lemma cp_opNorm_le_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) :
    ‖A‖ ≤ ∑ i, ‖A (b i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    fun x => ?_
  calc ‖A x‖ = ‖A (∑ i, ⟪b i, x⟫_ℂ • b i)‖ := by rw [b.sum_repr']
    _ = ‖∑ i, ⟪b i, x⟫_ℂ • A (b i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖⟪b i, x⟫_ℂ • A (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖A (b i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖⟪b i, x⟫_ℂ‖ ≤ ‖b i‖ * ‖x‖ := norm_inner_le_norm _ _
          _ = ‖x‖ := by rw [b.orthonormal.1 i, one_mul]
    _ = (∑ i, ‖A (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]; simp only [mul_comm]

omit [FiniteDimensional ℂ E] in
/-- `ω ↦ ‖F̂(ω) u‖²` is integrable. -/
lemma cp_norm_sq_integrable (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) (u : E) :
    Integrable (fun w => ‖filtTransform β F w u‖ ^ 2) := by
  have h := (cp_plancherel_hat (cp_vec_integrable β hβ hFm hM u) (cp_vec_memLp β hβ hFm hM u)
    (cp_vec_integrable β hβ hFm hM u) (cp_vec_memLp β hβ hFm hM u)).1.re
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [cp_filtTransform_apply β hβ hFm hM]
  exact inner_self_eq_norm_sq _

/-- `ω ↦ F̂(ω)† F̂(ω)` is integrable. -/
lemma cp_star_mul_integrable (β : ℝ) (hβ : 0 < β) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ t, ‖F t‖ ≤ M) :
    Integrable (fun w => star (filtTransform β F w) * filtTransform β F w) := by
  set b := stdOrthonormalBasis ℂ E
  have hcont := cp_filtTransform_continuous β hβ hFm hM
  refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ =>
      cp_norm_sq_integrable β hβ hFm hM (b i)).const_mul ((Finset.univ : Finset (Fin (Module.finrank ℂ E))).card : ℝ))
    ((continuous_star.comp hcont).mul hcont).aestronglyMeasurable ?_
  filter_upwards with w
  rw [CStarRing.norm_star_mul_self]
  calc ‖filtTransform β F w‖ * ‖filtTransform β F w‖ = ‖filtTransform β F w‖ ^ 2 := by ring
    _ ≤ (∑ i, ‖filtTransform β F w (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (cp_opNorm_le_sum b _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

end Operator

/-- **Lemma 5.3(a)** (Plancherel): for `β > 0` and a bounded measurable operator-valued `F`,
`ω ↦ F̂(ω)† F̂(ω)` is integrable and `∫ F̂(ω)† F̂(ω) dω = ∫ |f(t)|² F(t)† F(t) dt`. -/
theorem lemma_5_3_a_proof (β : ℝ) (hβ : 0 < β) (F : ℝ → E →L[ℂ] E)
    (hFm : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume)
    (hFb : ∃ M : ℝ, ∀ t, ‖F t‖ ≤ M) :
    MeasureTheory.Integrable (fun ω => star (filtTransform β F ω) * filtTransform β F ω) ∧
      ∫ ω : ℝ, star (filtTransform β F ω) * filtTransform β F ω =
        ∫ t : ℝ, ((ckgFilter β t ^ 2 : ℝ) : ℂ) • (star (F t) * F t) := by
  obtain ⟨M, hM⟩ := hFb
  have hI := cp_star_mul_integrable β hβ hFm hM
  refine ⟨hI, ?_⟩
  have hR : MeasureTheory.Integrable
      (fun t : ℝ => ((ckgFilter β t ^ 2 : ℝ) : ℂ) • (star (F t) * F t)) := by
    refine MeasureTheory.Integrable.mono' ((gaussFilter_sq_integrable β hβ).mul_const (M * M))
      ?_ ?_
    · have hc : Continuous fun t : ℝ => ((ckgFilter β t ^ 2 : ℝ) : ℂ) := by
        have := cp_filter_continuous β
        fun_prop
      exact hc.aestronglyMeasurable.smul
        ((continuous_star.comp_aestronglyMeasurable hFm).mul hFm)
    · filter_upwards with t
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        CStarRing.norm_star_mul_self]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hM t) (hM t) (norm_nonneg _) ((norm_nonneg _).trans (hM t))) (sq_nonneg _)
  have hL : ∀ (u v : E) (w : ℝ),
      ⟪u, (star (filtTransform β F w) * filtTransform β F w) v⟫_ℂ =
        ⟪cpHat (cpVec β F u) w, cpHat (cpVec β F v) w⟫_ℂ := by
    intro u v w
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, cp_filtTransform_apply β hβ hFm hM,
      cp_filtTransform_apply β hβ hFm hM]
  have hRt : ∀ (u v : E) (t : ℝ),
      ⟪u, (((ckgFilter β t ^ 2 : ℝ) : ℂ) • (star (F t) * F t)) v⟫_ℂ =
        ⟪cpVec β F u t, cpVec β F v t⟫_ℂ := by
    intro u v t
    rw [smul_apply, mul_apply_eq_comp, inner_smul_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, cpVec, cpVec,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  ext v
  refine ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.integral_apply hI, ContinuousLinearMap.integral_apply hR,
    ← integral_inner (hI.apply_continuousLinearMap v) u,
    ← integral_inner (hR.apply_continuousLinearMap v) u]
  simp_rw [hL u v, hRt u v]
  exact (cp_plancherel_hat (cp_vec_integrable β hβ hFm hM u) (cp_vec_memLp β hβ hFm hM u)
    (cp_vec_integrable β hβ hFm hM v) (cp_vec_memLp β hβ hFm hM v)).2

end PassiveMemory
