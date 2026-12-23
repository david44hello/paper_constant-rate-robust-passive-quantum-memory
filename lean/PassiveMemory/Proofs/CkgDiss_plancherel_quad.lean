-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Plancherel quadratic form of a filtered transform

For `F` continuous with `‖F(t)‖ ≤ c₀ + c₁ |t|` and a measurable weight `0 ≤ γ ≤ 1`,
`∫ γ(ω) ‖F̂(ω) v‖² dω ≤ (c₀ + c₁ β / 2)² ‖v‖²`.

Pairing the operator Plancherel identity `∫ F̂† F̂ = ∫ f² F† F` with `v` gives
`∫ ‖F̂(ω) v‖² dω = ∫ f(t)² ‖F(t) v‖² dt`. The pointwise bound
`(c₀ + c₁ s)² ≤ (c₀² + c₀ c₁ β / 2) + (2 c₀ c₁ / β + c₁²) s²` (equivalent to
`0 ≤ (s - β/2)²`), together with `∫ f² = 1` and `∫ f² t² = β² / 4`, bounds the right side.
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

omit [FiniteDimensional ℂ G] in
/-- Pairing an integrable operator-valued function with a vector: `ω ↦ Re ⟨v, K(ω) v⟩` is
integrable and its integral is `Re ⟨v, (∫ K) v⟩`. -/
theorem k5_quad {K : ℝ → G →L[ℂ] G} (hK : Integrable K) (v : G) :
    Integrable (fun ω => RCLike.re ⟪v, K ω v⟫_ℂ) ∧
      ∫ ω, RCLike.re ⟪v, K ω v⟫_ℂ = RCLike.re ⟪v, (∫ ω, K ω) v⟫_ℂ := by
  have h1 : Integrable (fun ω => K ω v) := (ContinuousLinearMap.apply ℂ G v).integrable_comp hK
  have h2 : Integrable (fun ω => ⟪v, K ω v⟫_ℂ) := h1.const_inner v
  exact ⟨h2.re, by rw [integral_re h2, integral_inner h1, ContinuousLinearMap.integral_apply hK]⟩

omit [FiniteDimensional ℂ G] in
/-- `Re ⟨v, T† T v⟩ = ‖T v‖²`. -/
theorem k5_re_star_mul (T : G →L[ℂ] G) (v : G) :
    RCLike.re ⟪v, (star T * T) v⟫_ℂ = ‖T v‖ ^ 2 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  change RCLike.re ⟪v, (ContinuousLinearMap.adjoint T) (T v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (T v)

omit [FiniteDimensional ℂ G] in
/-- `Re ⟨v, (r T† T) v⟩ = r ‖T v‖²` for real `r`. -/
theorem k5_re_smul_star_mul (r : ℝ) (T : G →L[ℂ] G) (v : G) :
    RCLike.re ⟪v, ((r : ℂ) • (star T * T)) v⟫_ℂ = r * ‖T v‖ ^ 2 := by
  rw [smul_apply, inner_smul_right, ← k5_re_star_mul T v]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

omit [FiniteDimensional ℂ G] in
/-- The integrand `f(t)² F(t)† F(t)` of the time side is integrable. -/
theorem k5_time_integrable (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (hF : Continuous F)
    (M : ℝ) (hM : ∀ t, ‖F t‖ ≤ M) :
    Integrable (fun t => ((ckgFilter β t ^ 2 : ℝ) : ℂ) • (star (F t) * F t)) := by
  have hfc : Continuous fun t => ckgFilter β t := gaussFilter_continuous β
  have hg : Integrable fun t => ckgFilter β t ^ 2 * M ^ 2 :=
    (gaussFilter_sq_integrable β hβ).mul_const _
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((Complex.continuous_ofReal.comp (hfc.pow 2)).smul (hF.star.mul hF)).aestronglyMeasurable
  · have hn : ‖star (F t) * F t‖ ≤ M ^ 2 := by
      have h := norm_mul_le (star (F t)) (F t)
      rw [norm_star] at h
      nlinarith [hM t, norm_nonneg (F t)]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

/-- `(c₀ + c₁ s)² ≤ (c₀² + c₀ c₁ β / 2) + (2 c₀ c₁ / β + c₁²) s²`; the difference is
`(2 c₀ c₁ / β) (s - β/2)²`. -/
theorem k5_poly (c₀ c₁ β s : ℝ) (hβ : 0 < β) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    (c₀ + c₁ * s) ^ 2 ≤ (c₀ ^ 2 + c₀ * c₁ * β / 2) + (2 * c₀ * c₁ / β + c₁ ^ 2) * s ^ 2 := by
  have key : (c₀ ^ 2 + c₀ * c₁ * β / 2) + (2 * c₀ * c₁ / β + c₁ ^ 2) * s ^ 2 - (c₀ + c₁ * s) ^ 2 =
      2 * c₀ * c₁ / β * (s - β / 2) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ 2 * c₀ * c₁ / β * (s - β / 2) ^ 2 := by positivity
  linarith

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- The pointwise bound on the time side. -/
theorem k5_pointwise (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (c₀ c₁ : ℝ) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hlin : ∀ t, ‖F t‖ ≤ c₀ + c₁ * |t|) (v : G) (t : ℝ) :
    ckgFilter β t ^ 2 * ‖F t v‖ ^ 2 ≤
      ((c₀ ^ 2 + c₀ * c₁ * β / 2) * ckgFilter β t ^ 2 +
        (2 * c₀ * c₁ / β + c₁ ^ 2) * (ckgFilter β t ^ 2 * t ^ 2)) * ‖v‖ ^ 2 := by
  have h1 : ‖F t v‖ ≤ (c₀ + c₁ * |t|) * ‖v‖ :=
    ((F t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hlin t) (norm_nonneg v))
  have h2 : ‖F t v‖ ^ 2 ≤ (c₀ + c₁ * |t|) ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := k5_poly c₀ c₁ β |t| hβ hc₀ hc₁
  rw [sq_abs] at h3
  have hf : 0 ≤ ckgFilter β t ^ 2 := sq_nonneg _
  calc ckgFilter β t ^ 2 * ‖F t v‖ ^ 2
      ≤ ckgFilter β t ^ 2 * ((c₀ + c₁ * |t|) ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hf
    _ ≤ ckgFilter β t ^ 2 * (((c₀ ^ 2 + c₀ * c₁ * β / 2) + (2 * c₀ * c₁ / β + c₁ ^ 2) * t ^ 2) *
          ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) hf
    _ = _ := by ring

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- The time side: `∫ f(t)² ‖F(t) v‖² dt ≤ (c₀ + c₁ β / 2)² ‖v‖²`. -/
theorem k5_time_bound (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (c₀ c₁ : ℝ) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hlin : ∀ t, ‖F t‖ ≤ c₀ + c₁ * |t|) (v : G)
    (hint : Integrable fun t => ckgFilter β t ^ 2 * ‖F t v‖ ^ 2) :
    ∫ t, ckgFilter β t ^ 2 * ‖F t v‖ ^ 2 ≤ (c₀ + c₁ * β / 2) ^ 2 * ‖v‖ ^ 2 := by
  have hg1 : Integrable fun t => ckgFilter β t ^ 2 := gaussFilter_sq_integrable β hβ
  have hg2 : Integrable fun t => ckgFilter β t ^ 2 * t ^ 2 := gaussFilter_second_integrable β hβ
  have hi1 : ∫ t, ckgFilter β t ^ 2 = 1 := gaussFilter_sq_integral β hβ
  have hi2 : ∫ t, ckgFilter β t ^ 2 * t ^ 2 = β ^ 2 / 4 := gaussFilter_second_moment β hβ
  have hA := hg1.const_mul (c₀ ^ 2 + c₀ * c₁ * β / 2)
  have hB := hg2.const_mul (2 * c₀ * c₁ / β + c₁ ^ 2)
  calc ∫ t, ckgFilter β t ^ 2 * ‖F t v‖ ^ 2
      ≤ ∫ t, ((c₀ ^ 2 + c₀ * c₁ * β / 2) * ckgFilter β t ^ 2 +
          (2 * c₀ * c₁ / β + c₁ ^ 2) * (ckgFilter β t ^ 2 * t ^ 2)) * ‖v‖ ^ 2 :=
        integral_mono hint ((hA.add hB).mul_const _)
          (fun t => k5_pointwise β hβ F c₀ c₁ hc₀ hc₁ hlin v t)
    _ = ((c₀ ^ 2 + c₀ * c₁ * β / 2) * 1 + (2 * c₀ * c₁ / β + c₁ ^ 2) * (β ^ 2 / 4)) *
          ‖v‖ ^ 2 := by
        rw [integral_mul_const, integral_add hA hB, integral_const_mul, integral_const_mul, hi1, hi2]
    _ = (c₀ + c₁ * β / 2) ^ 2 * ‖v‖ ^ 2 := by
        congr 1
        field_simp
        ring

/-- The frequency side equals the time side: `∫ ‖F̂(ω) v‖² dω = ∫ f(t)² ‖F(t) v‖² dt`, with both
integrands integrable (Lemma 5.3(a) paired with `v`). -/
theorem k5_freq_eq_time (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (hF : Continuous F)
    (M : ℝ) (hM : ∀ t, ‖F t‖ ≤ M) (v : G) :
    Integrable (fun ω => ‖filtTransform β F ω v‖ ^ 2) ∧
      Integrable (fun t => ckgFilter β t ^ 2 * ‖F t v‖ ^ 2) ∧
      ∫ ω, ‖filtTransform β F ω v‖ ^ 2 = ∫ t, ckgFilter β t ^ 2 * ‖F t v‖ ^ 2 := by
  obtain ⟨hKi, hKeq⟩ := lemma_5_3_a_api β hβ F hF.aestronglyMeasurable ⟨M, hM⟩
  obtain ⟨hLi, hLeq⟩ := k5_quad hKi v
  obtain ⟨hRi, hReq⟩ := k5_quad (k5_time_integrable β hβ F hF M hM) v
  simp_rw [k5_re_star_mul] at hLi hLeq
  simp_rw [k5_re_smul_star_mul] at hRi hReq
  exact ⟨hLi, hRi, by rw [hLeq, hKeq, hReq]⟩

/-- The Plancherel quadratic form: for `F` continuous and bounded with `‖F(t)‖ ≤ c₀ + c₁ |t|`,
and a measurable weight `0 ≤ γ ≤ 1`, `ω ↦ γ(ω) ‖F̂(ω) v‖²` is integrable and
`∫ γ ‖F̂(ω) v‖² ≤ (c₀ + c₁ β/2)² ‖v‖²`. -/
theorem d55_plancherel_quad_pf (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (hF : Continuous F)
    (M c₀ c₁ : ℝ) (hM : ∀ t, ‖F t‖ ≤ M) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hlin : ∀ t, ‖F t‖ ≤ c₀ + c₁ * |t|) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (v : G) :
    Integrable (fun ω => γ ω * ‖filtTransform β F ω v‖ ^ 2) ∧
      ∫ ω, γ ω * ‖filtTransform β F ω v‖ ^ 2 ≤ (c₀ + c₁ * β / 2) ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨hLi, hRi, hId⟩ := k5_freq_eq_time β hβ F hF M hM v
  have hγi : Integrable (fun ω => γ ω * ‖filtTransform β F ω v‖ ^ 2) :=
    hLi.bdd_mul hγm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hγ ω).1]
      exact (hγ ω).2)
  refine ⟨hγi, ?_⟩
  calc ∫ ω, γ ω * ‖filtTransform β F ω v‖ ^ 2
      ≤ ∫ ω, ‖filtTransform β F ω v‖ ^ 2 :=
        integral_mono hγi hLi (fun ω => mul_le_of_le_one_left (sq_nonneg _) (hγ ω).2)
    _ = ∫ t, ckgFilter β t ^ 2 * ‖F t v‖ ^ 2 := hId
    _ ≤ (c₀ + c₁ * β / 2) ^ 2 * ‖v‖ ^ 2 := k5_time_bound β hβ F c₀ c₁ hc₀ hc₁ hlin v hRi

end PassiveMemory
