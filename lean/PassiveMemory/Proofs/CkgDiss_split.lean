-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Operators
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Integrability and splittings of an adjoint dissipator

For a continuous star homomorphism `φ` of norm at most one, a continuous weight `γ ≥ 0` and
continuous bounded jump families `J_a` with `γ ‖J_a‖` integrable, every integrand of
`Σ_a ∫ γ (φ(J)† D φ(J) - ½ {φ(J†J), D})` is integrable, and this operator splits as
`Σ∫ γ φ(J)† D φ(J) - ½ (K D + D K)` with `K = Σ∫ γ φ(J)† φ(J)`, and, multiplied by `P`, as
`½ Σ∫ γ φ(J)† [D, φ(J)] P - ½ Σ∫ γ [D, φ(J)†] φ(J) P`.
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

/-! ### Integrability from continuity and a bound -/

/-- A continuous function dominated by a multiple of an integrable function is integrable. -/
theorem k3_int_of_le {X : Type*} [NormedAddCommGroup X] {F : ℝ → X} (hF : Continuous F)
    {g : ℝ → ℝ} (hg : Integrable g) (K : ℝ) (hb : ∀ ω, ‖F ω‖ ≤ K * g ω) : Integrable F :=
  Integrable.mono' (hg.const_mul K) hF.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- `‖(r : ℂ) • Y‖ = r ‖Y‖` for `r ≥ 0`. -/
theorem k3_norm_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {r : ℝ} (hr : 0 ≤ r)
    (Y : X) : ‖(r : ℂ) • Y‖ = r * ‖Y‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- If `‖Y(ω)‖ ≤ K j(ω)` and `γ j` is integrable, then `γ • Y` is integrable. -/
theorem k3_int_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (γ : ℝ → ℝ)
    (hγc : Continuous γ) (hγ0 : ∀ ω, 0 ≤ γ ω) (j : ℝ → ℝ)
    (hj : Integrable (fun ω => γ ω * j ω)) (Y : ℝ → X) (hY : Continuous Y) (K : ℝ)
    (hb : ∀ ω, ‖Y ω‖ ≤ K * j ω) : Integrable (fun ω => (γ ω : ℂ) • Y ω) := by
  refine k3_int_of_le ((Complex.continuous_ofReal.comp hγc).smul hY) hj K fun ω => ?_
  rw [k3_norm_smul (hγ0 ω)]
  calc γ ω * ‖Y ω‖ ≤ γ ω * (K * j ω) := mul_le_mul_of_nonneg_left (hb ω) (hγ0 ω)
    _ = K * (γ ω * j ω) := by ring

/-! ### Norm bounds -/

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- `‖φ(K†)‖ ≤ ‖K‖` and `‖φ(K)‖ ≤ ‖K‖`. -/
theorem k3_norm_phi_star (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖)
    (K : E →L[ℂ] E) : ‖φ (star K)‖ ≤ ‖K‖ :=
  (hφn _).trans_eq (norm_star K)

omit [FiniteDimensional ℂ G] in
/-- `‖x Z y‖ ≤ (c ‖Z‖) s` when `‖x‖, ‖y‖ ≤ s ≤ c`. -/
theorem k3_bd_sandwich {x y Z : G →L[ℂ] G} {s c : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s)
    (hsc : s ≤ c) : ‖x * Z * y‖ ≤ c * ‖Z‖ * s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  calc ‖x * Z * y‖ ≤ ‖x * Z‖ * ‖y‖ := norm_mul_le _ _
    _ ≤ (‖x‖ * ‖Z‖) * ‖y‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (s * ‖Z‖) * s := by gcongr
    _ ≤ c * ‖Z‖ * s := by gcongr

omit [FiniteDimensional ℂ G] in
/-- `‖[D, y]‖ ≤ 2 ‖D‖ ‖y‖`. -/
theorem k3_bd_comm (D y : G →L[ℂ] G) : ‖D * y - y * D‖ ≤ 2 * ‖D‖ * ‖y‖ := by
  have h1 := norm_mul_le D y
  have h2 := norm_mul_le y D
  calc ‖D * y - y * D‖ ≤ ‖D * y‖ + ‖y * D‖ := norm_sub_le _ _
    _ ≤ 2 * ‖D‖ * ‖y‖ := by nlinarith

/-- `‖x [D, y] P‖ ≤ (2 c ‖D‖ ‖P‖) s` when `‖x‖, ‖y‖ ≤ s ≤ c`. -/
theorem k3_bd_commR {x y D P : G →L[ℂ] G} {s c : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s)
    (hsc : s ≤ c) : ‖x * ((D * y - y * D) * P)‖ ≤ 2 * c * ‖D‖ * ‖P‖ * s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  have hc := k3_bd_comm D y
  calc ‖x * ((D * y - y * D) * P)‖ ≤ ‖x‖ * (‖D * y - y * D‖ * ‖P‖) := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ s * ((2 * ‖D‖ * s) * ‖P‖) := by gcongr; exact hc.trans (by gcongr)
    _ ≤ c * ((2 * ‖D‖ * s) * ‖P‖) := by gcongr
    _ = 2 * c * ‖D‖ * ‖P‖ * s := by ring

/-- `‖[D, x] y P‖ ≤ (2 c ‖D‖ ‖P‖) s` when `‖x‖, ‖y‖ ≤ s ≤ c`. -/
theorem k3_bd_commL {x y D P : G →L[ℂ] G} {s c : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s)
    (hsc : s ≤ c) : ‖(D * x - x * D) * (y * P)‖ ≤ 2 * c * ‖D‖ * ‖P‖ * s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  have hc := k3_bd_comm D x
  calc ‖(D * x - x * D) * (y * P)‖ ≤ ‖D * x - x * D‖ * (‖y‖ * ‖P‖) := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ (2 * ‖D‖ * c) * (s * ‖P‖) := by
        have hc0 : 0 ≤ c := hs.trans hsc
        have hcx : ‖D * x - x * D‖ ≤ 2 * ‖D‖ * c :=
          hc.trans (mul_le_mul_of_nonneg_left (hx.trans hsc) (by positivity))
        exact mul_le_mul hcx (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) (by positivity)
          (by positivity)
    _ = 2 * c * ‖D‖ * ‖P‖ * s := by ring

/-! ### The superoperator integrand -/

/-- The adjoint Lindblad term as a combination of left and right multiplications. -/
theorem k3_ltd_eq (J : E →L[ℂ] E) :
    LinearMap.toContinuousLinearMap (lindbladTermDual J) =
      (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J)).comp
          ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip J) -
        (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J * J) +
          (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star J * J)) := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp [lindbladTermDual, sandwich, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

omit [FiniteDimensional ℂ E] in
/-- Right multiplication has norm at most the norm of the factor. -/
theorem k3_flip_le (x : E →L[ℂ] E) : ‖(ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip x‖ ≤ ‖x‖ := by
  calc ‖(ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip x‖
      ≤ ‖(ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖x‖ := by
        gcongr
        rw [ContinuousLinearMap.opNorm_flip]
        exact ContinuousLinearMap.opNorm_mul_le ℂ _
    _ = ‖x‖ := one_mul _

/-- The norm bound `2 ‖J‖²` for the multiplication form of the adjoint Lindblad term. -/
theorem k3_ltd_norm (J : E →L[ℂ] E) :
    ‖(ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J)).comp
          ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip J) -
        (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J * J) +
          (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star J * J))‖ ≤ 2 * (‖J‖ * ‖J‖) := by
  have hJJ : ‖star J * J‖ ≤ ‖J‖ * ‖J‖ := (norm_mul_le _ _).trans_eq (by rw [norm_star])
  have h1 : ‖(ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J)).comp
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip J)‖ ≤ ‖J‖ * ‖J‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have ha := ContinuousLinearMap.opNorm_mul_apply_le ℂ (E →L[ℂ] E) (star J)
    rw [norm_star] at ha
    exact mul_le_mul ha (k3_flip_le J) (norm_nonneg _) (norm_nonneg _)
  have h3 := ContinuousLinearMap.opNorm_mul_apply_le ℂ (E →L[ℂ] E) (star J * J)
  have h4 := k3_flip_le (star J * J)
  have h5 := norm_add_le (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J * J))
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star J * J))
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖(1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star J * J) +
      (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star J * J))‖ ≤ ‖J‖ * ‖J‖ := by
    rw [norm_smul, hh]
    linarith
  exact (norm_sub_le _ _).trans (by linarith)

omit [FiniteDimensional ℂ E] in
/-- Continuity of the multiplication form along a continuous path `J`. -/
theorem k3_ltd_cont {J : ℝ → E →L[ℂ] E} (hJ : Continuous J) :
    Continuous (fun ω => (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star (J ω))).comp
          ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (J ω)) -
        (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star (J ω) * J ω) +
          (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star (J ω) * J ω))) := by
  have hs : Continuous (fun ω => star (J ω)) := continuous_star.comp hJ
  have hsJ : Continuous (fun ω => star (J ω) * J ω) := hs.mul hJ
  have hm := (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).continuous
  have hf := (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip.continuous
  have h1 : Continuous (fun ω => (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star (J ω))).comp
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (J ω))) := (hm.comp hs).clm_comp (hf.comp hJ)
  have h2 : Continuous (fun ω => ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (star (J ω) * J ω) +
      (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (star (J ω) * J ω)) :=
    (hm.comp hsJ).add (hf.comp hsJ)
  exact h1.sub (h2.const_smul (1 / 2 : ℂ))

/-- Integrability of `γ • (X ↦ J† X J - ½ {J†J, X})`. -/
theorem k3_int_ltd (γ : ℝ → ℝ) (hγc : Continuous γ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (J : ℝ → E →L[ℂ] E) (c : ℝ) (hcont : Continuous J) (hbd : ∀ ω, ‖J ω‖ ≤ c)
    (hmass : Integrable (fun ω => γ ω * ‖J ω‖)) :
    Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (J ω))) := by
  simp only [k3_ltd_eq]
  refine k3_int_smul γ hγc hγ0 _ hmass _ (k3_ltd_cont hcont) (2 * c) fun ω => ?_
  refine (k3_ltd_norm (J ω)).trans ?_
  have := hbd ω
  have h0 := norm_nonneg (J ω)
  nlinarith

/-! ### Integrability of the operator integrands -/

/-- Integrability of `γ • φ(J†) Z φ(J)`. -/
theorem k3_int_sandwich (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ)
    (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖) (γ : ℝ → ℝ) (hγc : Continuous γ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (J : ℝ → E →L[ℂ] E) (c : ℝ) (hcont : Continuous J) (hbd : ∀ ω, ‖J ω‖ ≤ c)
    (hmass : Integrable (fun ω => γ ω * ‖J ω‖)) (Z : G →L[ℂ] G) :
    Integrable (fun ω => (γ ω : ℂ) • (φ (star (J ω)) * Z * φ (J ω))) := by
  refine k3_int_smul γ hγc hγ0 _ hmass _ (((hφ.comp (continuous_star.comp hcont)).mul
    continuous_const).mul (hφ.comp hcont)) (c * ‖Z‖) fun ω => ?_
  exact k3_bd_sandwich (k3_norm_phi_star φ hφn _) (hφn _) (hbd ω)

/-- Integrability of `γ • φ(J†) [D, φ(J)] P`. -/
theorem k3_int_commR (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ)
    (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖) (γ : ℝ → ℝ) (hγc : Continuous γ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (J : ℝ → E →L[ℂ] E) (c : ℝ) (hcont : Continuous J) (hbd : ∀ ω, ‖J ω‖ ≤ c)
    (hmass : Integrable (fun ω => γ ω * ‖J ω‖)) (D P : G →L[ℂ] G) :
    Integrable (fun ω => (γ ω : ℂ) • (φ (star (J ω)) *
      ((D * φ (J ω) - φ (J ω) * D) * P))) := by
  have hb : Continuous (fun ω => φ (J ω)) := hφ.comp hcont
  refine k3_int_smul γ hγc hγ0 _ hmass _ ((hφ.comp (continuous_star.comp hcont)).mul
    (((continuous_const.mul hb).sub (hb.mul continuous_const)).mul continuous_const))
    (2 * c * ‖D‖ * ‖P‖) fun ω => ?_
  exact k3_bd_commR (k3_norm_phi_star φ hφn _) (hφn _) (hbd ω)

/-- Integrability of `γ • [D, φ(J†)] φ(J) P`. -/
theorem k3_int_commL (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ)
    (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖) (γ : ℝ → ℝ) (hγc : Continuous γ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (J : ℝ → E →L[ℂ] E) (c : ℝ) (hcont : Continuous J) (hbd : ∀ ω, ‖J ω‖ ≤ c)
    (hmass : Integrable (fun ω => γ ω * ‖J ω‖)) (D P : G →L[ℂ] G) :
    Integrable (fun ω => (γ ω : ℂ) • ((D * φ (star (J ω)) - φ (star (J ω)) * D) *
      (φ (J ω) * P))) := by
  have ha : Continuous (fun ω => φ (star (J ω))) := hφ.comp (continuous_star.comp hcont)
  refine k3_int_smul γ hγc hγ0 _ hmass _ (((continuous_const.mul ha).sub
    (ha.mul continuous_const)).mul ((hφ.comp hcont).mul continuous_const))
    (2 * c * ‖D‖ * ‖P‖) fun ω => ?_
  exact k3_bd_commL (k3_norm_phi_star φ hφn _) (hφn _) (hbd ω)

/-! ### Pointwise algebra -/

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- Pointwise: `r (x D y - ½ (φ(K†K) D + D φ(K†K))) = r x D y - ½ ((r x y) D + D (r x y))`. -/
theorem k3_W_eq (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (r : ℂ) (K : E →L[ℂ] E)
    (D : G →L[ℂ] G) :
    r • (φ (star K) * D * φ K - (1 / 2 : ℂ) • (φ (star K * K) * D + D * φ (star K * K))) =
      r • (φ (star K) * D * φ K) - (1 / 2 : ℂ) • ((r • (φ (star K) * φ K)) * D +
        D * (r • (φ (star K) * φ K))) := by
  rw [map_mul, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm (1 / 2 : ℂ) r, ← smul_sub]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- Pointwise, after multiplying by `P`: the commutator form
`(x D y - ½ (x y D + D x y)) P = ½ x [D, y] P - ½ [D, x] y P`. -/
theorem k3_WP_eq (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (r : ℂ) (K : E →L[ℂ] E)
    (D P : G →L[ℂ] G) :
    (r • (φ (star K) * D * φ K - (1 / 2 : ℂ) • (φ (star K * K) * D + D * φ (star K * K)))) * P =
      (1 / 2 : ℂ) • (r • (φ (star K) * ((D * φ K - φ K * D) * P))) -
        (1 / 2 : ℂ) • (r • ((D * φ (star K) - φ (star K) * D) * (φ K * P))) := by
  rw [map_mul]
  set x := φ (star K)
  set y := φ K
  have h1 : x * ((D * y - y * D) * P) = x * D * y * P - x * y * D * P := by noncomm_ring
  have h2 : (D * x - x * D) * (y * P) = D * x * y * P - x * D * y * P := by noncomm_ring
  have h3 : (r • (x * D * y - (1 / 2 : ℂ) • (x * y * D + D * (x * y)))) * P =
      r • (x * D * y * P - (1 / 2 : ℂ) • (x * y * D * P + D * x * y * P)) := by
    simp only [smul_mul_assoc, sub_mul, add_mul, mul_assoc]
  rw [h1, h2, h3]
  module

/-! ### Integral and sum identities -/

omit [FiniteDimensional ℂ G] in
/-- `∫ (f - ½ (g D + D g)) = ∫ f - ½ ((∫ g) D + D ∫ g)`. -/
theorem k3_int_split1 {f g : ℝ → G →L[ℂ] G} (hf : Integrable f) (hg : Integrable g)
    (D : G →L[ℂ] G) :
    ∫ ω, (f ω - (1 / 2 : ℂ) • (g ω * D + D * g ω)) =
      (∫ ω, f ω) - (1 / 2 : ℂ) • ((∫ ω, g ω) * D + D * ∫ ω, g ω) := by
  have hgD : Integrable (fun ω => g ω * D) := hg.mul_const D
  have hDg : Integrable (fun ω => D * g ω) := hg.const_mul D
  have e1 : ∫ ω, g ω * D = (∫ ω, g ω) * D := by
    have := ((ContinuousLinearMap.mul ℂ (G →L[ℂ] G)).flip D).integral_comp_comm hg
    simpa using this
  have e2 : ∫ ω, D * g ω = D * ∫ ω, g ω := by
    have := (ContinuousLinearMap.mul ℂ (G →L[ℂ] G) D).integral_comp_comm hg
    simpa using this
  have hS : Integrable (fun ω => (1 / 2 : ℂ) • (g ω * D + D * g ω)) := (hgD.add hDg).smul (1 / 2 : ℂ)
  rw [integral_sub hf hS, integral_smul, integral_add hgD hDg, e1, e2]

omit [FiniteDimensional ℂ G] in
/-- `∫ (½ u - ½ v) = ½ ∫ u - ½ ∫ v`. -/
theorem k3_int_split2 {u v : ℝ → G →L[ℂ] G} (hu : Integrable u) (hv : Integrable v) :
    ∫ ω, ((1 / 2 : ℂ) • u ω - (1 / 2 : ℂ) • v ω) =
      (1 / 2 : ℂ) • (∫ ω, u ω) - (1 / 2 : ℂ) • ∫ ω, v ω := by
  have hu' : Integrable (fun ω => (1 / 2 : ℂ) • u ω) := hu.smul (1 / 2 : ℂ)
  have hv' : Integrable (fun ω => (1 / 2 : ℂ) • v ω) := hv.smul (1 / 2 : ℂ)
  rw [integral_sub hu' hv', integral_smul, integral_smul]

omit [FiniteDimensional ℂ G] in
/-- `(∫ W) P = ∫ W P`. -/
theorem k3_int_mul_right {W : ℝ → G →L[ℂ] G} (hW : Integrable W) (P : G →L[ℂ] G) :
    (∫ ω, W ω) * P = ∫ ω, W ω * P := by
  have := ((ContinuousLinearMap.mul ℂ (G →L[ℂ] G)).flip P).integral_comp_comm hW
  simpa using this.symm

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- Finite sums: `Σ (A - ½ (B D + D B)) = Σ A - ½ ((Σ B) D + D Σ B)`. -/
theorem k3_sum_split1 {ι : Type*} [Fintype ι] (A B : ι → G →L[ℂ] G) (D : G →L[ℂ] G) :
    ∑ a, (A a - (1 / 2 : ℂ) • (B a * D + D * B a)) =
      ∑ a, A a - (1 / 2 : ℂ) • ((∑ a, B a) * D + D * ∑ a, B a) := by
  rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.smul_sum]

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- Finite sums: `Σ (½ U - ½ V) = ½ Σ U - ½ Σ V`. -/
theorem k3_sum_split2 {ι : Type*} [Fintype ι] (U V : ι → G →L[ℂ] G) :
    ∑ a, ((1 / 2 : ℂ) • U a - (1 / 2 : ℂ) • V a) =
      (1 / 2 : ℂ) • ∑ a, U a - (1 / 2 : ℂ) • ∑ a, V a := by
  rw [Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]

/-! ### The step -/

/-- Integrability and the two splittings of `Σ_a ∫ γ (φ(J)† D φ(J) - ½ {φ(J†J), D})`, for a
continuous star homomorphism `φ` of norm at most one, a continuous weight `γ ≥ 0`, and continuous
bounded `J_a` with `γ ‖J_a‖` integrable: each integrand is continuous and bounded by a constant
times `γ ‖J_a‖`; the identities follow from linearity of the integral, the exchange of the integral
with left and right multiplication, and the pointwise identity
`J†DJ - ½J†JD - ½DJ†J = ½ J†[D, J] - ½ [D, J†] J`. -/
theorem d55_split_pf {ι : Type*} [Fintype ι] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Continuous φ) (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖) (γ : ℝ → ℝ) (hγc : Continuous γ)
    (hγ0 : ∀ ω, 0 ≤ γ ω) (J : ι → ℝ → E →L[ℂ] E) (c : ι → ℝ) (hcont : ∀ a, Continuous (J a))
    (hbd : ∀ a ω, ‖J a ω‖ ≤ c a) (hmass : ∀ a, Integrable (fun ω => γ ω * ‖J a ω‖))
    (D P : G →L[ℂ] G) :
    (∀ a, Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (J a ω)))) ∧
    (∀ a (Z : G →L[ℂ] G),
      Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) * Z * φ (J a ω)))) ∧
    (∀ a, Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) *
      ((D * φ (J a ω) - φ (J a ω) * D) * P)))) ∧
    (∀ a, Integrable (fun ω => (γ ω : ℂ) • ((D * φ (star (J a ω)) - φ (star (J a ω)) * D) *
      (φ (J a ω) * P)))) ∧
    ∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω) -
        (1 / 2 : ℂ) • (φ (star (J a ω) * J a ω) * D + D * φ (star (J a ω) * J a ω))) =
      (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω))) -
        (1 / 2 : ℂ) • ((∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * φ (J a ω))) * D +
          D * ∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * φ (J a ω))) ∧
    (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω) -
        (1 / 2 : ℂ) • (φ (star (J a ω) * J a ω) * D + D * φ (star (J a ω) * J a ω)))) * P =
      (1 / 2 : ℂ) • (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) *
          ((D * φ (J a ω) - φ (J a ω) * D) * P))) -
        (1 / 2 : ℂ) • (∑ a, ∫ ω, (γ ω : ℂ) • ((D * φ (star (J a ω)) - φ (star (J a ω)) * D) *
          (φ (J a ω) * P))) := by
  have hZ : ∀ a (Z : G →L[ℂ] G),
      Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) * Z * φ (J a ω))) := fun a Z =>
    k3_int_sandwich φ hφ hφn γ hγc hγ0 (J a) (c a) (hcont a) (hbd a) (hmass a) Z
  have hg : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) * φ (J a ω))) := fun a => by
    simpa only [mul_one] using hZ a 1
  have hX := fun a => k3_int_commR φ hφ hφn γ hγc hγ0 (J a) (c a) (hcont a) (hbd a) (hmass a) D P
  have hY := fun a => k3_int_commL φ hφ hφn γ hγc hγ0 (J a) (c a) (hcont a) (hbd a) (hmass a) D P
  have hW : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω) -
      (1 / 2 : ℂ) • (φ (star (J a ω) * J a ω) * D + D * φ (star (J a ω) * J a ω)))) := fun a => by
    simp only [k3_W_eq]
    exact (hZ a D).sub ((((hg a).mul_const D).add ((hg a).const_mul D)).smul (1 / 2 : ℂ))
  refine ⟨fun a => k3_int_ltd γ hγc hγ0 (J a) (c a) (hcont a) (hbd a) (hmass a), hZ, hX, hY,
    ?_, ?_⟩
  · rw [← k3_sum_split1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [k3_W_eq]
    exact k3_int_split1 (hZ a D) (hg a) D
  · rw [Finset.sum_mul, ← k3_sum_split2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [k3_int_mul_right (hW a) P]
    simp only [k3_WP_eq]
    exact k3_int_split2 (hX a) (hY a)

end PassiveMemory
