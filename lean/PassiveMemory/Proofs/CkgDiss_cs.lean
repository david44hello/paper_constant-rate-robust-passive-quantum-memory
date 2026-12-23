-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Operator Cauchy–Schwarz for integrals of sandwiched operators

For `M = Σ_a ∫ γ X_a† Z Y_a` with the quadratic-form bounds `Σ_a ∫ γ ‖X_a u‖² ≤ c_X ‖u‖²` and
`Σ_a ∫ γ ‖Y_a v‖² ≤ c_Y ‖v‖²`, we prove `‖M‖ ≤ ‖Z‖ √(c_X c_Y)`.

The matrix element `⟨u, M v⟩` equals `Σ_a ∫ γ ⟨X_a u, Z Y_a v⟩`; the pointwise inequality
`x y ≤ (s/2) x² + (1/(2s)) y²` (for every `s > 0`) bounds it by
`‖Z‖ ((s/2) c_X ‖u‖² + (1/(2s)) c_Y ‖v‖²)`; optimising over `s` gives
`|⟨u, M v⟩| ≤ ‖Z‖ √(c_X c_Y) ‖u‖ ‖v‖`, and `u = M v` gives the operator-norm bound.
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

/-- The weighted arithmetic–geometric mean inequality `x y ≤ (s/2) x² + (1/(2s)) y²`, `s > 0`. -/
theorem k4_amgm (x y s : ℝ) (hs : 0 < s) :
    x * y ≤ s / 2 * x ^ 2 + 1 / (2 * s) * y ^ 2 := by
  have h : s / 2 * x ^ 2 + 1 / (2 * s) * y ^ 2 - x * y = (s * x - y) ^ 2 / (2 * s) := by
    field_simp
    ring
  have h2 : 0 ≤ (s * x - y) ^ 2 / (2 * s) := by positivity
  linarith

/-- If `a ≤ K (s/2) p + K (1/(2s)) q` for every `s > 0`, with `K, p, q ≥ 0`, then
`a ≤ K √(p q)`. -/
theorem k4_opt (a K p q : ℝ) (hK : 0 ≤ K) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ s : ℝ, 0 < s → a ≤ K * (s / 2) * p + K * (1 / (2 * s)) * q) :
    a ≤ K * Real.sqrt (p * q) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (by positivity)
  have hKpos : 0 < K := by
    rcases eq_or_lt_of_le hK with hK0 | hK0
    · have := h 1 one_pos
      rw [← hK0] at this
      linarith
    · exact hK0
  rcases eq_or_lt_of_le hp with hp0 | hppos
  · exfalso
    have hs : 0 < (K * q + 1) / a := by positivity
    have h1 := h _ hs
    rw [← hp0, mul_zero, zero_add] at h1
    have e : K * (1 / (2 * ((K * q + 1) / a))) * q = a * (K * q) / (2 * (K * q + 1)) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hK hq]
  · have hs : 0 < a / (K * p) := by positivity
    have h1 := h _ hs
    have e : K * (a / (K * p) / 2) * p + K * (1 / (2 * (a / (K * p)))) * q =
        a / 2 + K ^ 2 * p * q / (2 * a) := by
      field_simp
    rw [e] at h1
    have h2 : a / 2 ≤ K ^ 2 * p * q / (2 * a) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    have hsq : (K * Real.sqrt (p * q)) ^ 2 = K ^ 2 * p * q := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h3 : a ^ 2 ≤ (K * Real.sqrt (p * q)) ^ 2 := by
      rw [hsq]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3

omit [FiniteDimensional ℂ G] in
/-- Pointwise bound on one matrix element of `γ X† Z Y`. -/
theorem k4_pt (γ : ℝ) (hγ : 0 ≤ γ) (X Y Z : G →L[ℂ] G) (u v : G) (s : ℝ) (hs : 0 < s) :
    ‖⟪u, ((γ : ℂ) • (star X * Z * Y)) v⟫_ℂ‖ ≤
      ‖Z‖ * (s / 2) * (γ * ‖X u‖ ^ 2) + ‖Z‖ * (1 / (2 * s)) * (γ * ‖Y v‖ ^ 2) := by
  have e : ⟪u, ((γ : ℂ) • (star X * Z * Y)) v⟫_ℂ = (γ : ℂ) * ⟪X u, Z (Y v)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    change ⟪u, (γ : ℂ) • (ContinuousLinearMap.adjoint X) (Z (Y v))⟫_ℂ = _
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rw [e, norm_mul, Complex.norm_of_nonneg hγ]
  have h1 : ‖⟪X u, Z (Y v)⟫_ℂ‖ ≤ ‖Z‖ * (‖X u‖ * ‖Y v‖) := by
    calc ‖⟪X u, Z (Y v)⟫_ℂ‖ ≤ ‖X u‖ * ‖Z (Y v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖X u‖ * (‖Z‖ * ‖Y v‖) := by gcongr; exact Z.le_opNorm _
      _ = ‖Z‖ * (‖X u‖ * ‖Y v‖) := by ring
  have h2 := k4_amgm ‖X u‖ ‖Y v‖ s hs
  have hZγ : 0 ≤ γ * ‖Z‖ := mul_nonneg hγ (norm_nonneg _)
  calc γ * ‖⟪X u, Z (Y v)⟫_ℂ‖ ≤ γ * (‖Z‖ * (‖X u‖ * ‖Y v‖)) := by gcongr
    _ = (γ * ‖Z‖) * (‖X u‖ * ‖Y v‖) := by ring
    _ ≤ (γ * ‖Z‖) * (s / 2 * ‖X u‖ ^ 2 + 1 / (2 * s) * ‖Y v‖ ^ 2) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℂ G] in
/-- One summand: `‖∫ ⟨u, F(ω) v⟩‖ ≤ ‖Z‖ (s/2) ∫ γ ‖X u‖² + ‖Z‖ (1/(2s)) ∫ γ ‖Y v‖²`. -/
theorem k4_term (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω) (X Y : ℝ → G →L[ℂ] G) (Z : G →L[ℂ] G)
    (u v : G) (hXi : Integrable (fun ω => γ ω * ‖X ω u‖ ^ 2))
    (hYi : Integrable (fun ω => γ ω * ‖Y ω v‖ ^ 2)) (s : ℝ) (hs : 0 < s) :
    ∫ ω, ‖⟪u, ((γ ω : ℂ) • (star (X ω) * Z * Y ω)) v⟫_ℂ‖ ≤
      ‖Z‖ * (s / 2) * (∫ ω, γ ω * ‖X ω u‖ ^ 2) +
        ‖Z‖ * (1 / (2 * s)) * (∫ ω, γ ω * ‖Y ω v‖ ^ 2) := by
  have hint : Integrable (fun ω => ‖Z‖ * (s / 2) * (γ ω * ‖X ω u‖ ^ 2) +
      ‖Z‖ * (1 / (2 * s)) * (γ ω * ‖Y ω v‖ ^ 2)) :=
    (hXi.const_mul _).add (hYi.const_mul _)
  calc ∫ ω, ‖⟪u, ((γ ω : ℂ) • (star (X ω) * Z * Y ω)) v⟫_ℂ‖
      ≤ ∫ ω, (‖Z‖ * (s / 2) * (γ ω * ‖X ω u‖ ^ 2) +
          ‖Z‖ * (1 / (2 * s)) * (γ ω * ‖Y ω v‖ ^ 2)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall fun ω => k4_pt (γ ω) (hγ ω) (X ω) (Y ω) Z u v s hs)
    _ = _ := by
        rw [integral_add (hXi.const_mul _) (hYi.const_mul _), integral_const_mul,
          integral_const_mul]

omit [FiniteDimensional ℂ G] in
/-- The matrix-element bound for every `s > 0`. -/
theorem k4_inner_s {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω)
    (X Y : ι → ℝ → G →L[ℂ] G) (Z : G →L[ℂ] G) (cX cY : ℝ)
    (hXi : ∀ a u, Integrable (fun ω => γ ω * ‖X a ω u‖ ^ 2))
    (hYi : ∀ a v, Integrable (fun ω => γ ω * ‖Y a ω v‖ ^ 2))
    (hX : ∀ u, ∑ a, ∫ ω, γ ω * ‖X a ω u‖ ^ 2 ≤ cX * ‖u‖ ^ 2)
    (hY : ∀ v, ∑ a, ∫ ω, γ ω * ‖Y a ω v‖ ^ 2 ≤ cY * ‖v‖ ^ 2)
    (hXY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (star (X a ω) * Z * Y a ω)))
    (u v : G) (s : ℝ) (hs : 0 < s) :
    ‖⟪u, (∑ a, ∫ ω, (γ ω : ℂ) • (star (X a ω) * Z * Y a ω)) v⟫_ℂ‖ ≤
      ‖Z‖ * (s / 2) * (cX * ‖u‖ ^ 2) + ‖Z‖ * (1 / (2 * s)) * (cY * ‖v‖ ^ 2) := by
  set L : (G →L[ℂ] G) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ G v) with hL
  have hLT : ∀ T : G →L[ℂ] G, L T = ⟪u, T v⟫_ℂ := fun T => by
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
  rw [← hLT, map_sum]
  have hterm : ∀ a, ‖L (∫ ω, (γ ω : ℂ) • (star (X a ω) * Z * Y a ω))‖ ≤
      ‖Z‖ * (s / 2) * (∫ ω, γ ω * ‖X a ω u‖ ^ 2) +
        ‖Z‖ * (1 / (2 * s)) * (∫ ω, γ ω * ‖Y a ω v‖ ^ 2) := fun a => by
    rw [← ContinuousLinearMap.integral_comp_comm L (hXY a)]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [hLT]
    exact k4_term γ hγ (X a) (Y a) Z u v (hXi a u) (hYi a v) s hs
  have hZs : 0 ≤ ‖Z‖ * (s / 2) := by positivity
  have hZs' : 0 ≤ ‖Z‖ * (1 / (2 * s)) := by positivity
  calc ‖∑ a, L (∫ ω, (γ ω : ℂ) • (star (X a ω) * Z * Y a ω))‖
      ≤ ∑ a, ‖L (∫ ω, (γ ω : ℂ) • (star (X a ω) * Z * Y a ω))‖ := norm_sum_le _ _
    _ ≤ ∑ a, (‖Z‖ * (s / 2) * (∫ ω, γ ω * ‖X a ω u‖ ^ 2) +
        ‖Z‖ * (1 / (2 * s)) * (∫ ω, γ ω * ‖Y a ω v‖ ^ 2)) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = ‖Z‖ * (s / 2) * (∑ a, ∫ ω, γ ω * ‖X a ω u‖ ^ 2) +
        ‖Z‖ * (1 / (2 * s)) * (∑ a, ∫ ω, γ ω * ‖Y a ω v‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hX u) hZs)
        (mul_le_mul_of_nonneg_left (hY v) hZs')

omit [FiniteDimensional ℂ G] in
/-- The matrix-element bound `|⟨u, M v⟩| ≤ ‖Z‖ √(c_X c_Y) ‖u‖ ‖v‖`. -/
theorem k4_inner {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω)
    (X Y : ι → ℝ → G →L[ℂ] G) (Z : G →L[ℂ] G) (cX cY : ℝ) (hcX : 0 ≤ cX) (hcY : 0 ≤ cY)
    (hXi : ∀ a u, Integrable (fun ω => γ ω * ‖X a ω u‖ ^ 2))
    (hYi : ∀ a v, Integrable (fun ω => γ ω * ‖Y a ω v‖ ^ 2))
    (hX : ∀ u, ∑ a, ∫ ω, γ ω * ‖X a ω u‖ ^ 2 ≤ cX * ‖u‖ ^ 2)
    (hY : ∀ v, ∑ a, ∫ ω, γ ω * ‖Y a ω v‖ ^ 2 ≤ cY * ‖v‖ ^ 2)
    (hXY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (star (X a ω) * Z * Y a ω)))
    (u v : G) :
    ‖⟪u, (∑ a, ∫ ω, (γ ω : ℂ) • (star (X a ω) * Z * Y a ω)) v⟫_ℂ‖ ≤
      ‖Z‖ * Real.sqrt (cX * cY) * (‖u‖ * ‖v‖) := by
  have h := k4_opt _ ‖Z‖ (cX * ‖u‖ ^ 2) (cY * ‖v‖ ^ 2) (norm_nonneg _) (by positivity)
    (by positivity) (fun s hs => k4_inner_s γ hγ X Y Z cX cY hXi hYi hX hY hXY u v s hs)
  have e : Real.sqrt (cX * ‖u‖ ^ 2 * (cY * ‖v‖ ^ 2)) = Real.sqrt (cX * cY) * (‖u‖ * ‖v‖) := by
    rw [show cX * ‖u‖ ^ 2 * (cY * ‖v‖ ^ 2) = (cX * cY) * (‖u‖ * ‖v‖) ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg hcX hcY), Real.sqrt_sq (by positivity)]
  rw [e] at h
  linarith

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- From a matrix-element bound `|⟨u, M v⟩| ≤ K ‖u‖ ‖v‖` to the operator-norm bound `‖M‖ ≤ K`. -/
theorem k4_opNorm (M : G →L[ℂ] G) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u v : G, ‖⟪u, M v⟫_ℂ‖ ≤ K * (‖u‖ * ‖v‖)) : ‖M‖ ≤ K := by
  refine M.opNorm_le_bound hK fun v => ?_
  have h1 := h (M v) v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases eq_or_lt_of_le (norm_nonneg (M v)) with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith

/-- Operator Cauchy–Schwarz: `‖Σ_a ∫ γ X_a† Z Y_a‖ ≤ ‖Z‖ √(c_X c_Y)` when the quadratic forms
`Σ_a ∫ γ ‖X_a u‖²` and `Σ_a ∫ γ ‖Y_a v‖²` are at most `c_X ‖u‖²` and `c_Y ‖v‖²`. -/
theorem d55_cs_pf {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω)
    (X Xd Y : ι → ℝ → G →L[ℂ] G) (hXd : ∀ a ω, Xd a ω = star (X a ω)) (Z : G →L[ℂ] G)
    (cX cY : ℝ) (hcX : 0 ≤ cX) (hcY : 0 ≤ cY)
    (hXi : ∀ a u, Integrable (fun ω => γ ω * ‖X a ω u‖ ^ 2))
    (hYi : ∀ a v, Integrable (fun ω => γ ω * ‖Y a ω v‖ ^ 2))
    (hX : ∀ u, ∑ a, ∫ ω, γ ω * ‖X a ω u‖ ^ 2 ≤ cX * ‖u‖ ^ 2)
    (hY : ∀ v, ∑ a, ∫ ω, γ ω * ‖Y a ω v‖ ^ 2 ≤ cY * ‖v‖ ^ 2)
    (hXY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (Xd a ω * Z * Y a ω))) :
    ‖∑ a, ∫ ω, (γ ω : ℂ) • (Xd a ω * Z * Y a ω)‖ ≤ ‖Z‖ * Real.sqrt (cX * cY) := by
  have hXd' : Xd = fun a ω => star (X a ω) := funext fun a => funext fun ω => hXd a ω
  subst hXd'
  exact k4_opNorm _ _ (by positivity)
    (k4_inner γ hγ X Y Z cX cY hcX hcY hXi hYi hX hY hXY)

end PassiveMemory
