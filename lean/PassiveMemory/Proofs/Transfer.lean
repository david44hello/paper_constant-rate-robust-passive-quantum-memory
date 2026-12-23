-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transfer of energy confinement to a decoded observable

For a density operator `ρ`, an operator `M` and an orthogonal projection `Q`, the number
`|Tr(M ρ)|` is at most `‖M Q‖ + ‖M‖ · sqrt(Tr((1 - Q) ρ))`. We prove this in an orthonormal
eigenbasis of `ρ`, using the inequality `x ≤ λ/2 + x²/(2λ)` in place of Cauchy–Schwarz.
Integrating the resulting pointwise bound in time gives the decoded-observable estimate.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- The trace of `X ρ`, computed in an orthonormal eigenbasis of a symmetric `ρ`. -/
lemma tr_trace_mul_eq_sum (X ρ : E →L[ℂ] E) (hS : (ρ : E →ₗ[ℂ] E).IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    tr (X * ρ) = ∑ i, (hS.eigenvalues hn i : ℂ) *
      ⟪hS.eigenvectorBasis hn i, X (hS.eigenvectorBasis hn i)⟫_ℂ := by
  unfold tr
  rw [LinearMap.trace_eq_sum_inner _ (hS.eigenvectorBasis hn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ρ (hS.eigenvectorBasis hn i) = (hS.eigenvalues hn i : ℂ) • hS.eigenvectorBasis hn i :=
    hS.apply_eigenvectorBasis hn i
  change ⟪_, X (ρ _)⟫_ℂ = _
  rw [h, map_smul, inner_smul_right]

omit [CompleteSpace E] in
/-- The eigenvalues of a density operator sum to one. -/
lemma tr_sum_eigenvalues (ρ : E →L[ℂ] E) (hρ : ρ.IsPositive) (htr : tr ρ = 1) {n : ℕ}
    (hn : Module.finrank ℂ E = n) : ∑ i, hρ.isSymmetric.eigenvalues hn i = 1 := by
  have h := hρ.isSymmetric.trace_eq_sum_eigenvalues hn
  unfold tr at htr
  rw [htr] at h
  have h2 : ((∑ i, hρ.isSymmetric.eigenvalues hn i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact h.symm
  exact Complex.ofReal_injective h2

omit [CompleteSpace E] in
/-- `|Tr(X ρ)| ≤ Σᵢ rᵢ ‖X eᵢ‖` for a positive `ρ` with eigenpairs `(rᵢ, eᵢ)`. -/
lemma tr_norm_tr_mul_le_sum (X ρ : E →L[ℂ] E) (hρ : ρ.IsPositive) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    ‖tr (X * ρ)‖ ≤ ∑ i, hρ.isSymmetric.eigenvalues hn i *
      ‖X (hρ.isSymmetric.eigenvectorBasis hn i)‖ := by
  rw [tr_trace_mul_eq_sum X ρ hρ.isSymmetric hn]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hr := hρ.toLinearMap.nonneg_eigenvalues hn i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ?_ hr
  calc ‖⟪hρ.isSymmetric.eigenvectorBasis hn i, X (hρ.isSymmetric.eigenvectorBasis hn i)⟫_ℂ‖
      ≤ ‖hρ.isSymmetric.eigenvectorBasis hn i‖ * ‖X (hρ.isSymmetric.eigenvectorBasis hn i)‖ :=
        norm_inner_le_norm _ _
    _ = ‖X (hρ.isSymmetric.eigenvectorBasis hn i)‖ := by
        rw [OrthonormalBasis.norm_eq_one, one_mul]

omit [FiniteDimensional ℂ E] in
/-- For a self-adjoint idempotent `P`, `Re ⟪x, P x⟫ = ‖P x‖²`. -/
lemma tr_re_inner_proj (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hPP : P * P = P) (x : E) :
    (⟪x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
  have h : ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    calc ⟪x, P x⟫_ℂ = ⟪x, (P * P) x⟫_ℂ := by rw [hPP]
      _ = ⟪x, P (P x)⟫_ℂ := rfl
      _ = ⟪P x, P x⟫_ℂ := (hP.isSymmetric x (P x)).symm
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P x)

/-- `Re Tr(P ρ) = Σᵢ rᵢ ‖P eᵢ‖²` for a self-adjoint idempotent `P` and a positive `ρ`. -/
lemma tr_re_tr_proj_mul (P ρ : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hρ : ρ.IsPositive) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (tr (P * ρ)).re = ∑ i, hρ.isSymmetric.eigenvalues hn i *
      ‖P (hρ.isSymmetric.eigenvectorBasis hn i)‖ ^ 2 := by
  rw [tr_trace_mul_eq_sum P ρ hρ.isSymmetric hn, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, tr_re_inner_proj P hP hPP]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- `‖M x‖ ≤ ‖M Q‖ ‖x‖ + ‖M‖ ‖(1 - Q) x‖`. -/
lemma tr_norm_apply_le (M Q : E →L[ℂ] E) (x : E) :
    ‖M x‖ ≤ ‖M * Q‖ * ‖x‖ + ‖M‖ * ‖(1 - Q) x‖ := by
  have h : M x = (M * Q) x + M ((1 - Q) x) := by
    change M x = M (Q x) + M (x - Q x)
    rw [map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((M * Q).le_opNorm x) (M.le_opNorm _))

/-- The inequality `x ≤ λ/2 + x²/(2λ)` for `λ > 0`. -/
lemma tr_le_half_add_sq_div {x lam : ℝ} (hlam : 0 < lam) : x ≤ lam / 2 + x ^ 2 / (2 * lam) := by
  rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - lam)]

/-- Pointwise bound: if `ρ` is a density operator, `Q` an orthogonal projection,
`‖M‖ ≤ p`, `‖M Q‖ ≤ p a` and `Re Tr((1 - Q) ρ) ≤ 3 a²`, then `|Tr(M ρ)| ≤ (1 + √3) p a`. -/
lemma tr_norm_tr_le (Q M ρ : E →L[ℂ] E) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (hρ : IsDensity ρ) {p a : ℝ} (ha : 0 < a) (hMp : ‖M‖ ≤ p) (hMQ : ‖M * Q‖ ≤ p * a)
    (hconf : (tr ((1 - Q) * ρ)).re ≤ 3 * a ^ 2) :
    ‖tr (M * ρ)‖ ≤ (1 + Real.sqrt 3) * p * a := by
  obtain ⟨hpos, htr⟩ := hρ
  have hn : Module.finrank ℂ E = Module.finrank ℂ E := rfl
  set r := hpos.isSymmetric.eigenvalues hn with hr_def
  set e := hpos.isSymmetric.eigenvectorBasis hn with he_def
  have hr : ∀ i, 0 ≤ r i := hpos.toLinearMap.nonneg_eigenvalues hn
  have hsum : ∑ i, r i = 1 := tr_sum_eigenvalues ρ hpos htr hn
  have hP : IsSelfAdjoint (1 - Q) := (IsSelfAdjoint.one (R := E →L[ℂ] E)).sub hQ
  have hPP : (1 - Q) * (1 - Q) = 1 - Q := (show IsIdempotentElem Q from hQQ).one_sub
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set lam := Real.sqrt 3 * a with hlam_def
  have hlam : 0 < lam := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ha
  set K := ‖M * Q‖ + ‖M‖ * (lam / 2) with hK_def
  set L := ‖M‖ / (2 * lam) with hL_def
  have hterm : ∀ i, ‖M (e i)‖ ≤ K + L * ‖(1 - Q) (e i)‖ ^ 2 := by
    intro i
    have h1 := tr_norm_apply_le M Q (e i)
    have h2 := tr_le_half_add_sq_div (x := ‖(1 - Q) (e i)‖) hlam
    rw [e.norm_eq_one, mul_one] at h1
    have h4 : ‖M‖ * ‖(1 - Q) (e i)‖ ≤ ‖M‖ * (lam / 2 + ‖(1 - Q) (e i)‖ ^ 2 / (2 * lam)) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h5 : ‖M‖ * (lam / 2 + ‖(1 - Q) (e i)‖ ^ 2 / (2 * lam)) =
        ‖M‖ * (lam / 2) + L * ‖(1 - Q) (e i)‖ ^ 2 := by
      rw [hL_def]; ring
    linarith
  have hy := tr_re_tr_proj_mul (1 - Q) ρ hP hPP hpos hn
  have hsplit : ∑ i, r i * (K + L * ‖(1 - Q) (e i)‖ ^ 2) = K + L * (tr ((1 - Q) * ρ)).re := by
    rw [hy]
    have h6 : ∀ i, r i * (K + L * ‖(1 - Q) (e i)‖ ^ 2) =
        K * r i + L * (r i * ‖(1 - Q) (e i)‖ ^ 2) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, mul_one]
  have hbound : K + L * (tr ((1 - Q) * ρ)).re ≤ (1 + Real.sqrt 3) * p * a := by
    have hd : 3 * a ^ 2 / (2 * lam) = lam / 2 := by
      rw [div_eq_iff (by positivity), hlam_def]
      linear_combination (-a ^ 2) * h3
    have hLy : L * (tr ((1 - Q) * ρ)).re ≤ ‖M‖ * (lam / 2) := by
      calc L * (tr ((1 - Q) * ρ)).re = ‖M‖ * ((tr ((1 - Q) * ρ)).re / (2 * lam)) := by
            rw [hL_def]; ring
        _ ≤ ‖M‖ * (3 * a ^ 2 / (2 * lam)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hconf (by positivity))
              (norm_nonneg _)
        _ = ‖M‖ * (lam / 2) := by rw [hd]
    have hMl : ‖M‖ * lam ≤ p * lam := mul_le_mul_of_nonneg_right hMp hlam.le
    have hpl : p * lam = Real.sqrt 3 * p * a := by rw [hlam_def]; ring
    rw [hK_def]
    linarith
  calc ‖tr (M * ρ)‖ ≤ ∑ i, r i * ‖M (e i)‖ := tr_norm_tr_mul_le_sum M ρ hpos hn
    _ ≤ ∑ i, r i * (K + L * ‖(1 - Q) (e i)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hr i)
    _ = K + L * (tr ((1 - Q) * ρ)).re := hsplit
    _ ≤ (1 + Real.sqrt 3) * p * a := hbound

/-- **Lemma 4.2**, the decoded-observable estimate. -/
theorem lemma_4_2_observable_proof (Q D : E →L[ℂ] E) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (ρ M : ℝ → E →L[ℂ] E) (n : ℕ) (κ₀ p : ℝ) (hκ₀ : 0 < κ₀) (hp : 0 < p)
    (hρ : ∀ t, 0 ≤ t → IsDensity (ρ t))
    (hconf : ∀ t, 0 ≤ t → (tr ((1 - Q) * ρ t)).re ≤ 3 * Real.exp (-κ₀ * n))
    (hM : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      ‖M t‖ ≤ p ∧ ‖M t * Q‖ ≤ p * Real.exp (-κ₀ * n / 2))
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (M s * ρ s)) MeasureTheory.volume 0 t)
    (hFTC : ∀ t, 0 ≤ t → tr (D * ρ t) - tr (D * ρ 0) = ∫ s in (0 : ℝ)..t, tr (M s * ρ s))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (κ₀ * n / 4)) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht : t ≤ Real.exp (κ₀ / 8 * n)) :
    ‖tr (D * (ρ t - ρ 0))‖ ≤ Real.exp (-(κ₀ / 8) * n) := by
  set a := Real.exp (-κ₀ * n / 2) with ha_def
  have ha : 0 < a := Real.exp_pos _
  have ha2 : Real.exp (-κ₀ * n) = a ^ 2 := by
    rw [sq, ha_def, ← Real.exp_add]
    congr 1
    ring
  have hC : (1 + Real.sqrt 3) * p * a ≤ Real.exp (-κ₀ * n / 4) := by
    calc (1 + Real.sqrt 3) * p * a ≤ Real.exp (κ₀ * n / 4) * a :=
          mul_le_mul_of_nonneg_right hsize ha.le
      _ = Real.exp (-κ₀ * n / 4) := by
          rw [ha_def, ← Real.exp_add]
          congr 1
          ring
  have hpt : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t →
      ‖tr (M s * ρ s)‖ ≤ Real.exp (-κ₀ * n / 4) := by
    filter_upwards [hM] with s hs hmem
    have hs0 : 0 ≤ s := by
      rw [Set.uIoc_of_le ht₀] at hmem
      exact hmem.1.le
    obtain ⟨h1, h2⟩ := hs hs0
    have h3 : (tr ((1 - Q) * ρ s)).re ≤ 3 * a ^ 2 := by
      rw [← ha2]
      exact hconf s hs0
    exact (tr_norm_tr_le Q (M s) (ρ s) hQ hQQ (hρ s hs0) ha h1 h2 h3).trans hC
  have hlin : tr (D * (ρ t - ρ 0)) = tr (D * ρ t) - tr (D * ρ 0) := by
    rw [mul_sub]
    unfold tr
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub]
  rw [hlin, hFTC t ht₀]
  calc ‖∫ s in (0 : ℝ)..t, tr (M s * ρ s)‖ ≤ Real.exp (-κ₀ * n / 4) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const_ae hpt
    _ ≤ Real.exp (-κ₀ * n / 4) * Real.exp (κ₀ / 8 * n) := by
        rw [sub_zero, abs_of_nonneg ht₀]
        exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = Real.exp (-(κ₀ / 8) * n) := by
        rw [← Real.exp_add]
        congr 1
        ring

end PassiveMemory
