-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.FilteredBounds
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The commutator bound for one evolved jump operator on `E ⊗ R`

Lemma 5.1(b) is stated for jump operators of norm at most one. Here it is transported to
`E ⊗ R` through the star homomorphism `X ↦ X ⊗ I` and extended to a jump operator `A` of any
norm, by applying it to `A / ‖A‖` and multiplying the bound by `‖A‖`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The zero operator has norm zero (stated for an abstract space, to be instantiated). -/
theorem k7_norm_zero_le : ‖(0 : G →L[ℂ] G)‖ ≤ 0 := norm_zero.le

/-- A scalar factor comes out of a restricted commutator, in norm. -/
theorem k7_norm_comm_smul (a : ℂ) (D Y Q : G →L[ℂ] G) :
    ‖(D * (a • Y) - (a • Y) * D) * Q‖ = ‖a‖ * ‖(D * Y - Y * D) * Q‖ := by
  rw [h3_comm_smul, norm_smul]

/-- A scalar multiple of a vanishing restricted commutator vanishes. -/
theorem k7_comm_smul_zero (a : ℂ) (D Y Q : G →L[ℂ] G) (h : (D * Y - Y * D) * Q = 0) :
    (D * (a • Y) - (a • Y) * D) * Q = 0 := by
  rw [h3_comm_smul, h, smul_zero]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is linear in the evolved operator: `(c S)(t) = c S(t)`. -/
theorem k7_heis_smul (H S : E →L[ℂ] E) (c : ℂ) (t : ℝ) :
    heis H (c • S) t = c • heis H S t := by
  unfold heis
  rw [mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- Bandwidth is invariant under scalar multiples. -/
theorem k7_band_smul {H₀ A : E →L[ℂ] E} {B : ℝ} (h : HasBandwidth H₀ A B) (c : ℂ) :
    HasBandwidth H₀ (c • A) B := by
  intro s
  rw [mul_smul_comm, smul_mul_assoc, h s, smul_zero]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A nonzero operator is `‖A‖` times an operator of norm one. -/
theorem k7_normalize (A : E →L[ℂ] E) (hA : A ≠ 0) :
    ∃ c : ℂ, ‖c • A‖ = 1 ∧ A = (‖A‖ : ℂ) • (c • A) := by
  have hn : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hc : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨(‖A‖ : ℂ)⁻¹, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ hn
  · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Lemma 5.1(b) on `E ⊗ R` for a jump operator `A` of any norm: under the hypotheses of
Lemma 5.1(b), with all operators of `E` tensored with the identity of `R`,
`‖[D, A(t) ⊗ I] (Q_j ⊗ I)‖ ≤ ‖A‖ (6 + 4 ε n |t|) e^{-η n}` for `0 ≤ j ≤ 12`.
The case `A = 0` is trivial; otherwise Lemma 5.1(b) is applied on `E ⊗ R` to `(A / ‖A‖) ⊗ I`,
and both sides scale linearly in `‖A‖`. -/
theorem d55_comm_lift_pf (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hAband : HasBandwidth H₀ A B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (t j : ℝ) (hj₀ : 0 ≤ j) (hj : j ≤ 12) :
    ‖(D * (heis (H₀ + V) A t).rTensor R - (heis (H₀ + V) A t).rTensor R * D) *
        (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
      ‖A‖ * ((6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n)) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  by_cases hA0 : A = 0
  · subst hA0
    simp only [heis, mul_zero, zero_mul, ContinuousLinearMap.rTensor_zero, sub_self, norm_zero]
    exact k7_norm_zero_le
  obtain ⟨c, hS1, hAeq⟩ := k7_normalize A hA0
  let φ := referenceLift (E := E) R
  have hφ : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφn : ∀ X : E →L[ℂ] E, ‖φ X‖ ≤ ‖X‖ := fun X => ContinuousLinearMap.norm_rTensor_le R X
  have hDV' : (D * φ V - φ V * D) * specProj (φ H₀) (16 * lam * n) = 0 := by
    rw [← specProj_map φ hH₀]
    exact hDV
  have hDS' : (D * φ (c • A) - φ (c • A) * D) * specProj (φ H₀) (16 * lam * n) = 0 := by
    rw [← specProj_map φ hH₀, map_smul]
    exact k7_comm_smul_zero c D (φ A) _ hDA
  have key := lemma_5_1_b_proof (φ H₀) (φ V) (φ (c • A)) D (hH₀.map φ) (hV.map φ) n hn B lam ε
    hB hlam hBn ((hφn V).trans hVn) hε (h3_band_map φ hband hH₀)
    (h3_band_map φ (k7_band_smul hAband c) hH₀) ((hφn _).trans hS1.le) hD hDH₀ hDV' hDS'
    t j hj₀ hj
  have hQ : φ (specProj (H₀ + V) (j * lam * n)) = specProj (φ H₀ + φ V) (j * lam * n) := by
    rw [specProj_map φ (hH₀.add hV), map_add]
  have hX : φ (heis (H₀ + V) A t) = (‖A‖ : ℂ) • heis (φ H₀ + φ V) (φ (c • A)) t := by
    conv_lhs => rw [hAeq]
    rw [k7_heis_smul, map_smul φ (‖A‖ : ℂ), h3_heis_map φ hφ, map_add]
  change ‖(D * φ (heis (H₀ + V) A t) - φ (heis (H₀ + V) A t) * D) *
      φ (specProj (H₀ + V) (j * lam * n))‖ ≤ _
  rw [hX, hQ, k7_norm_comm_smul, Complex.norm_real, norm_norm]
  exact mul_le_mul_of_nonneg_left key (norm_nonneg A)

end PassiveMemory
