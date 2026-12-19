-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The product commutator for a rescaled banded operator on the reference space

For `‖S‖ ≤ c` and banded `S`, `S†`, the product `S(t₁)† S(t₂)` of Heisenberg-evolved operators
equals `c² (c⁻¹ S†)(t₁) (c⁻¹ S)(t₂)`. Its commutator with `D`, cut by the window `Q_{5λ/2} ⊗ I`, is
bounded by the evolved-product commutator bound applied on `E ⊗ R` to the lifted operators
`X ↦ X ⊗ I`.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct
open ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [FiniteDimensional ℂ E] in
/-- For a self-adjoint generator, the adjoint of an evolved operator is the evolved adjoint. -/
theorem j10_star_heis {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E) (t : ℝ) :
    star (heis H S t) = heis H (star S) t := by
  have h1 : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  unfold heis
  simp only [star_mul, NormedSpace.star_exp, star_smul, hH.star_eq, star_neg, h1, neg_neg,
    mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is linear in the evolved operator. -/
theorem j10_heis_smul (H S : E →L[ℂ] E) (c : ℂ) (t : ℝ) : heis H (c • S) t = c • heis H S t := by
  unfold heis
  rw [mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- The evolution of the zero operator is zero. -/
theorem j10_heis_zero (H : E →L[ℂ] E) (t : ℝ) : heis H 0 t = 0 := by
  unfold heis
  rw [mul_zero, zero_mul]

omit [FiniteDimensional ℂ E] in
/-- A bandwidth condition is preserved under scalar multiples. -/
theorem j10_band_smul {H₀ A : E →L[ℂ] E} {B : ℝ} (h : HasBandwidth H₀ A B) (c : ℂ) :
    HasBandwidth H₀ (c • A) B := by
  intro t
  rw [mul_smul_comm, smul_mul_assoc, h t, smul_zero]

omit [FiniteDimensional ℂ E] in
/-- `S(t₁)† S(t₂) = c² (c⁻¹ S†)(t₁) (c⁻¹ S)(t₂)` for `c ≠ 0`. -/
theorem j10_pair_scale {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E) {c : ℝ}
    (hc : c ≠ 0) (t₁ t₂ : ℝ) :
    star (heis H S t₁) * heis H S t₂ = ((c : ℂ) ^ 2) •
      (heis H ((c : ℂ)⁻¹ • star S) t₁ * heis H ((c : ℂ)⁻¹ • S) t₂) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [j10_heis_smul, j10_heis_smul, ← j10_star_heis hH, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul]
  conv_lhs => rw [← one_smul ℂ (star (heis H S t₁) * heis H S t₂)]
  congr 1
  field_simp

omit [FiniteDimensional ℂ E] in
/-- `‖c⁻¹ X‖ ≤ 1` when `‖X‖ ≤ c` and `c > 0`. -/
theorem j10_norm_inv_smul {X : E →L[ℂ] E} {c : ℝ} (hc : 0 < c) (hX : ‖X‖ ≤ c) :
    ‖(c : ℂ)⁻¹ • X‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  calc c⁻¹ * ‖X‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr hc.le)
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-- A scalar multiple of an operator that commutes with `D` on a range keeps doing so. -/
theorem j10_comm_smul_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (D Y Q : F →L[ℂ] F) (a : ℂ) (h : (D * Y - Y * D) * Q = 0) :
    (D * (a • Y) - (a • Y) * D) * Q = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, h, smul_zero]

/-- The product commutator for a lift `φ`, in the case `c > 0`. -/
theorem j10_pair_comm_map_pos [FiniteDimensional ℂ G] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Continuous φ) (hφn : ∀ A, ‖φ A‖ ≤ ‖A‖) (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hSdband : HasBandwidth H₀ (star S) B) (c : ℝ) (hc : 0 < c)
    (hS : ‖S‖ ≤ c) (D : G →L[ℂ] G) (hD : ‖D‖ ≤ 1) (hDH₀ : D * φ H₀ = φ H₀ * D)
    (hDV : (D * φ V - φ V * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (hDS : (D * φ S - φ S * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (hDSd : (D * φ (star S) - φ (star S) * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (t₁ t₂ : ℝ) :
    ‖(D * φ (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂) -
          φ (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂) * D) *
        φ (specProj (H₀ + V) (5 * lam / 2 * n))‖ ≤
      c ^ 2 * (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) := by
  set a : ℂ := (c : ℂ)⁻¹ with ha
  have hS₁n : ‖φ (a • star S)‖ ≤ 1 :=
    (hφn _).trans (j10_norm_inv_smul hc ((norm_star S).le.trans hS))
  have hS₂n : ‖φ (a • S)‖ ≤ 1 := (hφn _).trans (j10_norm_inv_smul hc hS)
  have hDS₁ : (D * φ (a • star S) - φ (a • star S) * D) * φ (specProj H₀ (16 * lam * n)) = 0 := by
    rw [map_smul]; exact j10_comm_smul_zero _ _ _ a hDSd
  have hDS₂ : (D * φ (a • S) - φ (a • S) * D) * φ (specProj H₀ (16 * lam * n)) = 0 := by
    rw [map_smul]; exact j10_comm_smul_zero _ _ _ a hDS
  rw [specProj_map φ hH₀] at hDV hDS₁ hDS₂
  have key := lemma_5_1_c_proof (φ H₀) (φ V) (φ (a • star S)) (φ (a • S)) D (hH₀.map φ)
    (hV.map φ) n hn B lam ε hB hlam hBn ((hφn V).trans hVn) hε (h3_band_map φ hband hH₀)
    (h3_band_map φ (j10_band_smul hSdband a) hH₀) hS₁n (h3_band_map φ (j10_band_smul hSband a) hH₀)
    hS₂n hD hDH₀ hDV hDS₁ hDS₂ t₁ t₂ (5 / 2) (by norm_num) (by norm_num)
  have hQ : φ (specProj (H₀ + V) (5 * lam / 2 * n)) =
      specProj (φ H₀ + φ V) (5 / 2 * lam * n) := by
    rw [specProj_map φ (hH₀.add hV), map_add]
    congr 1
    ring
  have hXr : φ (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂) = ((c : ℂ) ^ 2) •
      (heis (φ H₀ + φ V) (φ (a • star S)) t₁ * heis (φ H₀ + φ V) (φ (a • S)) t₂) := by
    rw [j10_pair_scale (hH₀.add hV) S hc.ne' t₁ t₂, map_smul, map_mul, h3_heis_map φ hφ,
      h3_heis_map φ hφ, map_add]
  rw [hQ, hXr, h3_comm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
    mul_assoc (c ^ 2)]
  exact mul_le_mul_of_nonneg_left key (sq_nonneg c)

/-- The product commutator for a lift `φ`; the case `c = 0` forces `S = 0`. -/
theorem j10_pair_comm_map [FiniteDimensional ℂ G] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Continuous φ) (hφn : ∀ A, ‖φ A‖ ≤ ‖A‖) (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hSdband : HasBandwidth H₀ (star S) B) (c : ℝ)
    (hS : ‖S‖ ≤ c) (D : G →L[ℂ] G) (hD : ‖D‖ ≤ 1) (hDH₀ : D * φ H₀ = φ H₀ * D)
    (hDV : (D * φ V - φ V * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (hDS : (D * φ S - φ S * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (hDSd : (D * φ (star S) - φ (star S) * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (t₁ t₂ : ℝ) :
    ‖(D * φ (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂) -
          φ (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂) * D) *
        φ (specProj (H₀ + V) (5 * lam / 2 * n))‖ ≤
      c ^ 2 * (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) := by
  rcases ((norm_nonneg S).trans hS).eq_or_lt with hc | hc
  · subst hc
    have h0 : S = 0 := norm_le_zero_iff.mp hS
    rw [h0, j10_heis_zero, star_zero, zero_mul, map_zero, mul_zero, zero_mul, sub_zero,
      zero_mul, norm_zero]
    exact le_of_eq (by ring)
  · exact j10_pair_comm_map_pos φ hφ hφn H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband
      hSband hSdband c hc hS D hD hDH₀ hDV hDS hDSd t₁ t₂

/-- The product commutator on the reference space: for `‖S‖ ≤ c` with `S` and `S†` banded and
commuting with `D` on the low-energy range of `H₀ ⊗ I`,
`‖[D, (S(t₁)† S(t₂)) ⊗ I] (Q_{5λ/2} ⊗ I)‖ ≤ c² (16 + 4 ε n (|t₁| + |t₂|)) e^{-η n}`.
Rescale to `c⁻¹ S†`, `c⁻¹ S` (norm at most one) and apply the evolved-product commutator bound on
`E ⊗ R` to the lifted operators `X ↦ X ⊗ I`; the case `c = 0` forces `S = 0`. -/
theorem d56_pair_comm_pf (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hSdband : HasBandwidth H₀ (star S) B) (c : ℝ) (hS : ‖S‖ ≤ c)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDS : (D * S.rTensor R - S.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDSd : (D * (star S).rTensor R - (star S).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (t₁ t₂ : ℝ) :
    ‖(D * (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂).rTensor R -
          (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂).rTensor R * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      c ^ 2 * (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hφ : Continuous (referenceLift (E := E) R) :=
    (referenceLift (E := E) R).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφn : ∀ A : E →L[ℂ] E, ‖referenceLift (E := E) R A‖ ≤ ‖A‖ := fun A => norm_rTensor_le R A
  exact j10_pair_comm_map (referenceLift (E := E) R) hφ hφn H₀ V S hH₀ hV n hn B lam ε hB hlam
    hBn hVn hε hband hSband hSdband c hS D hD hDH₀ hDV hDS hDSd t₁ t₂

end PassiveMemory
