-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.Spectral
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The pointwise bound on the second term of the dissipative part

For the filtered jump `J = Â(ω)`, the windows `Q = Q_{5λ/2}`, `Q' = Q_{11λ/2}` and a contraction
`D` on `E ⊗ R` as in Lemma 5.1(b), with `c = ‖A‖ ‖f‖₁ (2π)^{-1/2}`:
`‖[D, Ĵ†] Ĵ Q̂‖ ≤ c (6 + 4εnβ) e^{-ηn} ‖J Q‖ + 2c √(2c) e^{-ηn/2} ‖J Q‖^{1/2}`.
The proof inserts `I = Q̂' + (I - Q̂')` between `[D, Ĵ†]` and `Ĵ Q̂` and uses both parts of
Lemma 5.3(b), together with `min (x, y) ≤ √(x y)`.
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

/-- A commutator with a contraction has norm at most twice the norm of the other factor. -/
theorem k8_comm_norm {S : Type*} [NormedRing S] {D X : S} (hD : ‖D‖ ≤ 1) :
    ‖D * X - X * D‖ ≤ 2 * ‖X‖ := by
  calc ‖D * X - X * D‖ ≤ ‖D * X‖ + ‖X * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖X‖ + ‖X‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1 * ‖X‖ + ‖X‖ * 1 := by gcongr
    _ = 2 * ‖X‖ := by ring

/-- Inserting `1 = P + (1 - P)`. -/
theorem k8_split {S : Type*} [Ring S] (K X Y P : S) :
    K * (X * Y) = K * P * (X * Y) + K * ((1 - P) * X * Y) := by
  noncomm_ring

/-- `a ≤ x` and `a ≤ y` with `a ≥ 0` give `a ≤ √(x y)`. -/
theorem k8_le_sqrt {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hax : a ≤ x) (hay : a ≤ y) :
    a ≤ Real.sqrt (x * y) :=
  calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
    _ ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt (mul_le_mul hax hay ha hx)

/-- The norm bound after the splitting, in an abstract normed ring. -/
theorem k8_split_norm {S : Type*} [NormedRing S] (K X Y P : S) {a b g m : ℝ}
    (hKP : ‖K * P‖ ≤ a) (hK : ‖K‖ ≤ b) (hXY : ‖X * Y‖ ≤ g) (hm : ‖(1 - P) * X * Y‖ ≤ m) :
    ‖K * (X * Y)‖ ≤ a * g + b * m := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hKP
  have hb : 0 ≤ b := (norm_nonneg _).trans hK
  rw [k8_split K X Y P]
  calc ‖K * P * (X * Y) + K * ((1 - P) * X * Y)‖
      ≤ ‖K * P * (X * Y)‖ + ‖K * ((1 - P) * X * Y)‖ := norm_add_le _ _
    _ ≤ ‖K * P‖ * ‖X * Y‖ + ‖K‖ * ‖(1 - P) * X * Y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ a * g + b * m :=
        add_le_add (mul_le_mul hKP hXY (norm_nonneg _) ha) (mul_le_mul hK hm (norm_nonneg _) hb)

/-- `√(2c eˣ g) = √(2c) e^{x/2} g^{1/2}` for `c, g ≥ 0`. -/
theorem k8_sqrt_split {c g : ℝ} (x : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (2 * c * Real.exp x * g) = Real.sqrt (2 * c) * Real.exp (x / 2) * g ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by positivity) g, Real.sqrt_mul (by positivity) (Real.exp x),
    ← Real.exp_half, Real.sqrt_eq_rpow g]

/-- `‖(1 - Q') J Q‖ ≤ ‖J Q‖` for a self-adjoint `H` defining the cut `Q'`. -/
theorem k8_cut_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℝ) (J Q : E →L[ℂ] E) :
    ‖(1 - specProj H s) * J * Q‖ ≤ ‖J * Q‖ := by
  rw [mul_assoc]
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_specProj_le hH s))

/-- The pointwise bound on the second term `[D, Ĵ†] Ĵ Q̂` of the dissipative part, with
`J = Â(ω)`, `Q = Q_{5λ/2}` and `c = ‖A‖ ‖f‖₁ (2π)^{-1/2} ≥ ‖J‖`:
`‖[D, Ĵ†] Ĵ Q̂‖ ≤ c (6 + 4εnβ) e^{-ηn} ‖J Q‖ + 2c √(2c) e^{-ηn/2} ‖J Q‖^{1/2}`.
Insert `I = Q̂' + (I - Q̂')` with `Q' = Q_{11λ/2}`: the first piece is bounded by the commutator
part of Lemma 5.3(b) at `j = 11/2`; for the second, `‖[D, Ĵ†]‖ ≤ 2c` and
`‖(I - Q') J Q‖ ≤ min (2c e^{-ηn}, ‖J Q‖) ≤ √(2c e^{-ηn} ‖J Q‖)` by the window part of
Lemma 5.3(b) at `j = 5/2`. -/
theorem d55_second_pointwise_pf (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hAband : HasBandwidth H₀ A B) (hAdband : HasBandwidth H₀ (star A) B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDAd : (D * (star A).rTensor R - (star A).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (c : ℝ) (hc : c = ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹)
    (ω : ℝ) (hJ : ‖oft β (H₀ + V) A ω‖ ≤ c) :
    ‖(D * (star (oft β (H₀ + V) A ω)).rTensor R -
          (star (oft β (H₀ + V) A ω)).rTensor R * D) *
        ((oft β (H₀ + V) A ω).rTensor R * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R)‖ ≤
      c * (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) *
          ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖ ^ (1 : ℝ) +
        2 * c * Real.sqrt (2 * c) * Real.exp (-(eta lam B) * n / 2) *
          ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖ ^ (1 / 2 : ℝ) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hJ
  obtain ⟨hwin, hcomm⟩ := lemma_5_3_b_api H₀ V A hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband
    hβ hAband hAdband
  have hQ : (5 / 2 : ℝ) * lam * n = 5 * lam / 2 * n := by ring
  have h53 : ((5 / 2 : ℝ) + 3) = 11 / 2 := by norm_num
  have hw := hwin (5 / 2) ω (by norm_num)
  rw [hQ, h53] at hw
  have hw' : ‖(1 - specProj (H₀ + V) (11 / 2 * lam * n)) * oft β (H₀ + V) A ω *
      specProj (H₀ + V) (5 * lam / 2 * n)‖ ≤ 2 * c * Real.exp (-(eta lam B) * n) := by
    refine hw.trans (le_of_eq ?_)
    rw [hc]
    ring
  have hk := (hcomm R D hD hDH₀ hDV hDA hDAd (11 / 2) ω (by norm_num) (by norm_num)).2
  rw [← hc] at hk
  have hS : ‖(star (oft β (H₀ + V) A ω)).rTensor R‖ ≤ c :=
    (ContinuousLinearMap.norm_rTensor_le R _).trans (by rw [norm_star]; exact hJ)
  have hK := (k8_comm_norm (X := (star (oft β (H₀ + V) A ω)).rTensor R) hD).trans
    (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2))
  have hXY : ‖(oft β (H₀ + V) A ω).rTensor R * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖ := by
    rw [← ContinuousLinearMap.rTensor_mul]
    exact ContinuousLinearMap.norm_rTensor_le R _
  have hm : ‖(1 - (specProj (H₀ + V) (11 / 2 * lam * n)).rTensor R) *
      (oft β (H₀ + V) A ω).rTensor R * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      Real.sqrt (2 * c * Real.exp (-(eta lam B) * n) *
        ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖) := by
    rw [← ContinuousLinearMap.rTensor_one, ← ContinuousLinearMap.rTensor_sub,
      ← ContinuousLinearMap.rTensor_mul, ← ContinuousLinearMap.rTensor_mul]
    exact (ContinuousLinearMap.norm_rTensor_le R _).trans
      (k8_le_sqrt (norm_nonneg _) (by positivity) hw' (k8_cut_le (hH₀.add hV) _ _ _))
  refine (k8_split_norm _ _ _ _ hk hK hXY hm).trans (le_of_eq ?_)
  rw [Real.rpow_one, k8_sqrt_split _ hc0]
  ring

end PassiveMemory
