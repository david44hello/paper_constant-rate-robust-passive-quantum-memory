-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderBlocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-! # The decoded observable acts by the same contraction on each syndrome block. -/

@[expose] public section
namespace PassiveMemory

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))
variable (C : CSSCode n mX mZ) (E : C.MinWeightReps)
local notation "Syn" => Syndrome mX mZ
local notation "P" => C.codeProj
local notation "U" => dec_rep C E

theorem dec_block_ext {X Y : Op} (h : ∀ j ∈ C.feasible, X * (U j * P) = Y * (U j * P)) :
    X = Y := by
  suffices he : X * C.decObs E P = Y * C.decObs E P by
    rwa [dec_identity, mul_one, mul_one] at he
  unfold CSSCode.decObs
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * star (U j)) (h j hj)).trans (mul_assoc _ _ _))

theorem dec_support {A : Op} (hA : P * A * P = A) : P * A = A ∧ A * P = A := by
  constructor
  · calc
      _ = P * (P * A * P) := congrArg (P * ·) hA.symm
      _ = A := by rw [← mul_assoc, ← mul_assoc, dec_proj_idem, hA]
  · calc
      _ = P * A * P * P := congrArg (· * P) hA.symm
      _ = A := by rw [mul_assoc, dec_proj_idem, hA]

theorem dec_on_block {A : Op} (hA : P * A * P = A) (j : Syn) (hj : j ∈ C.feasible) :
    C.decObs E A * (U j * P) = U j * A := by
  have hright := (dec_support C hA).2
  change (∑ k ∈ C.feasible, U k * A * star (U k)) * (U j * P) = _
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, ← mul_assoc (star (U j)), Unitary.star_mul_self_of_mem
      (dec_rep_unitary C E j), one_mul, mul_assoc, hright]
  · intro k hk hne
    calc
      _ = U k * (A * (P * (star (U k) * U j) * P)) := by
        rw [← mul_assoc A, ← mul_assoc A P, hright]
        simp only [mul_assoc]
      _ = 0 := by rw [dec_blocks_disjoint C E k j hk hj hne, mul_zero, mul_zero]
  · exact fun h => (h hj).elim

theorem dec_star_obs (A : Op) : star (C.decObs E A) = C.decObs E (star A) := by
  unfold CSSCode.decObs
  refine (star_sum C.feasible (fun j => U j * A * star (U j))).trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change star (U j * A * star (U j)) = U j * star A * star (U j)
  rw [star_mul, star_mul, star_star, mul_assoc]

theorem dec_star_product {A : Op} (hA : P * A * P = A) :
    star (C.decObs E A) * C.decObs E A = C.decObs E (star A * A) := by
  have hs : P * star A * P = star A := by
    have h := congrArg star hA
    rwa [star_mul, star_mul, dec_proj_star, ← mul_assoc] at h
  have ha := dec_support C hA
  have hb := dec_support C hs
  have hprod : P * (star A * A) * P = star A * A := by
    rw [← mul_assoc, hb.1, mul_assoc, ha.2]
  rw [dec_star_obs]
  apply dec_block_ext C E
  intro j hj
  rw [mul_assoc, dec_on_block C E hA j hj, dec_on_block C E hprod j hj]
  calc
    _ = C.decObs E (star A) * ((U j * P) * A) := by rw [mul_assoc (U j) P, ha.1]
    _ = _ := by rw [← mul_assoc, dec_on_block C E hs j hj, mul_assoc]

theorem dec_norm {A : Op} (hA : P * A * P = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObs E A‖ ≤ 1 := by
  have ha : star A * A ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
    refine (CStarRing.norm_star_mul_self (x := A)).le.trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hA₁).trans hA₁
  have hb : star A * A ≤ P := by
    have h := star_left_conjugate_le_conjugate ha P
    have hr := (dec_support C hA).2
    have hl := congrArg star hr
    rw [star_mul, dec_proj_star] at hl
    rwa [dec_proj_star, ← mul_assoc, hl, mul_assoc, hr, mul_one, dec_proj_idem] at h
  have hD : star (C.decObs E A) * C.decObs E A ≤ 1 := by
    rw [dec_star_product C E hA]
    refine le_trans ?_ (dec_identity C E).le
    exact Finset.sum_le_sum (fun j _ => star_right_conjugate_le_conjugate hb (U j))
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hD
  have h' : ‖C.decObs E A‖ * ‖C.decObs E A‖ ≤ 1 :=
    (CStarRing.norm_star_mul_self (x := C.decObs E A)).ge.trans h
  nlinarith

theorem dec_commutes {A : Op} (hA : P * A * P = A) :
    C.decObs E A * checkHam C = checkHam C * C.decObs E A := by
  have hl := (dec_support C hA).1
  apply dec_block_ext C E
  intro j hj
  rw [mul_assoc, dec_energy_block C E j hj, mul_smul_comm, dec_on_block C E hA j hj,
    mul_assoc (checkHam C), dec_on_block C E hA j hj]
  symm
  calc
    _ = checkHam C * ((U j * P) * A) := by rw [mul_assoc (U j) P, hl]
    _ = _ := by rw [← mul_assoc, dec_energy_block C E j hj, smul_mul_assoc, mul_assoc, hl]

theorem sec_2_2_decoded_obs_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObs E A‖ ≤ 1 ∧ C.decObs E A * checkHam C = checkHam C * C.decObs E A := by
  exact ⟨dec_norm C E hA hA₁, dec_commutes C E hA⟩

end PassiveMemory
