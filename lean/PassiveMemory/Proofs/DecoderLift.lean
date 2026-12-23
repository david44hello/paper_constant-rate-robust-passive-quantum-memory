-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderCommutator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-!
# The decoder in representations of the physical operator algebra

The syndrome blocks and Pauli transitions lift through a unital star algebra homomorphism.
The test operator can be any operator on the enlarged code space.
-/

@[expose] public section
namespace PassiveMemory

variable {n mX mZ : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (C : CSSCode n mX mZ) (E : C.MinWeightReps)
variable (φ : (Qubits n →L[ℂ] Qubits n) →⋆ₐ[ℂ] (F →L[ℂ] F))
local notation "Joint" => F →L[ℂ] F
local notation "Syn" => Syndrome mX mZ
local notation "P" => φ C.codeProj
local notation "U" => dec_rep C E

noncomputable def dec_amp (A : Joint) : Joint :=
  ∑ j ∈ C.feasible, φ (U j) * A * star (φ (U j))

theorem dec_amp_id : dec_amp C E φ P = 1 := by
  have h := congrArg φ (dec_identity C E)
  unfold CSSCode.decObs at h
  simp only [map_sum, map_mul, map_star, map_one] at h
  exact h

theorem dec_amp_ext {X Y : Joint}
    (h : ∀ j ∈ C.feasible, X * φ (U j * C.codeProj) = Y * φ (U j * C.codeProj)) : X = Y := by
  suffices X * dec_amp C E φ P = Y * dec_amp C E φ P by
    rwa [dec_amp_id, mul_one, mul_one] at this
  unfold dec_amp
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← mul_assoc, ← mul_assoc Y, ← map_mul, h j hj]

theorem dec_amp_support {A : Joint} (hA : P * A * P = A) : P * A = A ∧ A * P = A := by
  have hp : P * P = P := by rw [← map_mul, dec_proj_idem]
  constructor
  · calc
      _ = P * (P * A * P) := congrArg (P * ·) hA.symm
      _ = A := by rw [← mul_assoc, ← mul_assoc, hp, hA]
  · calc
      _ = P * A * P * P := congrArg (· * P) hA.symm
      _ = A := by rw [mul_assoc, hp, hA]

theorem dec_amp_action {A : Joint} (hA : P * A * P = A) (j : Syn) (hj : j ∈ C.feasible) :
    dec_amp C E φ A * φ (U j * C.codeProj) = φ (U j * C.codeProj) * A := by
  obtain ⟨hl,hr⟩ := dec_amp_support C φ hA
  unfold dec_amp
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · have hu : star (φ (U j)) * φ (U j) = 1 := by
      rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem (dec_rep_unitary C E j), map_one]
    rw [map_mul, mul_assoc, ← mul_assoc (star (φ (U j))), hu, one_mul, mul_assoc, hr,
      mul_assoc, hl]
  · intro k hk hne
    have ho : P * (star (φ (U k)) * φ (U j)) * P = 0 := by
      rw [← map_star, ← map_mul, ← map_mul, ← map_mul,
        dec_blocks_disjoint C E k j hk hj hne, map_zero]
    calc
      _ = φ (U k) * (A * (P * (star (φ (U k)) * φ (U j)) * P)) := by
        rw [← mul_assoc A, ← mul_assoc A P, hr, map_mul]
        simp only [mul_assoc]
      _ = 0 := by rw [ho, mul_zero, mul_zero]
  · exact fun h => (h hj).elim

theorem dec_amp_norm {A : Joint} (hA : P * A * P = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖dec_amp C E φ A‖ ≤ 1 := by
  have hp : star P = P := by rw [← map_star, dec_proj_star]
  have hs : P * star A * P = star A := by
    have h := congrArg star hA
    rwa [star_mul, star_mul, hp, ← mul_assoc] at h
  obtain ⟨hl,hr⟩ := dec_amp_support C φ hA
  have hprod : P * (star A * A) * P = star A * A := by
    rw [← mul_assoc, (dec_amp_support C φ hs).1, mul_assoc, hr]
  have hstar : star (dec_amp C E φ A) = dec_amp C E φ (star A) := by
    unfold dec_amp
    refine (star_sum C.feasible (fun j => φ (U j) * A * star (φ (U j)))).trans ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_mul, star_mul, star_star, mul_assoc]
  have he : star (dec_amp C E φ A) * dec_amp C E φ A = dec_amp C E φ (star A * A) := by
    rw [hstar]
    apply dec_amp_ext C E φ
    intro j hj
    rw [mul_assoc, dec_amp_action C E φ hA j hj, ← mul_assoc, dec_amp_action C E φ hs j hj,
      dec_amp_action C E φ hprod j hj, mul_assoc]
  have ha : star A * A ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
    refine (CStarRing.norm_star_mul_self (x := A)).le.trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hA₁).trans hA₁
  have hb : star A * A ≤ P := by
    have h := star_left_conjugate_le_conjugate ha P
    have hl' := congrArg star hr
    rw [star_mul, hp] at hl'
    rwa [hp, ← mul_assoc, hl', mul_assoc, hr, mul_one, ← map_mul, dec_proj_idem] at h
  have hD : star (dec_amp C E φ A) * dec_amp C E φ A ≤ 1 := by
    rw [he]
    refine le_trans ?_ (dec_amp_id C E φ).le
    exact Finset.sum_le_sum (fun j _ => star_right_conjugate_le_conjugate hb (φ (U j)))
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr hD
  have h' : ‖dec_amp C E φ A‖ * ‖dec_amp C E φ A‖ ≤ 1 :=
    (CStarRing.norm_star_mul_self (x := dec_amp C E φ A)).ge.trans h
  nlinarith

theorem dec_amp_commutes {A : Joint} (hA : P * A * P = A) :
    dec_amp C E φ A * φ (checkHam C) = φ (checkHam C) * dec_amp C E φ A := by
  apply dec_amp_ext C E φ
  intro j hj
  have he : φ (checkHam C) * φ (U j * C.codeProj) =
      (dec_energyWt j : ℂ) • φ (U j * C.codeProj) := by
    rw [← map_mul, dec_energy_block C E j hj, map_smul]
  rw [mul_assoc, he, mul_smul_comm, dec_amp_action C E φ hA j hj,
    mul_assoc (φ (checkHam C)), dec_amp_action C E φ hA j hj, ← mul_assoc, he, smul_mul_assoc]

local notation "Bits" => Fin n → ZMod 2

theorem dec_amp_pauli (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Joint) (hA : P * A * P = A) (S : Finset (Fin n)) (hS : S.card ≤ r) (x z : Bits)
    (hxz : ∀ i, i ∉ S → x i = 0 ∧ z i = 0) :
    (dec_amp C E φ A * φ (pauli x z) - φ (pauli x z) * dec_amp C E φ A) *
      φ (specProj (checkHam C) (s * d₀ / 5 * n)) = 0 := by
  apply dec_amp_ext C E φ
  intro j hj
  rw [mul_assoc, ← map_mul, dec_spectral_block C E j hj, zero_mul]
  split
  · next hlo =>
    obtain ⟨k, hk, c, ht⟩ := dec_transition C E Δ r hinc s d₀ hs hd₀ hsound hdist hn S hS x z hxz j hj hlo
    have hφ := congrArg φ ht
    rw [map_mul, map_smul] at hφ
    rw [sub_mul, mul_assoc, hφ, mul_smul_comm, dec_amp_action C E φ hA k hk,
      mul_assoc (φ (pauli x z)), dec_amp_action C E φ hA j hj,
      ← mul_assoc (φ (pauli x z)), hφ, smul_mul_assoc, sub_self]
  · rw [map_zero, mul_zero]

theorem dec_amp_local (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Joint) (hA : P * A * P = A) (S : Finset (Fin n)) (hS : S.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (dec_amp C E φ A * φ T - φ T * dec_amp C E φ A) *
      φ (specProj (checkHam C) (s * d₀ / 5 * n)) = 0 := by
  obtain ⟨c, hc, hsupp⟩ := dec_supported_expansion hT
  rw [← hc, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : c p = 0
  · have h0 : c p • pauli p.1 p.2 = 0 := by
      rw [h]
      exact zero_smul ℂ (pauli p.1 p.2)
    rw [h0, map_zero, mul_zero, zero_mul, sub_self, zero_mul]
  · have hh := dec_amp_pauli C E φ Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA S hS _ _ (hsupp p h)
    rw [sub_mul, sub_eq_zero] at hh
    rw [map_smul, sub_mul, sub_eq_zero, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, hh]

end PassiveMemory
