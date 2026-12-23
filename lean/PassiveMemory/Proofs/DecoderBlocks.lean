-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderSector
public import PassiveMemory.Proofs.DecoderWeights
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-! # Orthogonal syndrome blocks for the minimum-weight decoder -/

@[expose] public section
namespace PassiveMemory

open Matrix ContinuousLinearMap

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))
variable (C : CSSCode n mX mZ) (E : C.MinWeightReps)
local notation "Syn" => Syndrome mX mZ
local notation "P" => C.codeProj

noncomputable def dec_rep (j : Syn) := pauli (E.rep j).1 (E.rep j).2

local notation "U" => dec_rep C E

theorem dec_proj_idem : P * P = P := specProj_idem _ _
theorem dec_proj_star : star P = P := (specProj_selfAdjoint _ _).star_eq

theorem dec_rep_unitary (j : Syn) : U j ∈ unitary Op := dec_unitary _ _

theorem dec_code_X (a : Fin mX) : pauli (C.HX a) 0 * P = P := by
  obtain ⟨v, hv, hx, hz⟩ := dec_witness C
  apply dec_ext hv
  intro x z
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, CSSCode.codeProj, dec_zero_cut C v hx hz]
  split
  · next h =>
    have he : C.HX a ⬝ᵥ z = 0 := congrFun h.2 a
    rw [dec_X_eigen v x z _ (hx a), he, show dec_sign 0 = 1 by simp [dec_sign], one_smul]
  · rw [map_zero]

theorem dec_code_Z (b : Fin mZ) : pauli 0 (C.HZ b) * P = P := by
  obtain ⟨v, hv, hx, hz⟩ := dec_witness C
  apply dec_ext hv
  intro x z
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, CSSCode.codeProj, dec_zero_cut C v hx hz]
  split
  · next h =>
    have he : C.HZ b ⬝ᵥ x = 0 := congrFun h.1 b
    rw [dec_Z_eigen v x z _ (hz b), he, show dec_sign 0 = 1 by simp [dec_sign], one_smul]
  · rw [map_zero]

theorem dec_codeword (v : Qubits n) : (∀ a, pauli (C.HX a) 0 (P v) = P v) ∧
    (∀ b, pauli 0 (C.HZ b) (P v) = P v) :=
  ⟨fun a => DFunLike.congr_fun (dec_code_X C a) v, fun b => DFunLike.congr_fun (dec_code_Z C b) v⟩

theorem dec_star_mul (x z y w : Bits) :
    star (pauli x z) * pauli y w =
      (dec_sign (z ⬝ᵥ x) * dec_sign (z ⬝ᵥ y)) • pauli (x + y) (z + w) := by
  rw [dec_star, dec_mul, zero_add, add_zero, smul_mul_assoc, dec_mul, smul_smul]

theorem dec_block_cut (v : Qubits n) (hx : ∀ a, pauli (C.HX a) 0 v = v)
    (hz : ∀ b, pauli 0 (C.HZ b) v = v) (x z y w : Bits) :
    P ((star (pauli x z) * pauli y w) v) =
      if C.syndrome x z = C.syndrome y w then (star (pauli x z) * pauli y w) v else 0 := by
  have hh : (C.HZ *ᵥ (x + y) = 0 ∧ C.HX *ᵥ (z + w) = 0) ↔ C.syndrome x z = C.syndrome y w := by
    rw [← dec_syndrome_eq, CSSCode.syndrome, Prod.mk_eq_zero]
  rw [dec_star_mul, _root_.smul_apply, map_smul, CSSCode.codeProj, dec_zero_cut C v hx hz]
  by_cases h : C.syndrome x z = C.syndrome y w
  · rw [ite_eq_left (hh.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hh.mp h), ite_eq_right h, smul_zero]

theorem dec_blocks_disjoint (j k : Syn) (hj : j ∈ C.feasible) (hk : k ∈ C.feasible)
    (hne : j ≠ k) : P * (star (U j) * U k) * P = 0 := by
  ext v : 1
  have hw := dec_codeword C v
  change P ((star (U j) * U k) (P v)) = 0
  unfold dec_rep
  rw [dec_block_cut C _ hw.1 hw.2, E.rep_syndrome j hj, E.rep_syndrome k hk, ite_eq_right hne]

/-- Every Pauli translate is in exactly its own syndrome block. -/
theorem dec_identity : C.decObs E P = 1 := by
  obtain ⟨v, hv, hx, hz⟩ := dec_witness C
  apply dec_ext hv
  intro x z
  let j := C.syndrome x z
  have hterm (k : Syn) (hk : k ∈ C.feasible) :
      (U k * P * star (U k)) (pauli x z v) =
        if k = j then pauli x z v else 0 := by
    change U k (P ((star (U k) * pauli x z) v)) = _
    have hp := dec_block_cut C v hx hz (E.rep k).1 (E.rep k).2 x z
    rw [E.rep_syndrome k hk] at hp
    change P ((star (U k) * pauli x z) v) =
      (if k = j then (star (U k) * pauli x z) v else 0) at hp
    rw [hp]
    split
    · change (U k * (star (U k) * pauli x z)) v = _
      rw [← mul_assoc, Unitary.mul_star_self_of_mem (dec_rep_unitary C E k), one_mul]
    · rw [map_zero]
  change (∑ k ∈ C.feasible, U k * P * star (U k)) (pauli x z v) = _
  rw [_root_.sum_apply, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', one_apply_eq_self,
    ite_eq_left (dec_mem C x z)]

theorem dec_energy_block (j : Syn) (hj : j ∈ C.feasible) :
    checkHam C * (U j * P) = (dec_energyWt j : ℂ) • (U j * P) := by
  ext v : 1
  have hw := dec_codeword C v
  have h := dec_energy C (P v) hw.1 hw.2 (E.rep j).1 (E.rep j).2
  change checkHam C (U j (P v)) =
    (dec_energyWt (C.syndrome (E.rep j).1 (E.rep j).2) : ℂ) • U j (P v) at h
  rw [E.rep_syndrome j hj] at h
  exact h

theorem dec_spectral_block (j : Syn) (hj : j ∈ C.feasible) (t : ℝ) :
    specProj (checkHam C) t * (U j * P) = if (dec_energyWt j : ℝ) ≤ t then U j * P else 0 := by
  ext v : 1
  have he := DFunLike.congr_fun (dec_energy_block C E j hj) v
  have hh := dec_cut_value (qb_checkHam_selfAdjoint C)
    (a := (dec_energyWt j : ℝ)) (v := (U j * P) v) (by rw [Complex.ofReal_natCast]; exact he) t
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hh]
  split <;> rfl

end PassiveMemory
