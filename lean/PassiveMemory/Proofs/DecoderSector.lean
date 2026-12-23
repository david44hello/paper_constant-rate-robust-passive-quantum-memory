-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderPauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Codewords, Pauli translates and energy cuts -/

@[expose] public section
namespace PassiveMemory

open Matrix ContinuousLinearMap
open scoped InnerProductSpace

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))

theorem dec_pauli_apply (x z : Bits) (v : Qubits n) (i : Bits) :
    pauli x z v i = pauliSign z (i + x) * v (i + x) := by
  rw [pauli, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_eq_single (i + x)]
  · simp [pauliMatrix, add_assoc, qb_add_self]
  · intro j _ hj
    have h : i ≠ j + x := fun h => hj ((qb_eq_add_comm j i x).mp h)
    simp [pauliMatrix, h]
  · simp

variable (C : CSSCode n mX mZ)

/-- The indicator of the kernel of the Z checks is a nonzero codeword. -/
theorem dec_witness : ∃ v : Qubits n, v ≠ 0 ∧
    (∀ a, pauli (C.HX a) 0 v = v) ∧ (∀ b, pauli 0 (C.HZ b) v = v) := by
  classical
  let v : Qubits n := WithLp.toLp 2 (fun y : Bits => if C.HZ *ᵥ y = 0 then (1 : ℂ) else 0)
  have hv (y : Bits) : v y = if C.HZ *ᵥ y = 0 then (1 : ℂ) else 0 := rfl
  refine ⟨v, ?_, fun a => ?_, fun b => ?_⟩
  · intro h
    have hh := hv 0
    rw [h] at hh
    simp at hh
  · have hx : C.HZ *ᵥ C.HX a = 0 := by
      funext b
      exact qb_orth_dot C a b
    apply PiLp.ext
    intro y
    rw [dec_pauli_apply, qb_pauliSign_zero, one_mul, hv, hv, mulVec_add, hx, add_zero]
  · apply PiLp.ext
    intro y
    rw [dec_pauli_apply, add_zero, hv]
    split
    · next hy =>
        have h : C.HZ b ⬝ᵥ y = 0 := congrFun hy b
        simp [pauliSign, h]
    · simp

theorem dec_row_fixed {m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (P : Bits → Op)
    (hzero : P 0 = 1) (hadd : ∀ x y, P x * P y = P (x + y))
    (v : Qubits n) (h : ∀ i, P (M i) v = v)
    {x : Bits} (hx : x ∈ Submodule.span (ZMod 2) (Set.range M)) : P x v = v := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => rw [hzero, one_apply_eq_self]
  | add x y _ _ ihx ihy => rw [← hadd, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ihy, ihx]
  | smul a x _ ih =>
    rcases qb_zmod2_cases a with rfl | rfl
    · rw [zero_smul, hzero, one_apply_eq_self]
    · rwa [one_smul]

theorem dec_stabilizer (v : Qubits n) (hvX : ∀ a, pauli (C.HX a) 0 v = v)
    (hvZ : ∀ b, pauli 0 (C.HZ b) v = v) (x z : Bits)
    (hx : x ∈ Submodule.span (ZMod 2) (Set.range C.HX))
    (hz : z ∈ Submodule.span (ZMod 2) (Set.range C.HZ)) :
    pauli x z v = v := by
  have h₁ := dec_row_fixed C.HX (fun w => pauli w 0) qb_pauli_zero_zero qb_pauli_mul_X v hvX hx
  have h₂ := dec_row_fixed C.HZ (pauli 0) qb_pauli_zero_zero qb_pauli_mul_Z v hvZ hz
  rw [dec_XZ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h₂, h₁]

theorem dec_X_eigen (v : Qubits n) (x z u : Bits) (hv : pauli u 0 v = v) :
    pauli u 0 (pauli x z v) = dec_sign (u ⬝ᵥ z) • pauli x z v := by
  have h : pauli u 0 * pauli x z = dec_sign (u ⬝ᵥ z) • (pauli x z * pauli u 0) := by
    rw [dec_X_move, smul_smul, ← dec_sign_add,
      show ∀ b : ZMod 2, b + b = 0 by decide, show dec_sign 0 = 1 by simp [dec_sign], one_smul]
  change (pauli u 0 * pauli x z) v = _
  rw [h, _root_.smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv]

theorem dec_Z_eigen (v : Qubits n) (x z u : Bits) (hv : pauli 0 u v = v) :
    pauli 0 u (pauli x z v) = dec_sign (u ⬝ᵥ x) • pauli x z v := by
  change (pauli 0 u * pauli x z) v = _
  rw [dec_Z_move, _root_.smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv]

theorem dec_one_energy {m : ℕ} (U : Fin m → Op) (s : Fin m → ZMod 2) (v : Qubits n)
    (h : ∀ i, U i v = dec_sign (s i) • v) :
    (∑ i, (1 / 2 : ℂ) • (1 - U i)) v = (hw s : ℂ) • v := by
  have he (i : Fin m) : ((1 / 2 : ℂ) • (1 - U i)) v = if s i ≠ 0 then v else 0 := by
    rw [_root_.smul_apply, _root_.sub_apply, one_apply_eq_self, h]
    by_cases hi : s i = 0
    · simp [hi, dec_sign]
    · rw [ite_eq_left hi, show dec_sign (s i) = -1 by simp [dec_sign, hi], neg_smul, one_smul,
        sub_neg_eq_add, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [_root_.sum_apply]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm

theorem dec_energy (v : Qubits n) (hvX : ∀ a, pauli (C.HX a) 0 v = v)
    (hvZ : ∀ b, pauli 0 (C.HZ b) v = v) (x z : Bits) :
    checkHam C (pauli x z v) =
      ((hw (C.HZ *ᵥ x) + hw (C.HX *ᵥ z) : ℕ) : ℂ) • pauli x z v := by
  have hx := dec_one_energy (fun a => pauli (C.HX a) 0) (C.HX *ᵥ z) (pauli x z v)
    (fun a => dec_X_eigen v x z _ (hvX a))
  have hz := dec_one_energy (fun b => pauli 0 (C.HZ b)) (C.HZ *ᵥ x) (pauli x z v)
    (fun b => dec_Z_eigen v x z _ (hvZ b))
  rw [checkHam, _root_.add_apply, hx, hz, Nat.cast_add, add_smul, add_comm]

theorem dec_cut_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {v : E} {a : ℝ} (he : H v = (a : ℂ) • v) (t : ℝ) :
    specProj H t v = if a ≤ t then v else 0 := by
  have hen (R : E →L[ℂ] E) (hR : Commute H R) :
      RCLike.re ⟪H (R v), R v⟫_ℂ = a * ‖R v‖ ^ 2 := by
    have he' : H (R v) = (RCLike.ofReal a : ℂ) • R v := by
      change (H * R) v = _
      rw [hR.eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, he, map_smul]
      rfl
    rw [he', inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  split
  · next h =>
    obtain ⟨δ, hδ, hcut⟩ := qb_specProj_gap H t
    have hid : (1 - specProj H (t + δ)) ((1 - specProj H t) v) = (1 - specProj H t) v := by
      rw [hcut]; exact DFunLike.congr_fun (qb_one_sub_idem H t) v
    have hzero := qb_eq_zero_of_energy (b := a) (show a < t + δ by linarith)
      (specProj_ge_energy hH (t + δ) _ hid)
      (hen _ ((Commute.one_right H).sub_right (specProj_commute hH t))).le
    rw [_root_.sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
    exact hzero.symm
  · next h =>
    exact qb_eq_zero_of_energy (not_le.mp h) (hen _ (specProj_commute hH t)).ge
      (specProj_le_energy hH t _ (DFunLike.congr_fun (specProj_idem H t) v))

theorem dec_cut (v : Qubits n) (hvX : ∀ a, pauli (C.HX a) 0 v = v)
    (hvZ : ∀ b, pauli 0 (C.HZ b) v = v) (x z : Bits) (t : ℝ) :
    specProj (checkHam C) t (pauli x z v) =
      if ((hw (C.HZ *ᵥ x) + hw (C.HX *ᵥ z) : ℕ) : ℝ) ≤ t then pauli x z v else 0 := by
  apply dec_cut_value (qb_checkHam_selfAdjoint C)
  rw [dec_energy C v hvX hvZ, Complex.ofReal_natCast]

theorem dec_hw_zero {m : ℕ} (x : Fin m → ZMod 2) : hw x = 0 ↔ x = 0 := by
  simp [hw, Finset.filter_eq_empty_iff, funext_iff]

theorem dec_zero_cut (v : Qubits n) (hvX : ∀ a, pauli (C.HX a) 0 v = v)
    (hvZ : ∀ b, pauli 0 (C.HZ b) v = v) (x z : Bits) :
    specProj (checkHam C) 0 (pauli x z v) =
      if C.HZ *ᵥ x = 0 ∧ C.HX *ᵥ z = 0 then pauli x z v else 0 := by
  rw [dec_cut C v hvX hvZ]
  have hh (k : ℕ) : (k : ℝ) ≤ 0 ↔ k = 0 := by exact_mod_cast Nat.le_zero
  simp only [hh, Nat.add_eq_zero_iff, dec_hw_zero]

end PassiveMemory
