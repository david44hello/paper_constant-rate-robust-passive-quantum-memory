-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.QubitBand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Pauli products and expansion of supported operators -/

@[expose] public section
namespace PassiveMemory

open Matrix ContinuousLinearMap

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))

def dec_sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem dec_sign_add (a b : ZMod 2) : dec_sign (a + b) = dec_sign a * dec_sign b := by
  rcases qb_zmod2_cases a with rfl | rfl <;> rcases qb_zmod2_cases b with rfl | rfl <;>
    simp [dec_sign, show (1 : ZMod 2) + 1 = 0 by decide]

theorem dec_sign_ne_zero (a : ZMod 2) : dec_sign a ≠ 0 := by
  unfold dec_sign
  split <;> simp

theorem dec_sign_opposite {a b : ZMod 2} (h : a ≠ b) : dec_sign a * dec_sign b = -1 := by
  rcases qb_zmod2_cases a with rfl | rfl <;> rcases qb_zmod2_cases b with rfl | rfl <;>
    simp_all [dec_sign]

theorem dec_mul (x z y w : Bits) :
    pauli x z * pauli y w = dec_sign (z ⬝ᵥ y) • pauli (x + y) (z + w) := by
  unfold pauli
  rw [← map_mul, ← map_smul]
  congr 1
  ext i j
  rw [qb_pauliMatrix_mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h : pauliSign z (j + y) = dec_sign (z ⬝ᵥ y) * pauliSign z j := by
    change dec_sign (z ⬝ᵥ (j + y)) = _ * dec_sign (z ⬝ᵥ j)
    rw [dotProduct_add, dec_sign_add, mul_comm]
  simp only [pauliMatrix, h, add_assoc j y x, add_comm y x, mul_assoc,
    qb_pauliSign_add, mul_ite, mul_zero]

theorem dec_XZ (x z : Bits) : pauli x z = pauli x 0 * pauli 0 z := by
  rw [dec_mul]; simp [dec_sign]

theorem dec_star (x z : Bits) : star (pauli x z) = pauli 0 z * pauli x 0 := by
  rw [dec_XZ x z, star_mul, (qb_pauli_X_selfAdjoint x).star_eq,
    (qb_pauli_Z_selfAdjoint z).star_eq]

theorem dec_unitary (x z : Bits) : pauli x z ∈ unitary Op := by
  rw [Unitary.mem_iff, dec_star, dec_XZ x z]
  constructor
  · rw [mul_assoc, ← mul_assoc (pauli x 0), qb_pauli_X_sq, one_mul, qb_pauli_Z_sq]
  · rw [mul_assoc, ← mul_assoc (pauli 0 z), qb_pauli_Z_sq, one_mul, qb_pauli_X_sq]

theorem dec_X_move (u x z : Bits) :
    pauli x z * pauli u 0 = dec_sign (u ⬝ᵥ z) • (pauli u 0 * pauli x z) := by
  rw [dec_mul, dec_mul, dotProduct_comm u z, add_comm u x, zero_dotProduct, add_zero, zero_add,
    show dec_sign 0 = 1 by simp [dec_sign], one_smul]

theorem dec_Z_move (u x z : Bits) :
    pauli 0 u * pauli x z = dec_sign (u ⬝ᵥ x) • (pauli x z * pauli 0 u) := by
  rw [dec_mul, dec_mul, add_comm u z, dotProduct_zero, add_zero, zero_add,
    show dec_sign 0 = 1 by simp [dec_sign], one_smul]

theorem dec_conj_X (i : Fin n) (x z : Bits) :
    pauliX i * pauli x z * pauliX i = dec_sign (z i) • pauli x z := by
  unfold pauliX
  rw [mul_assoc, dec_X_move, single_dotProduct, one_mul, mul_smul_comm, ← mul_assoc,
    qb_pauli_X_sq, one_mul]

theorem dec_conj_Z (i : Fin n) (x z : Bits) :
    pauliZ i * pauli x z * pauliZ i = dec_sign (x i) • pauli x z := by
  unfold pauliZ
  rw [dec_Z_move, single_dotProduct, one_mul, smul_mul_assoc, mul_assoc, qb_pauli_Z_sq, mul_one]

theorem dec_tr_comm (A B : Op) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : Module.End ℂ (Qubits n)) (B : Module.End ℂ (Qubits n))

theorem dec_tr_smul (a : ℂ) (A : Op) : tr (a • A) = a * tr A := by
  unfold tr
  rw [toLinearMap_smul, map_smul, smul_eq_mul]

theorem dec_trace_zero {P T U : Op} {a b : ZMod 2}
    (h : a ≠ b) (hs : U * U = 1)
    (hp : U * P * U = dec_sign a • P) (ht : U * T * U = dec_sign b • T) :
    tr (P * T) = 0 := by
  have he : U * P * U * (U * T * U) = U * (P * T) * U := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (U * P) U U, hs, mul_one, mul_assoc U P]
  have hn : -(tr (P * T)) = tr (P * T) := by
    have hv := congrArg tr he
    rw [hp, ht, smul_mul_assoc, mul_smul_comm, smul_smul, dec_sign_opposite h, dec_tr_smul, neg_one_mul,
      dec_tr_comm (U * (P * T)), ← mul_assoc, hs, one_mul] at hv
    exact hv
  exact neg_eq_self.mp hn

theorem dec_trace_diff (p q : Words) (hne : p ≠ q) :
    tr (pauli p.1 p.2 * pauli q.1 q.2) = 0 := by
  by_cases hx : p.1 = q.1
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show p.2 ≠ q.2 from fun h => hne (Prod.ext hx h))
    exact dec_trace_zero hi (qb_pauli_X_sq _) (dec_conj_X i _ _) (dec_conj_X i _ _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact dec_trace_zero hi (qb_pauli_Z_sq _) (dec_conj_Z i _ _) (dec_conj_Z i _ _)

theorem dec_trace_self (p : Words) : tr (pauli p.1 p.2 * pauli p.1 p.2) ≠ 0 := by
  rw [dec_mul, qb_add_self, qb_add_self, qb_pauli_zero_zero, dec_tr_smul]
  apply mul_ne_zero (dec_sign_ne_zero _)
  change LinearMap.trace ℂ (Qubits n) 1 ≠ 0
  rw [LinearMap.trace_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := Qubits n)).ne'

theorem dec_extract (c : Words → ℂ) (p : Words) :
    tr (pauli p.1 p.2 * (∑ q : Words, c q • pauli q.1 q.2)) =
      c p * tr (pauli p.1 p.2 * pauli p.1 p.2) := by
  rw [Finset.mul_sum, show ∀ f : Words → Op, tr (∑ q, f q) = ∑ q, tr (f q) from
    fun f => by unfold tr; rw [toLinearMap_sum, map_sum]]
  simp_rw [mul_smul_comm, dec_tr_smul]
  exact Finset.sum_eq_single p (fun q _ h => by rw [dec_trace_diff p q (Ne.symm h), mul_zero])
    (fun h => (h (Finset.mem_univ p)).elim)

theorem dec_expand (T : Op) : ∃ c : Words → ℂ, ∑ p : Words, c p • pauli p.1 p.2 = T := by
  have hi : LinearIndependent ℂ (fun p : Words => pauli p.1 p.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have ht := dec_extract c p
    rw [hc, mul_zero, show tr (0 : Op) = 0 from map_zero (LinearMap.trace ℂ (Qubits n))] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_right (dec_trace_self p)
  have hdim : Fintype.card Words = Module.finrank ℂ Op := by
    rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits)).toAlgEquiv.toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hdim
  refine ⟨fun p => b.repr T p, ?_⟩
  have hb : ⇑b = fun p : Words => pauli p.1 p.2 :=
    coe_basisOfLinearIndependentOfCardEqFinrank hi hdim
  simpa only [hb] using b.sum_repr T

theorem dec_conj_of_commute {T U : Op} (h : Commute T U) (hU : U * U = 1) :
    U * T * U = dec_sign 0 • T := by
  rw [← h.eq, mul_assoc, hU, mul_one, show dec_sign 0 = 1 by simp [dec_sign], one_smul]

theorem dec_supported_expansion {S : Finset (Fin n)} {T : Op} (hT : SupportedOn T S) :
    ∃ c : Words → ℂ, (∑ p : Words, c p • pauli p.1 p.2 = T) ∧
      ∀ p, c p ≠ 0 → ∀ i, i ∉ S → p.1 i = 0 ∧ p.2 i = 0 := by
  obtain ⟨c, hc⟩ := dec_expand T
  refine ⟨c, hc, fun p hp i hi => ?_⟩
  have ha : tr (pauli p.1 p.2 * T) ≠ 0 := by
    rw [← hc, dec_extract]
    exact mul_ne_zero hp (dec_trace_self _)
  constructor
  · by_contra hx
    exact ha (dec_trace_zero hx (qb_pauli_Z_sq _) (dec_conj_Z i _ _)
      (dec_conj_of_commute (hT i hi).2 (qb_pauli_Z_sq _)))
  · by_contra hz
    exact ha (dec_trace_zero hz (qb_pauli_X_sq _) (dec_conj_X i _ _)
      (dec_conj_of_commute (hT i hi).1 (qb_pauli_X_sq _)))

/-- A nonzero vector is cyclic under the Pauli strings. -/
theorem dec_ext {A B : Op} {v : Qubits n} (hv : v ≠ 0)
    (h : ∀ x z : Bits, A (pauli x z v) = B (pauli x z v)) : A = B := by
  have ha (T : Op) : A (T v) = B (T v) := by
    obtain ⟨c, hc⟩ := dec_expand T
    rw [← hc, _root_.sum_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [_root_.smul_apply, map_smul, map_smul, h])
  ext w : 1
  have hr := ha (InnerProductSpace.rankOne ℂ w v)
  rw [InnerProductSpace.rankOne_apply, map_smul, map_smul] at hr
  exact smul_right_injective _ (inner_self_ne_zero.mpr hv) hr

end PassiveMemory
