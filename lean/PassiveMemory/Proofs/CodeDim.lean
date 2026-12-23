-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderBlocks
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dimension of the code space

Taking the trace of `Σ_j E_j Π E_j† = 1`, the sum over the feasible syndromes, gives
`2^n = |feasible| · tr Π`, since each `E_j` is unitary. The trace of the idempotent `Π` is the
dimension of its range. The feasible syndromes are the product of the ranges of `H_Z` and `H_X`
over `𝔽₂`, so there are `2^{rank H_Z} · 2^{rank H_X}` of them. Cancelling the powers of two gives
`dim ran Π = 2^{n - rank H_X - rank H_Z}`.
-/

public section
namespace PassiveMemory

open Matrix ContinuousLinearMap

/-- The range of a matrix over `𝔽₂` has `2^{rank}` elements. -/
theorem h4_card_range {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Set.range M.mulVec).ncard = 2 ^ M.rank := by
  rw [← Nat.card_coe_set_eq, ← Matrix.coe_mulVecLin, ← LinearMap.coe_range]
  change Nat.card (LinearMap.range M.mulVecLin) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rfl

/-- The number of feasible syndromes is `2^{rank H_Z} · 2^{rank H_X}`. -/
theorem h4_card_feasible {n mX mZ : ℕ} (C : CSSCode n mX mZ) :
    C.feasible.card = 2 ^ C.HZ.rank * 2 ^ C.HX.rank := by
  rw [← Set.ncard_coe_finset, CSSCode.feasible, Finset.coe_image, Finset.coe_univ,
    Set.image_univ]
  rw [show (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => C.syndrome p.1 p.2) =
      Prod.map C.HZ.mulVec C.HX.mulVec from rfl, Set.range_prodMap, Set.ncard_prod,
    h4_card_range, h4_card_range]

/-- The trace is additive over finite sums. -/
theorem h4_tr_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Qubits n →L[ℂ] Qubits n) :
    tr (∑ j ∈ s, f j) = ∑ j ∈ s, tr (f j) := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_sum, map_sum]

/-- The trace is invariant under unitary conjugation. -/
theorem h4_tr_conj {n : ℕ} (P U : Qubits n →L[ℂ] Qubits n)
    (hU : U ∈ unitary (Qubits n →L[ℂ] Qubits n)) : tr (U * P * star U) = tr P := by
  rw [dec_tr_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hU, one_mul]

/-- The trace of the identity on `n` qubits is `2^n`. -/
theorem h4_tr_one {n : ℕ} : tr (1 : Qubits n →L[ℂ] Qubits n) = 2 ^ n := by
  change LinearMap.trace ℂ (Qubits n) 1 = _
  rw [LinearMap.trace_one, finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

/-- The trace of the code space projection is the dimension of the code space. -/
theorem h4_tr_proj {n mX mZ : ℕ} (C : CSSCode n mX mZ) :
    tr C.codeProj =
      Module.finrank ℂ (LinearMap.range (C.codeProj : Qubits n →ₗ[ℂ] Qubits n)) := by
  have he : IsIdempotentElem (C.codeProj : Qubits n →ₗ[ℂ] Qubits n) := by
    change ((C.codeProj * C.codeProj : Qubits n →L[ℂ] Qubits n) : Qubits n →ₗ[ℂ] Qubits n) = _
    rw [dec_proj_idem]
  exact (LinearMap.IsIdempotentElem.isProj_range _ he).trace

/-- The trace of `Σ_j E_j Π E_j† = 1`. -/
theorem h4_trace_identity {n mX mZ : ℕ} (C : CSSCode n mX mZ) :
    (2 ^ n : ℂ) = (C.feasible.card : ℂ) * tr C.codeProj := by
  obtain ⟨E⟩ := dec_reps_exist C
  have h := congrArg tr (dec_identity C E)
  rw [CSSCode.decObs, h4_tr_sum,
    Finset.sum_congr rfl fun j _ => h4_tr_conj _ _ (dec_unitary _ _),
    Finset.sum_const, nsmul_eq_mul, h4_tr_one] at h
  exact h.symm

/-- If `2^n = 2^a · d` then `d = 2^{n - a}`. -/
theorem h4_pow_cancel {n a d : ℕ} (h : 2 ^ n = 2 ^ a * d) : d = 2 ^ (n - a) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h
  have ha : a ≤ n := by
    have hle : 2 ^ a ≤ 2 ^ a * d := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd)
    rw [← h] at hle
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
  rw [← Nat.add_sub_cancel' ha, pow_add] at h
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm

/-- **Section 2.2**, the dimension of the code space: the code space of a CSS code has dimension
`2^k`, `k = n - rank H_X - rank H_Z`. -/
theorem sec_2_2_code_dim_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) :
    Module.finrank ℂ (LinearMap.range (C.codeProj : Qubits n →ₗ[ℂ] Qubits n)) = 2 ^ C.k := by
  have h := h4_trace_identity C
  rw [h4_tr_proj, h4_card_feasible] at h
  have hn : 2 ^ n = 2 ^ (C.HX.rank + C.HZ.rank) *
      Module.finrank ℂ (LinearMap.range (C.codeProj : Qubits n →ₗ[ℂ] Qubits n)) := by
    rw [pow_add, mul_comm (2 ^ C.HX.rank)]
    exact_mod_cast h
  rw [h4_pow_cancel hn, CSSCode.k, Nat.sub_sub]

end PassiveMemory
