-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderObs

/-! # Exact commutation with local operators on the low-energy subspace -/

@[expose] public section
namespace PassiveMemory

open Matrix

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))
variable (C : CSSCode n mX mZ) (E : C.MinWeightReps)
local notation "Syn" => Syndrome mX mZ
local notation "P" => C.codeProj
local notation "U" => dec_rep C E

/-- A Pauli word of zero syndrome and weight below the distance fixes every codeword. -/
theorem dec_small_trivial {d : ℝ} (hdist : C.DistAtLeast d) (x z : Bits)
    (hsyn : C.syndrome x z = 0) (hw : (pauliWt x z : ℝ) < d) : pauli x z * P = P := by
  have hm : x ∈ Submodule.span (ZMod 2) (Set.range C.HX) ∧
      z ∈ Submodule.span (ZMod 2) (Set.range C.HZ) := by
    by_contra h
    exact hw.not_ge (hdist x z (congrArg Prod.fst hsyn) (congrArg Prod.snd hsyn) h)
  ext v : 1
  have hv := dec_codeword C v
  exact dec_stabilizer C (P v) hv.1 hv.2 x z hm.1 hm.2

/-- The phase in the transition is independent of the logical vector. -/
theorem dec_transition (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (S : Finset (Fin n)) (hS : S.card ≤ r) (x z : Bits)
    (hxz : ∀ i, i ∉ S → x i = 0 ∧ z i = 0) (j : Syn) (hj : j ∈ C.feasible)
    (hlo : (dec_energyWt j : ℝ) ≤ s * d₀ / 5 * n) :
    ∃ k ∈ C.feasible, ∃ c : ℂ, pauli x z * (U j * P) = c • (U k * P) := by
  let k := C.syndrome x z + j
  have hk : k ∈ C.feasible := by
    have h := dec_mem C (x + (E.rep j).1) (z + (E.rep j).2)
    rwa [dec_syndrome_add, E.rep_syndrome j hj] at h
  have hsyn := dec_transition_syndrome C E j hj x z k hk rfl
  have hwt := dec_transition_weight C E Δ r hinc s d₀ hs hd₀ hsound hn j hj hlo S hS x z hxz k hk rfl
  have he := dec_small_trivial C hdist _ _ hsyn hwt
  let c := dec_sign (z ⬝ᵥ (E.rep j).1) *
    (dec_sign ((E.rep k).2 ⬝ᵥ (E.rep k).1) * dec_sign ((E.rep k).2 ⬝ᵥ (x + (E.rep j).1)))
  have ht : star (U k) * (pauli x z * (U j * P)) = c • P := by
    unfold dec_rep
    rw [← mul_assoc (pauli x z), dec_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      dec_star_mul, smul_mul_assoc, he, smul_smul]
  refine ⟨k, hk, c, ?_⟩
  have hh := congrArg (U k * ·) ht
  rwa [← mul_assoc, Unitary.mul_star_self_of_mem (dec_rep_unitary C E k), one_mul,
    mul_smul_comm] at hh

theorem dec_right_action {A : Op} (hA : P * A * P = A) (j : Syn) (hj : j ∈ C.feasible) :
    C.decObs E A * (U j * P) = U j * P * A := by
  rw [dec_on_block C E hA j hj, mul_assoc, (dec_support C hA).1]

theorem dec_pauli_commutator (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Op) (hA : P * A * P = A) (S : Finset (Fin n)) (hS : S.card ≤ r) (x z : Bits)
    (hxz : ∀ i, i ∉ S → x i = 0 ∧ z i = 0) :
    (C.decObs E A * pauli x z - pauli x z * C.decObs E A) *
      specProj (checkHam C) (s * d₀ / 5 * n) = 0 := by
  apply dec_block_ext C E
  intro j hj
  rw [mul_assoc, dec_spectral_block C E j hj, zero_mul]
  split
  · next hlo =>
    obtain ⟨k, hk, c, ht⟩ := dec_transition C E Δ r hinc s d₀ hs hd₀ hsound hdist hn S hS x z hxz j hj hlo
    rw [sub_mul, mul_assoc, ht, mul_smul_comm, dec_right_action C E hA k hk,
      mul_assoc (pauli x z), dec_right_action C E hA j hj, ← mul_assoc (pauli x z), ht,
      smul_mul_assoc, sub_self]
  · rw [mul_zero]

theorem lemma_2_3_commutator_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (S : Finset (Fin n))
    (hS : S.card ≤ r) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObs E A * T - T * C.decObs E A) * specProj (checkHam C) (s * d₀ / 5 * n) = 0 := by
  obtain ⟨c, hc, hsupp⟩ := dec_supported_expansion hT
  rw [← hc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : c p = 0
  · have h0 : c p • pauli p.1 p.2 = 0 := by
      rw [h]
      exact zero_smul ℂ (pauli p.1 p.2)
    rw [h0, mul_zero, zero_mul, sub_self, zero_mul]
  · have hh := dec_pauli_commutator C E Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA S hS _ _ (hsupp p h)
    rw [sub_mul, sub_eq_zero] at hh
    rw [sub_mul, sub_eq_zero, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hh]

end PassiveMemory
