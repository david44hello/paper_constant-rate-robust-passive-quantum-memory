-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.DecoderKraus
public import PassiveMemory.Proofs.DecoderReference
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.Spectral

/-!
# The minimum-weight decoder of a CSS code in the Heisenberg picture

For a contraction `A` on the code tensor a reference space, the decoded observable
`D = (𝒟† ⊗ id_R)(A)` has norm at most one, commutes with the check Hamiltonian and has vanishing
commutators with local operators on the low-energy window.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- Right tensoring with the identity of `G` commutes with finite sums. -/
theorem cb_rTensor_finsetSum {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] {κ : Type*} (s : Finset κ)
    (v : κ → E →L[ℂ] E) : (∑ j ∈ s, v j).rTensor G = ∑ j ∈ s, (v j).rTensor G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.rTensor_add, ih]

/-- If `[D, w_j] P = 0` for every `j`, then `[D, Σ_j w_j] P = 0`. -/
theorem cb_comm_sum {M : Type*} [Ring M] {κ : Type*} [Fintype κ] (D P : M) (w : κ → M)
    (h : ∀ j, (D * w j - w j * D) * P = 0) :
    (D * (∑ j, w j) - (∑ j, w j) * D) * P = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => h j

/-- Compressing by the ampliated code projection is idempotent. -/
theorem cb_compress_idem {n mX mZ : ℕ} (C : CSSCode n mX mZ) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) :
    C.codeProj.rTensor R * (C.codeProj.rTensor R * A * C.codeProj.rTensor R) *
        C.codeProj.rTensor R = C.codeProj.rTensor R * A * C.codeProj.rTensor R := by
  have hPP : C.codeProj.rTensor R * C.codeProj.rTensor R = C.codeProj.rTensor R := by
    rw [← ContinuousLinearMap.rTensor_mul, CSSCode.codeProj, specProj_idem]
  calc C.codeProj.rTensor R * (C.codeProj.rTensor R * A * C.codeProj.rTensor R) *
        C.codeProj.rTensor R
      = (C.codeProj.rTensor R * C.codeProj.rTensor R) * A *
          (C.codeProj.rTensor R * C.codeProj.rTensor R) := by simp only [mul_assoc]
    _ = C.codeProj.rTensor R * A * C.codeProj.rTensor R := by rw [hPP]

/-- Compressing a contraction by the ampliated code projection gives a contraction. -/
theorem cb_compress_norm {n mX mZ : ℕ} (C : CSSCode n mX mZ) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖C.codeProj.rTensor R * A * C.codeProj.rTensor R‖ ≤ 1 := by
  have hP : ‖C.codeProj.rTensor R‖ ≤ 1 :=
    (ContinuousLinearMap.norm_rTensor_le _ _).trans (norm_specProj_le _ _)
  have hmul : ∀ X Y : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R), ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ :=
    fun X Y => ContinuousLinearMap.opNorm_comp_le X Y
  have hP₀ : 0 ≤ ‖C.codeProj.rTensor R‖ := ContinuousLinearMap.opNorm_nonneg _
  have hA₀ : 0 ≤ ‖A‖ := ContinuousLinearMap.opNorm_nonneg _
  calc ‖C.codeProj.rTensor R * A * C.codeProj.rTensor R‖
      ≤ ‖C.codeProj.rTensor R‖ * ‖A‖ * ‖C.codeProj.rTensor R‖ :=
        (hmul _ _).trans (mul_le_mul_of_nonneg_right (hmul _ _) hP₀)
    _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hP hA hA₀ zero_le_one) hP hP₀ (by norm_num)
    _ = 1 := by norm_num

/-- The code space lies in every nonnegative energy window of the check Hamiltonian. -/
theorem css_window_codeProj {n mX mZ : ℕ} (C : CSSCode n mX mZ) {a : ℝ} (ha : 0 ≤ a) :
    specProj (checkHam C) a * C.codeProj = C.codeProj := by
  rw [CSSCode.codeProj, specProj_mul, min_eq_right ha]

/-- The decoded observable `D = (𝒟† ⊗ id_R)(A)` of a contraction `A`, for the minimum-weight decoder
of a CSS code: `‖D‖ ≤ 1`, `D` commutes with `H₀ ⊗ I`, and `[D, T ⊗ I] (P_h ⊗ I) = 0` for every `T`
on at most `r_*` qubits, `h = 16 λ`. -/
theorem css_decoded_props {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ rstar : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖ampl (C.decChanDual E) R A‖ ≤ 1 ∧
      ampl (C.decChanDual E) R A * (checkHam C).rTensor R =
        (checkHam C).rTensor R * ampl (C.decChanDual E) R A ∧
      ∀ (T : Qubits n →L[ℂ] Qubits n) (St : Finset (Fin n)), SupportedOn T St → St.card ≤ rstar →
        (ampl (C.decChanDual E) R A * T.rTensor R - T.rTensor R * ampl (C.decChanDual E) R A) *
          (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := by
  rw [ampl_decChanDual C E R A]
  have hidem := cb_compress_idem C R A
  obtain ⟨hnorm, hcomm⟩ := sec_2_2_decoded_obs_ref_proof C E R _ hidem (cb_compress_norm C R A hA)
  refine ⟨hnorm, hcomm, fun T St hT hSt => ?_⟩
  rw [tq_cut]
  exact lemma_2_3_commutator_ref_proof C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn R _ hidem St hSt
    T hT

/-- The same vanishing commutator for a sum `V = Σ_j v_j` of terms on at most `r_*` qubits. -/
theorem css_decoded_comm_sum {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (Δ rstar : ℕ) (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hsound : C.Sound s) (hdist : C.DistAtLeast (d₀ * n))
    (hn : 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rstar) :
    (ampl (C.decChanDual E) R A * (∑ j, v j).rTensor R -
        (∑ j, v j).rTensor R * ampl (C.decChanDual E) R A) *
      (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := by
  rw [cb_rTensor_finsetSum]
  exact cb_comm_sum _ _ _ fun j => (css_decoded_props C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn
    R A hA).2.2 (v j) (Sv j) (hv j).1 (hv j).2

end PassiveMemory
