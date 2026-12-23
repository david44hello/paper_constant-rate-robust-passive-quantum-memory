-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Reduction
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.BarrierCommutator
public import PassiveMemory.Proofs.StabBand
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.StabSectors
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Zero-temperature unitary storage with the reachability decoder

For a Pauli stabilizer code with qubit incidence at most `Δ`, a level `E_*` below the energy
barrier with `h n + r Δ ≤ E_*` (`h = b / 2`), and a perturbation `V = Σ_j v_j` of terms on at
most `r` qubits, the abstract unitary storage bound applies with `H₀` the check Hamiltonian,
`λ = b / 32`, `B = max(1, r Δ)` and the reachability decoder. Its inputs are:

* `H₀` is self-adjoint, and `V` has `H₀`-bandwidth `B`: each `v_j` has bandwidth `|S_j| Δ ≤ B`,
  bandwidth is monotone in `B` and closed under finite sums;
* the decoder is a channel with trace dual `𝒟_reach†`; for every reference space `R` and
  contraction `A`, the operator `D = (𝒟_reach† ⊗ id_R)(A)` is a contraction commuting with
  `H₀ ⊗ I`;
* `[D, v_j ⊗ I] (P_h ⊗ I) = 0` for every `j` by the barrier, with `16 λ = h`, hence
  `[D, V ⊗ I] (P_h ⊗ I) = 0` by linearity.

The encoded form follows from the preparation form: the decoder fixes every operator on the code
space, and the code space lies in the window `P_{λ/2}` since the zero syndrome has energy zero.
-/

public section

namespace PassiveMemory

open scoped TensorProduct

/-- Tensoring with the identity of a reference space commutes with finite sums. -/
theorem h18_rTensor_sum {n : ℕ} (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) :
    (∑ j, v j).rTensor R = ∑ j, (v j).rTensor R :=
  map_sum (AddMonoidHom.mk' (fun A : Qubits n →L[ℂ] Qubits n => A.rTensor R)
    (ContinuousLinearMap.rTensor_add R)) v Finset.univ

/-- A sum of local terms, each on at most `r` qubits, has bandwidth `max(1, r Δ)` for the check
Hamiltonian of a stabilizer code with qubit incidence at most `Δ`. -/
theorem h18_band {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) :
    HasBandwidth S.ham (∑ j, v j) (max 1 ((r : ℝ) * Δ)) := by
  refine qb_hasBandwidth_sum _ _ fun j _ =>
    (sec_7_bandwidth_proof S Δ hinc (Sv j) (v j) (hv j).1 _ ?_).1
  have hr : ((Sv j).card : ℝ) ≤ r := by exact_mod_cast (hv j).2
  exact (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans (le_max_right _ _)

/-- The code space lies below every nonnegative energy cut: `P_c Π₀ = Π₀` for `c ≥ 0`. -/
theorem h18_cut_sector {n m : ℕ} (S : StabCode n m) {c : ℝ} (hc : 0 ≤ c) :
    specProj S.ham c * S.sector 0 = S.sector 0 := by
  rw [ss_specProj_sector]
  exact ite_eq_left (by rw [(h8_hw_eq_zero (0 : Fin m → ZMod 2)).mpr rfl, Nat.cast_zero]; exact hc)

/-- The decoder properties of the reachability decoder for the perturbation `V = Σ_j v_j`, at the
cut `16 λ n` with `λ = b / 32`. -/
theorem h18_decoder_props {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ)
    (b : ℝ) (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) :
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl (S.reachDecDual Estar Rp τ₀) R A‖ ≤ 1 ∧
        ampl (S.reachDecDual Estar Rp τ₀) R A * S.ham.rTensor R =
          S.ham.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A ∧
        (ampl (S.reachDecDual Estar Rp τ₀) R A * (∑ j, v j).rTensor R -
            (∑ j, v j).rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
          (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 := by
  intro R _ _ _ A hA
  obtain ⟨h1, h2⟩ := (def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀).2.2.2 R A hA
  refine ⟨h1, h2, ?_⟩
  rw [show (16 * (b / 32) * n : ℝ) = b / 2 * n by ring, h18_rTensor_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ =>
    lemma_7_2_proof S Δ r hinc b Estar hlow hbar Rp τ₀ R A (Sv j) (hv j).2 (v j) (hv j).1

/-- The preparation form of the zero-temperature unitary storage bound. -/
theorem h18_prep {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar)
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (hτ₀ : IsDensity τ₀)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
      specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) :
    DiamondLe
      (S.reachDec Estar Rp τ₀ ∘ₗ
          sandwich (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j)))
            (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j))) ∘ₗ 𝓕 -
        S.reachDec Estar Rp τ₀ ∘ₗ 𝓕)
      ((4 + 2 * ε * n) * Real.exp (-(eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2))) := by
  obtain ⟨hDec, hDecd, -, -⟩ := def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀
  have hlam : 0 < b / 32 := by positivity
  have hB : 0 < max 1 ((r : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact sec_7_reduction_unitary_api S.ham (∑ j, v j) (ss_ham_selfAdjoint S) hV n hn _ (b / 32) ε
    hB hlam hVn hε (h18_band S Δ r hinc v Sv hv) _ _ hDec hDecd
    (h18_decoder_props S Δ r hinc b Estar hlow hbar Rp τ₀ hτ₀ v Sv hv) K 𝓕 h𝓕 hsupp t ht

/-- **Theorem 1.4(c)**, zero-temperature unitary storage with the reachability decoder: the
preparation form for every channel with outputs in the window `P_{λ/2}`, and the encoded form for
every isometry onto the code space. -/
theorem thm_1_4_c_proof {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar)
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (hτ₀ : IsDensity τ₀) (_hτ₀c : S.sector 0 * τ₀ * S.sector 0 = τ₀)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
        [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
        (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
          specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
        DiamondLe
          (S.reachDec Estar Rp τ₀ ∘ₗ
              sandwich (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j)))
                (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j))) ∘ₗ 𝓕 -
            S.reachDec Estar Rp τ₀ ∘ₗ 𝓕)
          ((4 + 2 * ε * n) * Real.exp (-(eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2)))) ∧
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
        DiamondLe
          (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              S.reachDec Estar Rp τ₀ ∘ₗ
              sandwich (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j)))
                (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j))) ∘ₗ sandwich W W -
            LinearMap.id)
          ((4 + 2 * ε * n) * Real.exp (-(eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2))) := by
  have hprep := h18_prep S Δ r hinc b hb hn Estar hlow hbar Rp τ₀ hτ₀ v Sv hv hV ε hVn hε t ht
  have hfix := (def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀).2.2.1
  have hc : (0 : ℝ) ≤ b / 32 / 2 * n := by positivity
  refine ⟨hprep, fun Lg _ _ _ _ W hW hWW => ?_⟩
  exact diamondLe_encoding_of_preparation _ _ (S.sector 0) _ (specProj_selfAdjoint _ _)
    (h18_cut_sector S hc) hfix _ hprep Lg W hW hWW

end PassiveMemory
