-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.DecoderChannel
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Proofs.Reduction
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.BarrierCommutator
public import PassiveMemory.Proofs.StabBand
public import PassiveMemory.Proofs.StabSectors
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Spectral

/-!
# Heisenberg-filtered storage with the reachability decoder

Storage of a Pauli stabilizer memory with a linear energy barrier under Heisenberg-filtered
generators, decoded by the reachability decoder at the level `E_* = ⌊3 b n / 4⌋`. It is the
abstract filtered storage bound applied with

* `H₀` the check Hamiltonian, `V = Σ_j v_j`, `λ = b / 32`, `B = max(1, r_* Δ)` with
  `r_* = max(r, r_A)`, and the set of contractions supported on at most `r_*` qubits;
* the decoder properties: the reachability decoder is a channel, its Heisenberg picture maps
  contractions to contractions commuting with `H₀`, and the commutators with every operator on at
  most `r_*` qubits vanish on the window `H₀ ≤ 16 λ n = b n / 2` (local commutator invariance
  under the barrier, which needs `b n / 2 + r_* Δ ≤ E_* < b n`);
* the size conditions, which hold for all large `n`.

The encoded form follows from the preparation form, since the decoder fixes every operator on the
code space and the code space lies in the window `H₀ ≤ λ n / 2`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct

/-- For `4 (r_* Δ + 1) ≤ b n`, the level `E_* = ⌊3 b n / 4⌋` lies below `b n` and above
`b n / 2 + r_* Δ`. -/
theorem h17_level (b : ℝ) (hb : 0 < b) (n rs Δ : ℕ) (hn : 1 ≤ n)
    (hsz : 4 * ((rs : ℝ) * Δ + 1) ≤ b * n) :
    ((⌊3 * b * n / 4⌋₊ : ℕ) : ℝ) < b * n ∧ b / 2 * n + (rs : ℝ) * Δ ≤ ⌊3 * b * n / 4⌋₊ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbn : 0 < b * n := mul_pos hb (zero_lt_one.trans_le hn')
  constructor
  · have h := Nat.floor_le (show (0 : ℝ) ≤ 3 * b * n / 4 by nlinarith)
    nlinarith
  · have h := Nat.sub_one_lt_floor (3 * b * (n : ℝ) / 4)
    nlinarith

/-- From `⌈x / b⌉ ≤ n` with `b > 0`: `x ≤ b n`. -/
theorem h17_le_of_ceil (b : ℝ) (hb : 0 < b) (x : ℝ) (n : ℕ) (hn : ⌈x / b⌉₊ ≤ n) :
    x ≤ b * n := by
  have h := Nat.ceil_le.mp hn
  rw [div_le_iff₀ hb] at h
  linarith

/-- The perturbation `Σ_j v_j`, each term on at most `r ≤ r_*` qubits, has `H₀`-bandwidth
`max(1, r_* Δ)`. -/
theorem h17_band {n m : ℕ} (S : StabCode n m) (Δ r rs : ℕ) (hinc : S.IncidenceLe Δ)
    (hr : r ≤ rs) {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n)
    (Sv : κ → Finset (Fin n)) (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) :
    HasBandwidth S.ham (∑ j, v j) (max 1 ((rs : ℝ) * Δ)) := by
  refine qb_hasBandwidth_sum _ _ fun j _ => ?_
  refine (sec_7_bandwidth_proof S Δ hinc (Sv j) (v j) (hv j).1 _ ?_).1
  refine le_trans ?_ (le_max_right _ _)
  have hc : ((Sv j).card : ℝ) ≤ rs := by exact_mod_cast (hv j).2.trans hr
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

/-- Every contraction on at most `r_*` qubits has norm at most one and `H₀`-bandwidth
`max(1, r_* Δ)`. -/
theorem h17_contractions {n m : ℕ} (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ) :
    ∀ T ∈ localContractions n rs, ‖T‖ ≤ 1 ∧ HasBandwidth S.ham T (max 1 ((rs : ℝ) * Δ)) := by
  rintro T ⟨hT, St, hSt, hcard⟩
  refine ⟨hT, (sec_7_bandwidth_proof S Δ hinc St T hSt _ ?_).1⟩
  refine le_trans ?_ (le_max_right _ _)
  have hc : (St.card : ℝ) ≤ rs := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

/-- If `[D, v_j ⊗ I] P = 0` for every `j`, then `[D, (Σ_j v_j) ⊗ I] P = 0`. -/
theorem h17_comm_sum {n : ℕ} {κ : Type} [Fintype κ] (R : Type) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] (D P : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (v : κ → Qubits n →L[ℂ] Qubits n)
    (h : ∀ j, (D * (v j).rTensor R - (v j).rTensor R * D) * P = 0) :
    (D * (∑ j, v j).rTensor R - (∑ j, v j).rTensor R * D) * P = 0 := by
  rw [h10_rTensor_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => h j

/-- The decoder properties of the reachability decoder for the filtered storage bound. -/
theorem h17_props {n m : ℕ} (S : StabCode n m) (Δ r rs : ℕ) (hinc : S.IncidenceLe Δ)
    (hr : r ≤ rs) (b : ℝ) (Estar : ℕ) (hlow : b / 2 * n + (rs : ℝ) * Δ ≤ Estar)
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (hτ₀ : IsDensity τ₀) {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n)
    (Sv : κ → Finset (Fin n)) (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖ampl (S.reachDecDual Estar Rp τ₀) R A‖ ≤ 1 ∧
      ampl (S.reachDecDual Estar Rp τ₀) R A * S.ham.rTensor R =
        S.ham.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A ∧
      (ampl (S.reachDecDual Estar Rp τ₀) R A * (∑ j, v j).rTensor R -
          (∑ j, v j).rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
        (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 ∧
      ∀ T ∈ localContractions n rs, (ampl (S.reachDecDual Estar Rp τ₀) R A * T.rTensor R -
          T.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
        (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 := by
  have hcut : (16 * (b / 32) * n : ℝ) = b / 2 * n := by ring
  obtain ⟨hD₁, hD₂⟩ := (def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀).2.2.2 R A hA
  rw [hcut]
  refine ⟨hD₁, hD₂, h17_comm_sum R _ _ v fun j => ?_, ?_⟩
  · exact lemma_7_2_proof S Δ rs hinc b Estar hlow hbar Rp τ₀ R A (Sv j) ((hv j).2.trans hr)
      (v j) (hv j).1
  · rintro T ⟨-, St, hSt, hcard⟩
    exact lemma_7_2_proof S Δ rs hinc b Estar hlow hbar Rp τ₀ R A St hcard T hSt

/-- The code space lies in every window `H₀ ≤ c` with `c ≥ 0`. -/
theorem h17_low_code {n m : ℕ} (S : StabCode n m) (c : ℝ) (hc : 0 ≤ c) :
    specProj S.ham c * S.sector 0 = S.sector 0 := by
  have h0 : (hw (0 : Fin m → ZMod 2) : ℝ) ≤ c := by
    rw [(h8_hw_eq_zero (0 : Fin m → ZMod 2)).mpr rfl, Nat.cast_zero]
    exact hc
  rw [ss_specProj_sector S c 0, ite_eq_left h0]

/-- The preparation form of the filtered storage bound with the reachability decoder, at a fixed
size `n` satisfying the size conditions. -/
theorem h17_prep {n m : ℕ} (S : StabCode n m) (Δ r rs : ℕ) (hinc : S.IncidenceLe Δ)
    (hr : r ≤ rs) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) (hn : 1 ≤ n)
    (hBn : max 1 ((rs : ℝ) * Δ) ≤ b / 32 * n)
    (hsize : (1 + Real.sqrt 3) * ((16 + 8 * (b / 32 / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
      Real.exp (kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) * n / 4))
    (Estar : ℕ) (hlow : b / 2 * n + (rs : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n)) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (S.ham + ∑ j, v j)) = gibbsState β (S.ham + ∑ j, v j))
    (hdual : ∀ u, IsTraceDual (L u) (Ld u))
    (hint : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X))
    (hclass : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
      InFilteredClass (S.ham + ∑ j, v j) (localContractions n rs) (Ld u) (K₀ * (n : ℝ) ^ α₀))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) / 8 * n))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
      specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) :
    DiamondLe (S.reachDec Estar Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 - S.reachDec Estar Rp τ₀ ∘ₗ 𝓕)
      (Real.exp (-(kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) / 8) * n)) := by
  obtain ⟨hDec, hDecd, -, -⟩ := def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀
  exact sec_7_reduction_filtered_api S.ham (∑ j, v j) (ss_ham_selfAdjoint S) hV n hn
    (max 1 ((rs : ℝ) * Δ)) (b / 32) ε β K₀ α₀ (lt_max_of_lt_left one_pos) (by positivity) hBn
    hK₀ hVn hε (h17_band S Δ r rs hinc hr v Sv hv) (tq_finrank_le n) hβ Φ L Ld hΦ hΦgibbs hdual
    hint hgen (localContractions n rs) (h17_contractions S Δ rs hinc) hclass
    (S.reachDec Estar Rp τ₀) (S.reachDecDual Estar Rp τ₀) hDec hDecd
    (fun R _ _ _ A hA => h17_props S Δ r rs hinc hr b Estar hlow hbar Rp τ₀ hτ₀ v Sv hv R A hA)
    hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- **Theorem 1.4**, Heisenberg-filtered storage with the reachability decoder: for all large `n`,
both diamond-norm bounds hold for all `0 ≤ t ≤ e^{c n}`. -/
theorem thm_1_4_a_proof (Δ r rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ t, 0 ≤ t → Φ t (gibbsState β (S.ham + ∑ j, v j)) = gibbsState β (S.ham + ∑ j, v j)) →
        (∀ u, IsTraceDual (L u) (Ld u)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
          InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) (Ld u)
            (K₀ * (n : ℝ) ^ α₀)) →
      ∀ t : ℝ, 0 ≤ t →
        t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
            specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
          DiamondLe (S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 -
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ 𝓕)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) := by
  obtain ⟨n₀, hn₀⟩ := size_filtered Δ (max r rA) b (5 / 2) K₀ α₀ hb (by norm_num) hK₀
  refine ⟨max n₀ ⌈4 * (((max r rA : ℕ) : ℝ) * Δ + 1) / b⌉₊, ?_⟩
  intro n hn m S hinc hbarr Rp τ₀ hτ₀ _ κ _ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs hdual
    hint hgen hclass t ht₀ ht
  have h80 : b * (5 / 2) / 80 = b / 32 := by ring
  obtain ⟨h1, -, hBn, hsize⟩ := hn₀ n (max_le_iff.mp hn).1
  rw [h80] at hBn hsize
  obtain ⟨hlt, hlow⟩ := h17_level b hb n (max r rA) Δ h1
    (h17_le_of_ceil b hb _ n (max_le_iff.mp hn).2)
  have hprep := h17_prep S Δ r (max r rA) hinc (le_max_left r rA) b K₀ α₀ hb hK₀ h1 hBn hsize
    _ hlow (hbarr _ hlt) Rp τ₀ hτ₀ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs hdual hint hgen
    hclass t ht₀ ht
  refine ⟨fun Lg _ _ _ _ W hW hWW => ?_, hprep⟩
  exact diamondLe_encoding_of_preparation _ _ (S.sector 0) (specProj S.ham (b / 32 / 2 * n))
    (specProj_selfAdjoint _ _) (h17_low_code S _ (by positivity))
    (def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀).2.2.1 _ hprep Lg W hW hWW

end PassiveMemory
