-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Reduction
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.BarrierCommutator
public import PassiveMemory.Proofs.StabBand
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.StabSectors
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.Encoding

/-!
# Storage for stabilizer codes with a linear Pauli energy barrier

Local Markovian storage for an arbitrary Pauli stabilizer code with qubit incidence at most `Δ` and
Pauli energy barrier `E_bar ≥ b n`, decoded by the reachability decoder at the level
`E_* = ⌊3 b n / 4⌋`. The abstract storage bound for local dynamics is applied with `H₀` the check
Hamiltonian, `V = Σ_j v_j`, `λ = b / 32`, `B = max(1, r_* Δ)` with `r_* = max(r, r_dyn)`, and the
reachability decoder. Its inputs are:

* the sizes: `n ≥ 1`, `max(1, r_* Δ) ≤ λ n` and the polynomial-versus-exponential condition, all
  for large `n`;
* the level: `λ n ≥ 1` and `r_* Δ ≤ λ n` give `b n / 2 + r_* Δ ≤ E_* < b n`, so the barrier
  exceeds `E_*`, and the local commutators of the decoder vanish on the window `P_{b n / 2}`,
  which is the window `P_{16 λ n}` of the abstract bound;
* the bandwidth `|S_j| Δ ≤ B` of each `v_j`, closed under finite sums;
* the decoder is a channel with trace dual `𝒟_reach†`, whose ampliations are contractions on
  contractions and commute with `H₀ ⊗ I`.

The encoded form follows from the preparation form, since the decoder fixes every operator on the
code space and the code space lies in the window `P_{λ n / 2}`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct

/-- With `λ = b / 32`, `λ n ≥ 1` and `X ≤ λ n`, the level `E_* = ⌊3 b n / 4⌋` satisfies
`b n / 2 + X ≤ E_* < b n`. -/
theorem h16_level (b : ℝ) (n : ℕ) (X : ℝ) (h1 : 1 ≤ b / 32 * n)
    (h2 : X ≤ b / 32 * n) :
    b / 2 * n + X ≤ (⌊3 * b * n / 4⌋₊ : ℝ) ∧ (⌊3 * b * n / 4⌋₊ : ℝ) < b * n := by
  have hlo := Nat.sub_one_lt_floor (3 * b * n / 4)
  have hhi := Nat.floor_le (show (0 : ℝ) ≤ 3 * b * n / 4 by linarith)
  constructor <;> linarith

/-- A sum of local terms, each on at most `r_*` qubits, has bandwidth `max(1, r_* Δ)` for the check
Hamiltonian. -/
theorem h16_band {n m : ℕ} (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rs) :
    HasBandwidth S.ham (∑ j, v j) (max 1 ((rs : ℝ) * Δ)) := by
  refine qb_hasBandwidth_sum _ _ fun j _ =>
    (sec_7_bandwidth_proof S Δ hinc (Sv j) (v j) (hv j).1 _ ?_).1
  refine le_trans ?_ (le_max_right _ _)
  have hr : ((Sv j).card : ℝ) ≤ rs := by exact_mod_cast (hv j).2
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- If `[D, v_j] P = 0` for every `j`, then `[D, Σ_j v_j] P = 0`. -/
theorem h16_comm_sum {M : Type*} [Ring M] {κ : Type*} [Fintype κ] (D P : M) (v : κ → M)
    (h : ∀ j, (D * v j - v j * D) * P = 0) : (D * ∑ j, v j - (∑ j, v j) * D) * P = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => h j

/-- The code space lies in every window `P_c` with `c ≥ 0`. -/
theorem h16_window_code {n m : ℕ} (S : StabCode n m) (c : ℝ) (hc : 0 ≤ c) :
    specProj S.ham c * S.sector 0 = S.sector 0 := by
  have h0 : (hw (0 : Fin m → ZMod 2) : ℝ) ≤ c := by
    rw [(h8_hw_eq_zero (0 : Fin m → ZMod 2)).mpr rfl, Nat.cast_zero]
    exact hc
  rw [ss_specProj_sector S c 0, ite_eq_left h0]

/-- The decoder properties of the reachability decoder for a perturbation `V = Σ_j v_j` and jump
operators `T_μ(u)`, all on at most `r_*` qubits, when `b n / 2 + r_* Δ ≤ E_*` and the barrier
exceeds `E_*`. -/
theorem h16_decoder_props {n m : ℕ} (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ)
    (b : ℝ) (Estar : ℕ) (hlow : b / 2 * n + (rs : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rs)
    {ι : Type*} (T : ℝ → ι → Qubits n →L[ℂ] Qubits n) (ST : ℝ → ι → Finset (Fin n))
    (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ rs)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖ampl (S.reachDecDual Estar Rp τ₀) R A‖ ≤ 1 ∧
      ampl (S.reachDecDual Estar Rp τ₀) R A * S.ham.rTensor R =
        S.ham.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A ∧
      (ampl (S.reachDecDual Estar Rp τ₀) R A * (∑ j, v j).rTensor R -
          (∑ j, v j).rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
        (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 ∧
      ∀ s μ, (ampl (S.reachDecDual Estar Rp τ₀) R A * (T s μ).rTensor R -
          (T s μ).rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
        (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 := by
  have hcut : 16 * (b / 32) * (n : ℝ) = b / 2 * n := by ring
  obtain ⟨-, -, -, hamp⟩ := def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀
  obtain ⟨hnorm, hcomm⟩ := hamp R A hA
  refine ⟨hnorm, hcomm, ?_, fun s μ => ?_⟩
  · rw [hcut, h10_rTensor_sum R Finset.univ v]
    exact h16_comm_sum _ _ _ fun j =>
      lemma_7_2_proof S Δ rs hinc b Estar hlow hbar Rp τ₀ R A (Sv j) (hv j).2 (v j) (hv j).1
  · rw [hcut]
    exact lemma_7_2_proof S Δ rs hinc b Estar hlow hbar Rp τ₀ R A (ST s μ) (hT s μ).2 (T s μ)
      (hT s μ).1

/-- **Theorem 1.4** (arbitrary stabilizer codes with a linear Pauli energy barrier), local
Markovian storage, in the preparation form and in the encoded form. -/
theorem thm_1_4_proof (Δ r rdyn : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (T Sj : ℝ → ι → Qubits n →L[ℂ] Qubits n)
        (ST : ℝ → ι → Finset (Fin n)),
        (∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ rdyn) →
        (∀ u, ∑ μ, star (Sj u μ) * T u μ = 0) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          |γ u| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖Sj u μ‖ ≤ K₀ * (n : ℝ) ^ α₀) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u)
            (gibbsState β (S.ham + ∑ j, v j)) = 0) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → IntervalIntegrable
          (fun u => lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u) (Φ u X))
          MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → Φ t X - X =
          ∫ u in (0 : ℝ)..t, lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u) (Φ u X)) →
      ∀ t : ℝ, 0 ≤ t →
        t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
            specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
          DiamondLe (S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 -
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ 𝓕)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) := by
  obtain ⟨n₀, hn₀⟩ := size_local Δ (max r rdyn) b (5 / 2) K₀ α₀ hb (by norm_num) hK₀
  have hl : b * (5 / 2) / 80 = b / 32 := by ring
  refine ⟨n₀, fun n hn m S hinc hbar Rp τ₀ hτ₀ _ κ _ v Sv hv hV ε β hVn hε hβ ι _ γ T Sj ST hT
    htrace hrate hstat Φ hΦ hint hgen t ht₀ ht => ?_⟩
  obtain ⟨h1, -, hBn, hsize⟩ := hn₀ n hn
  rw [hl] at hBn hsize
  obtain ⟨hlow, hlt⟩ := h16_level b n _ ((le_max_left _ _).trans hBn)
    ((le_max_right _ _).trans hBn)
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rdyn :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
  have hT' : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ max r rdyn :=
    fun u μ => ⟨(hT u μ).1, (hT u μ).2.trans (le_max_right _ _)⟩
  obtain ⟨hDec, hDecd, hfix, -⟩ := def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀
  have hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [FiniteDimensional ℂ K] [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
      (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
        specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
      DiamondLe (S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 -
          S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ 𝓕)
        (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) :=
    fun K _ _ _ _ 𝓕 h𝓕 hsupp =>
      sec_7_reduction_local_api S.ham (∑ j, v j) (ss_ham_selfAdjoint S) hV n h1 _ (b / 32) ε β
        K₀ α₀ (lt_max_of_lt_left one_pos) (by positivity) hK₀ hVn hε
        (h16_band S Δ (max r rdyn) hinc v Sv hv') (tq_finrank_le n) hβ γ T Sj htrace hrate hstat
        Φ hΦ hint hgen _ _ hDec hDecd
        (fun R _ _ _ A hA => h16_decoder_props S Δ (max r rdyn) hinc b _ hlow (hbar _ hlt) Rp τ₀
          hτ₀ v Sv hv' T ST hT' R A hA)
        hsize K 𝓕 h𝓕 hsupp t ht₀ ht
  exact ⟨fun Lg _ _ _ _ W hW hWW => diamondLe_encoding_of_preparation _ _ (S.sector 0) _
    (specProj_selfAdjoint _ _) (h16_window_code S _ (by positivity)) hfix _ hprep Lg W hW hWW,
    hprep⟩

end PassiveMemory
