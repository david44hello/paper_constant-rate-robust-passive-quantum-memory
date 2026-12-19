-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Channels
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Proofs.Reduction
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.BarrierStorage
public import PassiveMemory.Proofs.StabSectors
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Spectral

/-!
# Gibbs-sampler storage with the reachability decoder

Storage of a Pauli stabilizer memory with a linear energy barrier under a time-independent Gibbs
sampler `L = κ ℒ` whose adjoint is `κ (i [B_γ, ·] + Φ_γ†)`, decoded by the reachability decoder at
the level `E_* = ⌊3 b n / 4⌋`, given the bounds of Propositions 5.5 and 5.6 on the decoded
observables. It is the abstract sampler storage bound applied with

* `H₀` the check Hamiltonian, `V = Σ_j v_j`, `λ = b / 32`, `B = max(1, r_* Δ)` with
  `r_* = max(r, r_A)`;
* the decoder properties: the reachability decoder is a channel with trace dual
  `𝒟_reach†`, whose ampliations map contractions to contractions;
* the sampler bounds, taken as hypotheses in the form of Propositions 5.5 and 5.6 with
  `ε₀ = λ / 4` and `η = η(λ, B)`;
* the size condition `(1 + √3) κ (2 + 2 b + a₅ + a₆) ≤ e^{κ₀ n / 4}`, which holds for all large
  `n` since `κ ≤ n^{c₀}` and the bracket grows polynomially.

The encoded form follows from the preparation form, since the decoder fixes every operator on the
code space and the code space lies in the window `H₀ ≤ λ n / 2`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct

/-- A size bound `(1 + √3) (x y) ≤ e` with `y ≥ 0` gives `(1 + √3) (κ y) ≤ e` for every `κ ≤ x`. -/
theorem e1_size_mono {κc x y e : ℝ} (hκ : κc ≤ x) (hy : 0 ≤ y)
    (h : (1 + Real.sqrt 3) * (x * y) ≤ e) : (1 + Real.sqrt 3) * (κc * y) ≤ e :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hy) (by positivity)) h

/-- For `a ≥ 0` and `x ≥ 0` the logarithmic bound `C_b log (2 + a x)` is nonnegative. -/
theorem e1_log_bound_nonneg {Cb a x : ℝ} (hCb : 0 ≤ Cb) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ Cb * Real.log (2 + a * x) := by
  have hax : 0 ≤ a * x := mul_nonneg ha hx
  exact mul_nonneg hCb (Real.log_nonneg (by linarith))

/-- A temperature with `2 log 2 / λ ≤ β` and `λ > 0` is nonnegative. -/
theorem e1_beta_nonneg {lam β : ℝ} (hlam : 0 < lam) (hβ : 2 * Real.log 2 / lam ≤ β) : 0 ≤ β :=
  le_trans (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg one_le_two)) hlam.le) hβ

/-- The preparation form of the sampler storage bound with the reachability decoder, at a fixed
size `n` satisfying the size conditions. -/
theorem e1_prep {n m : ℕ} (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ)
    (b β Cb a₅ a₆ : ℝ) (hb : 0 < b) (hn : 1 ≤ n) (Estar : ℕ) (Rp : S.ReachReps Estar)
    (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rs) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ)
    (hκc : 0 < κc) (hCb : 0 ≤ Cb) (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆) (hdual : IsTraceDual L Ld)
    (hLd : ∀ X : Qubits n →L[ℂ] Qubits n,
      Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X))
    (hstat : L (gibbsState β (S.ham + ∑ j, v j)) = 0) (hBγ : ‖Bγ‖ ≤ Cb)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Φd R (ampl (S.reachDecDual Estar Rp τ₀) R A)‖ ≤ 2 ∧
        ‖ampl Φd R (ampl (S.reachDecDual Estar Rp τ₀) R A) *
            (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
          a₅ * Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n / 2) ∧
        ‖(ampl (S.reachDecDual Estar Rp τ₀) R A * Bγ.rTensor R -
              Bγ.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
            (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
          a₆ * Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n))
    (hsize : (1 + Real.sqrt 3) * (κc * (2 + 2 * Cb + a₅ + a₆)) ≤
      Real.exp (kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) * n / 4))
    (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) / 8 * n))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
      specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) :
    DiamondLe (S.reachDec Estar Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 - S.reachDec Estar Rp τ₀ ∘ₗ 𝓕)
      (Real.exp (-(kappa0 (b / 32) (max 1 ((rs : ℝ) * Δ)) / 8) * n)) := by
  obtain ⟨hDec, hDecd, -, hamp⟩ := def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀
  refine sec_7_reduction_sampler_api S.ham (∑ j, v j) (ss_ham_selfAdjoint S) hV n hn
    (max 1 ((rs : ℝ) * Δ)) (b / 32) ε β (lt_max_of_lt_left one_pos) (by positivity) hVn hε
    (h16_band S Δ rs hinc v Sv hv) (tq_finrank_le n) hβ L Ld Φd Bγ κc Cb a₅ a₆ hκc hCb ha₅ ha₆
    hdual hLd hstat Φ hΦ hint hgen (S.reachDec Estar Rp τ₀) (S.reachDecDual Estar Rp τ₀) hDec
    hDecd hBγ (fun R _ _ _ A hA => ⟨(hamp R A hA).1, hP R A hA⟩) hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- **Theorem 1.4**, exact Gibbs samplers with the reachability decoder (the analogue of
Theorem 1.2(b)), given the bounds of Propositions 5.5 and 5.6 and Gibbs stationarity. For constants
`Δ, r, r_A, b`, a fixed `β ≥ 2 log 2 / λ` (`λ = b/32`), `c₀` and the constants `C_b`, `C₁`, `C_β` of
Propositions 5.5 and 5.6, there is a size `n₂` such that for every `n ≥ n₂`: for every Pauli
stabilizer code with qubit incidence at most `Δ` and `E_bar ≥ b n`, with reachability decoder at the
level `E_* = ⌊3 b n / 4⌋` and a reference logical state `τ₀`, a perturbation `V` as in `thm_1_4`
(`‖V‖ ≤ ε n`, `ε ≤ ε₀ = λ/4`), and every evolution by channels `Φ_t` solving the master equation of
a time-independent generator `L = κ ℒ` (`0 < κ ≤ n^{c₀}`) that satisfies `L(σ_β) = 0` and whose
adjoint is `κ (i [B_γ, X] + Φ_γ†(X))` with, for every decoded observable
`D = (𝒟_reach† ⊗ id_R)(A)`, the bounds `‖B_γ‖ ≤ C_b log(2 + β (Δ + ε₀) n)`, `‖Φ_γ†(D)‖ ≤ 2`,
`‖Φ_γ†(D) Q‖ ≤ C₁ (1 + ε₀)² (1 + β)² n² e^{-η n / 2}` and `‖[D, B_γ] Q‖ ≤ C_β n³ e^{-η n}`
(Propositions 5.5 and 5.6, `Q = Q_{5λ/2}`, `B = max(1, max(r, r_A) Δ)`): for all `0 ≤ t ≤ e^{c n}`,
the two diamond-norm bounds of `thm_1_4` hold. -/
theorem thm_1_4_b_proof (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ : ℝ) (hb : 0 < b)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ → IsTraceDual L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
        L (gibbsState β (S.ham + ∑ j, v j)) = 0 →
        ‖Bγ‖ ≤ Cb * Real.log (2 + β * ((Δ : ℝ) + b / 32 / 4) * n) →
        (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A)‖ ≤ 2 ∧
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              C₁ * (1 + b / 32 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) ∧
            ‖(ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A * Bγ.rTensor R -
                  Bγ.rTensor R * ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              Cβ * (n : ℝ) ^ 3 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n)) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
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
  have hlam : 0 < b / 32 := by positivity
  have hβ0 := e1_beta_nonneg hlam hβ
  obtain ⟨n₀, hn₀⟩ := size_sampler Δ (max r rA) b (5 / 2) β c₀ Cb C₁ Cβ hb (by norm_num) hβ0
    hCb hC₁ hCβ
  refine ⟨n₀, ?_⟩
  intro n hn m S hinc _ Rp τ₀ hτ₀ _ κ _ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc hκcn hdual hLd
    hstat hBγ hP Φ hΦ hint hgen t ht₀ ht
  have h80 : b * (5 / 2) / 80 = b / 32 := by ring
  obtain ⟨h1n, -, -, hsz⟩ := hn₀ n hn
  rw [h80] at hsz
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left r rA)⟩
  have hlog := e1_log_bound_nonneg hCb
    (mul_nonneg hβ0 (by positivity : (0 : ℝ) ≤ Δ + b / 32 / 4)) (Nat.cast_nonneg n)
  have ha₅ : 0 ≤ C₁ * (1 + b / 32 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 := by positivity
  have ha₆ : 0 ≤ Cβ * (n : ℝ) ^ 3 := by positivity
  have hsize := e1_size_mono hκcn (by linarith) hsz
  obtain ⟨-, -, hfix, -⟩ := def_7_1_reach_decoder_proof S ⌊3 * b * n / 4⌋₊ Rp τ₀ hτ₀
  have hprep := fun (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [FiniteDimensional ℂ K] [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕)
      (hsupp : ∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
        specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) =>
    e1_prep S Δ (max r rA) hinc b β _ _ _ hb h1n _ Rp τ₀ hτ₀ v Sv hv' hV ε hVn hε hβ L Ld Φd Bγ
      κc hκc hlog ha₅ ha₆ hdual hLd hstat hBγ hP hsize Φ hΦ hint hgen t ht₀ ht K 𝓕 h𝓕 hsupp
  refine ⟨fun Lg _ _ _ _ W hW hWW => ?_, hprep⟩
  exact diamondLe_encoding_of_preparation _ _ (S.sector 0) (specProj S.ham (b / 32 / 2 * n))
    (specProj_selfAdjoint _ _) (h16_window_code S _ (by positivity)) hfix _ hprep Lg W hW hWW

end PassiveMemory
