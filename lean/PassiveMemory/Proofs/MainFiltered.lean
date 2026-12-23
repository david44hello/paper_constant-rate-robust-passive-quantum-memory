-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CssAssembly
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.ReductionFiltered
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary

/-!
# Theorem 1.2(a) for CSS codes

The storage theorem for Heisenberg-filtered generators, for the minimum-weight decoder of a CSS
code, in diamond norm.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- A contraction supported on at most `r` qubits has norm at most one and `H₀`-bandwidth
`max(1, r Δ)`. -/
theorem mf_local_props {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (S : Qubits n →L[ℂ] Qubits n) (hS : S ∈ localContractions n r) :
    ‖S‖ ≤ 1 ∧ HasBandwidth (checkHam C) S (max 1 ((r : ℝ) * Δ)) := by
  obtain ⟨hS₁, St, hSt, hcard⟩ := hS
  refine ⟨hS₁, qb_hasBandwidth_mono (lemma_2_3_bandwidth_proof C Δ hinc St S hSt _ le_rfl).1 ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  have hr : (St.card : ℝ) ≤ r := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- The decoded observable of a contraction has norm at most one, commutes with `H₀ ⊗ I`, and has
vanishing commutators on the window `16 λ n` with `V ⊗ I` and with `S ⊗ I` for every local
contraction `S`. -/
theorem mf_decoded {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ rstar : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rstar)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖ampl (C.decChanDual E) R A‖ ≤ 1 ∧
      ampl (C.decChanDual E) R A * (checkHam C).rTensor R =
        (checkHam C).rTensor R * ampl (C.decChanDual E) R A ∧
      (ampl (C.decChanDual E) R A * (∑ j, v j).rTensor R -
          (∑ j, v j).rTensor R * ampl (C.decChanDual E) R A) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 ∧
      ∀ S ∈ localContractions n rstar,
        (ampl (C.decChanDual E) R A * S.rTensor R - S.rTensor R * ampl (C.decChanDual E) R A) *
          (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := by
  obtain ⟨hD, hDH, hloc⟩ :=
    css_decoded_props C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn R A hA
  refine ⟨hD, hDH,
    css_decoded_comm_sum C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn R A hA v Sv hv, ?_⟩
  rintro S ⟨-, St, hSt, hcard⟩
  exact hloc S St hSt hcard

/-- Theorem 1.2(a) for preparation channels: for a channel `ℱ` with outputs in the window
`λ n / 2`, the decoded evolution stays within `exp (-c n)` of the decoded preparation. -/
theorem mf_prep {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ rstar : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀)
    (hsound : C.Sound s) (hdist : C.DistAtLeast (d₀ * n)) (h1 : 1 ≤ n)
    (hn : 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n)
    (hBn : max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    (hsize : (1 + Real.sqrt 3) * ((16 + 8 * (s * d₀ / 80 / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) * n / 4))
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rstar) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n)) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (checkHam C + ∑ j, v j)) =
      gibbsState β (checkHam C + ∑ j, v j))
    (hdual : ∀ u, IsTraceDual (L u) (Ld u))
    (hint : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X))
    (hclass : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
      InFilteredClass (checkHam C + ∑ j, v j) (localContractions n rstar) (Ld u)
        (K₀ * (n : ℝ) ^ α₀))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (cRate s d₀ rstar Δ * n))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) :
    DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
      (Real.exp (-(cRate s d₀ rstar Δ) * n)) := by
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hB : 0 < max 1 ((rstar : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨hDec, hDecd, -, -⟩ := def_2_2_decoder_channel_proof C E
  exact sec_7_reduction_filtered_proof (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n h1
    _ (s * d₀ / 80) ε β K₀ α₀ hB hlam hBn hK₀ hVn hε (tq_band C Δ rstar hinc v Sv hv)
    (tq_finrank_le n) hβ Φ L Ld hΦ hΦgibbs hdual hint hgen (localContractions n rstar)
    (fun S hS => mf_local_props C Δ rstar hinc S hS) hclass (C.decChan E) (C.decChanDual E) hDec
    hDecd (fun R _ _ _ A hA => mf_decoded C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn v Sv hv R A hA)
    hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- Theorem 1.2(a): storage under Heisenberg-filtered generators, in diamond norm. -/
theorem thm_1_2_a_proof (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 → 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
      ∀ Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ t, 0 ≤ t → Φ t (gibbsState β (checkHam C + ∑ j, v j)) =
          gibbsState β (checkHam C + ∑ j, v j)) →
        (∀ u, IsTraceDual (L u) (Ld u)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
          InFilteredClass (checkHam C + ∑ j, v j) (localContractions n (max r rA)) (Ld u)
            (K₀ * (n : ℝ) ^ α₀)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ (max r rA) Δ * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              C.decChan E ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
            specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
          DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) := by
  obtain ⟨n₀, hn₀⟩ := size_filtered Δ (max r rA) s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₀, fun n hn mX mZ C E hinc hsound hdist κ _ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs
    hdual hint hgen hclass t ht₀ ht => ?_⟩
  obtain ⟨h1, hnc, hBn, hsize⟩ := hn₀ n hn
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
  have hprep := fun (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [FiniteDimensional ℂ K] [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)) (h𝓕 : IsChannel 𝓕) =>
    mf_prep C E Δ (max r rA) hinc s d₀ K₀ α₀ hs hd₀ hK₀ hsound hdist h1 hnc hBn hsize v Sv hv' hV
      ε β hVn hε hβ Φ L Ld hΦ hΦgibbs hdual hint hgen hclass t ht₀ ht K 𝓕 h𝓕
  refine ⟨fun Lg _ _ _ _ W hW hWW => ?_, hprep⟩
  have hwin : 0 ≤ s * d₀ / 80 / 2 * n := by positivity
  exact diamondLe_encoding_of_preparation (C.decChan E) (Φ t) C.codeProj
    (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) (specProj_selfAdjoint _ _)
    (css_window_codeProj C hwin) (def_2_2_decoder_channel_proof C E).2.2.2 _ hprep Lg W hW hWW

end PassiveMemory
