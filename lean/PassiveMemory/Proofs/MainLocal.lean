-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CssAssembly
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.ReductionLocal

/-!
# Theorem 1.1 for CSS codes

The local Markovian storage theorem for the minimum-weight decoder of a CSS code, in diamond norm,
from the decoder properties and the reduction to a decoder with vanishing local commutators.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- For a contraction `A`, the decoded observable `D = (𝒟† ⊗ id_R)(A)` is a contraction, commutes
with `H₀ ⊗ I`, and its commutators with `V ⊗ I` and with every `T_μ(u) ⊗ I` vanish on the window. -/
theorem ml_decoded_props {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ rstar : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rstar)
    {ι : Type} (T : ℝ → ι → Qubits n →L[ℂ] Qubits n) (ST : ℝ → ι → Finset (Fin n))
    (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ rstar)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hA : ‖A‖ ≤ 1) :
    ‖ampl (C.decChanDual E) R A‖ ≤ 1 ∧
      ampl (C.decChanDual E) R A * (checkHam C).rTensor R =
        (checkHam C).rTensor R * ampl (C.decChanDual E) R A ∧
      (ampl (C.decChanDual E) R A * (∑ j, v j).rTensor R -
          (∑ j, v j).rTensor R * ampl (C.decChanDual E) R A) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 ∧
      ∀ u μ, (ampl (C.decChanDual E) R A * (T u μ).rTensor R -
          (T u μ).rTensor R * ampl (C.decChanDual E) R A) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := by
  obtain ⟨h1, h2, h3⟩ := css_decoded_props C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn R A hA
  exact ⟨h1, h2, css_decoded_comm_sum C E Δ rstar hinc s d₀ hs hd₀ hsound hdist hn R A hA v Sv hv,
    fun u μ => h3 (T u μ) (ST u μ) (hT u μ).1 (hT u μ).2⟩

/-- Theorem 1.1: local Markovian storage for CSS codes, in diamond norm. -/
theorem thm_1_1_proof (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 → 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
        (ST : ℝ → ι → Finset (Fin n)),
        (∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ rdyn) →
        (∀ u, ∑ μ, star (S u μ) * T u μ = 0) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          |γ u| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * (n : ℝ) ^ α₀) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u)
            (gibbsState β (checkHam C + ∑ j, v j)) = 0) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → IntervalIntegrable
          (fun u => lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u X))
          MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → Φ t X - X =
          ∫ u in (0 : ℝ)..t, lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u X)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ (max r rdyn) Δ * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              C.decChan E ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
            specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
          DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
            (Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n)) := by
  obtain ⟨n₀, hn₀⟩ := size_local Δ (max r rdyn) s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₀, fun n hn mX mZ C E hinc hsound hdist κ _ v Sv hv hV ε β hVn hε hβ ι _ γ T S ST hT
    htrace hrate hstat Φ hΦ hint hgen t ht₀ ht => ?_⟩
  obtain ⟨hn1, hnr, -, hsize⟩ := hn₀ n hn
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rdyn :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
  have hT' : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ max r rdyn :=
    fun u μ => ⟨(hT u μ).1, (hT u μ).2.trans (le_max_right _ _)⟩
  have hdec := def_2_2_decoder_channel_proof C E
  -- The preparation bound, from the reduction to decoders with vanishing local commutators.
  have hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [FiniteDimensional ℂ K] [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
      (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
        specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
      DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
        (Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n)) :=
    fun K _ _ _ _ 𝓕 h𝓕 hsupp =>
      sec_7_reduction_local_proof (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n hn1
        (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) (s * d₀ / 80) ε β K₀ α₀
        (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity) hK₀ hVn hε
        (tq_band C Δ (max r rdyn) hinc v Sv hv') (tq_finrank_le n) hβ γ T S htrace hrate hstat
        Φ hΦ hint hgen (C.decChan E) (C.decChanDual E) hdec.1 hdec.2.1
        (fun R _ _ _ A hA => ml_decoded_props C E Δ (max r rdyn) hinc s d₀ hs hd₀ hsound hdist
          hnr v Sv hv' T ST hT' R A hA) hsize K 𝓕 h𝓕 hsupp t ht₀ ht
  -- The encoded memory, from the preparation bound.
  refine ⟨fun Lg _ _ _ _ W hW hWW => ?_, hprep⟩
  exact diamondLe_encoding_of_preparation (C.decChan E) (Φ t) C.codeProj
    (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) (specProj_selfAdjoint _ _)
    (css_window_codeProj C (by positivity)) hdec.2.2.2 _ hprep Lg W hW hWW

end PassiveMemory
