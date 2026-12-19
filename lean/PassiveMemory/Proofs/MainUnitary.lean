-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CssAssembly
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Sizes
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.ReductionUnitary

/-!
# Theorem 1.2(c) for CSS codes

The zero-temperature unitary storage theorem for the minimum-weight decoder of a CSS code, in
diamond norm.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- Theorem 1.2(c): zero-temperature unitary storage, in diamond norm. -/
theorem thm_1_2_c_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
        [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
        (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
          specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
        DiamondLe
          (C.decChan E ∘ₗ sandwich (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)))
              (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))) ∘ₗ 𝓕 -
            C.decChan E ∘ₗ 𝓕)
          ((4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)))) ∧
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
        DiamondLe
          (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ C.decChan E ∘ₗ
              sandwich (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)))
                (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))) ∘ₗ sandwich W W -
            LinearMap.id)
          ((4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2))) := by
  obtain ⟨hDec, hDecd, -, hfix⟩ := def_2_2_decoder_channel_proof C E
  have hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
      (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
        specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
      DiamondLe
        (C.decChan E ∘ₗ sandwich (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)))
            (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))) ∘ₗ 𝓕 -
          C.decChan E ∘ₗ 𝓕)
        ((4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2))) := by
    intro K _ _ _ _ 𝓕 h𝓕 hsupp
    exact sec_7_reduction_unitary_proof (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n
      (tq_one_le hs hd₀ hn) (max 1 ((r : ℝ) * Δ)) (s * d₀ / 80) ε
      (lt_max_of_lt_left one_pos) (by positivity) hVn hε (tq_band C Δ r hinc v Sv hv)
      (C.decChan E) (C.decChanDual E) hDec hDecd
      (fun R _ _ _ A hA => ⟨(css_decoded_props C E Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA).1,
        (css_decoded_props C E Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA).2.1,
        css_decoded_comm_sum C E Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA v Sv hv⟩)
      K 𝓕 h𝓕 hsupp t ht
  refine ⟨hprep, fun Lg _ _ _ _ W hW hWW => ?_⟩
  exact diamondLe_encoding_of_preparation (C.decChan E) _ C.codeProj
    (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) (specProj_selfAdjoint _ _)
    (css_window_codeProj C (by positivity)) hfix _ hprep Lg W hW hWW

end PassiveMemory
