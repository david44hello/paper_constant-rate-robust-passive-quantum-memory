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
# Theorem 1.2(b) for CSS codes

The storage theorem for Gibbs samplers with the two sampler bounds, for the minimum-weight decoder
of a CSS code, in diamond norm.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- A size bound `(1 + √3) (x y) ≤ e` with `y ≥ 0` gives `(1 + √3) (κ y) ≤ e` for every `κ ≤ x`. -/
theorem ms_size_mono {κc x y e : ℝ} (hκ : κc ≤ x) (hy : 0 ≤ y)
    (h : (1 + Real.sqrt 3) * (x * y) ≤ e) : (1 + Real.sqrt 3) * (κc * y) ≤ e :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hy) (by positivity)) h

/-- For `a ≥ 0` and `b ≥ 0` the logarithmic bound `Cb log (2 + a b)` is nonnegative. -/
theorem ms_log_bound_nonneg {Cb a b : ℝ} (hCb : 0 ≤ Cb) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Cb * Real.log (2 + a * b) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  exact mul_nonneg hCb (Real.log_nonneg (by linarith))

/-- Theorem 1.2(b): storage under a Gibbs sampler with the two sampler bounds, in diamond norm. -/
theorem thm_1_2_b_proof (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ → IsTraceDual L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
        L (gibbsState β (checkHam C + ∑ j, v j)) = 0 →
        ‖Bγ‖ ≤ Cb * Real.log (2 + β * ((Δ : ℝ) + s * d₀ / 80 / 4) * n) →
        (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
            ‖ampl Φd R (ampl (C.decChanDual E) R A)‖ ≤ 2 ∧
            ‖ampl Φd R (ampl (C.decChanDual E) R A) *
                (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
              C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
                Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) ∧
            ‖(ampl (C.decChanDual E) R A * Bγ.rTensor R -
                  Bγ.rTensor R * ampl (C.decChanDual E) R A) *
                (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
              Cβ * (n : ℝ) ^ 3 *
                Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n)) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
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
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hβ0 : 0 ≤ β :=
    le_trans (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg one_le_two)) hlam.le) hβ
  obtain ⟨n₀, hn₀⟩ := size_sampler Δ (max r rA) s d₀ β c₀ Cb C₁ Cβ hs hd₀ hβ0 hCb hC₁ hCβ
  refine ⟨n₀, ?_⟩
  intro n hn mX mZ C E hinc hsound hdist κ _ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc hκcn hdual hLd
    hstat hBγ hP Φ hΦ hint hgen t ht₀ ht
  obtain ⟨h1n, hnsize, -, hsz⟩ := hn₀ n hn
  obtain ⟨hDec, hDecd, -, hfix⟩ := def_2_2_decoder_channel_proof C E
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left r rA)⟩
  have hB : 0 < max 1 (((max r rA : ℕ) : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb := ms_log_bound_nonneg hCb (mul_nonneg hβ0 (by positivity : (0 : ℝ) ≤ Δ + s * d₀ / 80 / 4))
    (Nat.cast_nonneg n)
  have ha₅ : 0 ≤ C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 := by positivity
  have ha₆ : 0 ≤ Cβ * (n : ℝ) ^ 3 := by positivity
  have hsize := ms_size_mono hκcn (by linarith) hsz
  have hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
      (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
        specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
      DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
        (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) := by
    intro K _ _ _ _ 𝓕 h𝓕 hsupp
    refine sec_7_reduction_sampler_proof (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n
      h1n (max 1 (((max r rA : ℕ) : ℝ) * Δ)) (s * d₀ / 80) ε β hB hlam hVn hε
      (tq_band C Δ (max r rA) hinc v Sv hv') (tq_finrank_le n) hβ L Ld Φd Bγ κc _ _ _ hκc hb ha₅
      ha₆ hdual hLd hstat Φ hΦ hint hgen (C.decChan E) (C.decChanDual E) hDec hDecd hBγ ?_ hsize
      K 𝓕 h𝓕 hsupp t ht₀ ht
    intro R _ _ _ A hA
    exact ⟨(css_decoded_props C E Δ (max r rA) hinc s d₀ hs hd₀ hsound hdist hnsize R A hA).1,
      hP R A hA⟩
  refine ⟨?_, hprep⟩
  intro Lg _ _ _ _ W hW hWW
  exact diamondLe_encoding_of_preparation (C.decChan E) (Φ t) C.codeProj
    (specProj (checkHam C) (s * d₀ / 80 / 2 * n)) (specProj_selfAdjoint _ _)
    (css_window_codeProj C (by positivity)) hfix _ hprep Lg W hW hWW

end PassiveMemory
