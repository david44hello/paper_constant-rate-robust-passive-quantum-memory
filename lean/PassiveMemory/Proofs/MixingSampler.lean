-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Proofs.MainSampler
public import PassiveMemory.Proofs.MixingLocal
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGapQubits
public import PassiveMemory.Proofs.DecoderKraus

/-!
# Mixing times and the KMS gap under Gibbs samplers

Theorem 1.3(ii) and 1.3(iii) for the Gibbs samplers of Theorem 1.2(b), each as a single statement:
the storage bound of Theorem 1.2(b) is no longer a hypothesis but is derived.

* Mixing times. Theorem 1.2(b) gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
  with `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟(τ) W`. The decoder `𝒟_W` is a channel, hence a
  trace-norm contraction, and `ℰ_W` is a channel, hence maps states to states, so the abstract
  mixing bound applies with `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. KMS detailed balance contains the trace duality of `L` and `L†`, and together with the
  trace preservation of the channels `Φ_t` it gives the stationarity `L(σ_β) = 0`. These are the two
  side conditions of Theorem 1.2(b) that are not assumed here; Theorem 1.2(b) then gives the storage
  bound, and the abstract gap theorem gives the gap bound.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-! ### Theorem 1.3(ii) for Gibbs samplers -/

/-- **Theorem 1.3(ii)** for the Gibbs samplers of Theorem 1.2(b) (exponential mixing-time lower
bound). For constants `Δ, r, r_A, s, d₀`, a fixed `β ≥ β₀`, `c₀` and the constants `C_b`, `C₁`, `C_β`
of Propositions 5.5 and 5.6, there is a size `n₂` such that for every `n ≥ n₂`: for every CSS code,
perturbation `V`, time-independent generator `L = κ ℒ` with `L(σ_β) = 0` and the bounds of
Propositions 5.5 and 5.6 for the decoder `𝒟`, and evolution by channels `Φ_t` solving the master
equation of `L`, all exactly as in Theorem 1.2(b); for every encoding isometry `W` onto the code space
(`W† W = 1`, `W W† = Π`) and any two orthonormal logical vectors `x`, `y`; with `c` the exponent of
Theorem 1.2(b) and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`. -/
theorem thm_1_3_ii_sampler_proof (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ : ℝ) (hs : 0 < s)
    (hd₀ : 0 < d₀) (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁)
    (hCβ : 0 ≤ Cβ) :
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
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ (max r rA) Δ * n) →
          2 * (1 - Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) / 2 →
          ENNReal.ofReal (Real.exp (cRate s d₀ (max r rA) Δ * n)) ≤ tmixTr Φ σ εm ∧
            tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  obtain ⟨n₂, h2⟩ := thm_1_2_b_proof Δ r rA s d₀ β c₀ Cb C₁ Cβ hs hd₀ hβ hCb hC₁ hCβ
  refine ⟨n₂, fun n hn mX mZ C E hinc hsound hdist κ _ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc hκcn
    hdual hLd hstat hBγ hP Φ hΦ hint hgen Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  have hstore := h2 n hn mX mZ C E hinc hsound hdist κ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc hκcn
    hdual hLd hstat hBγ hP Φ hΦ hint hgen
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ C.decChan E)
    (sandwich W W) (h15_traceNorm_map_le (isChannel_decode_of_isometry C E W hW hWW))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### Theorem 1.3(iii) for Gibbs samplers -/

/-- **Theorem 1.3(iii)** for the Gibbs samplers of Theorem 1.2(b) (exponentially small KMS spectral
gap). Fix constants `Δ, r, r_A, s, d₀`, an inverse temperature `β ≥ β₀ = 2 log 2 / λ`
(`λ = s d₀ / 80`), `c₀`, the constants `C_b`, `C₁`, `C_β` of Propositions 5.5 and 5.6, and any
`c'' < c` (`c` the exponent of Theorem 1.2(b)). There is a size `n₃` such that for every `n ≥ n₃`: for
every CSS code on `n` qubits with (Q1), (Q3), distance at least `d₀ n` and `k ≥ 1`, every
perturbation `V` as in Theorem 1.1, every time-independent generator `L = κ ℒ` (`0 < κ ≤ n^{c₀}`)
that satisfies KMS detailed balance with respect to `σ_β(H)` (with trace dual `L†`), whose adjoint is
`κ (i [B_γ, X] + Φ_γ†(X))` with the bounds of Propositions 5.5 and 5.6 for the decoder `𝒟`, exactly as
in Theorem 1.2(b), and every evolution by channels `Φ_t` solving the master equation of `L`:
`gap_KMS(L) ≤ e^{-c'' n}`. The conditions that `L†` is the trace dual of `L` and `L(σ_β) = 0` of
Theorem 1.2(b) are not assumed: the first is part of KMS detailed balance, and the second follows
from KMS detailed balance and the trace preservation of `Φ_t`. -/
theorem thm_1_3_iii_sampler_proof (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ cpp : ℝ) (hs : 0 < s)
    (hd₀ : 0 < d₀) (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁)
    (hCβ : 0 ≤ Cβ) (hcpp : cpp < cRate s d₀ (max r rA) Δ) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) → 1 ≤ C.k →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        IsKMSDetailedBalance (gibbsState β (checkHam C + ∑ j, v j)) L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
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
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₂, h2⟩ := thm_1_2_b_proof Δ r rA s d₀ β c₀ Cb C₁ Cβ hs hd₀ hβ hCb hC₁ hCβ
  obtain ⟨n₃, h3⟩ := thm_1_3_iii_proof Δ (max r rA) s d₀ β cpp hs hd₀ hβpos hcpp
  refine ⟨max n₂ n₃, fun n hn mX mZ C E hinc hsound hdist hk κ _ v Sv hv hV ε hVn hε L Ld Φd Bγ κc
    hκc hκcn hKMS hLd hBγ hP Φ hΦ hint hgen => ?_⟩
  have hstat := e2_gibbs_stationary C Δ hinc (∑ j, v j) hV ε hVn β hβpos.le L Ld hKMS Φ hΦ hint hgen
  have hstore := h2 n (le_of_max_le_left hn) mX mZ C E hinc hsound hdist κ v Sv hv hV ε hVn hε L Ld
    Φd Bγ κc hκc hκcn hKMS.1 hLd hstat hBγ hP Φ hΦ hint hgen
  exact h3 n (le_of_max_le_right hn) mX mZ C E hinc hk κ v hV ε hVn hε L Ld Φ hKMS hΦ hint hgen
    fun t ht0 htT => (hstore t ht0 htT).1

end PassiveMemory
