-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Proofs.MainFiltered
public import PassiveMemory.Proofs.MixingLocal

/-!
# Mixing times and the KMS gap under Heisenberg-filtered dynamics

Theorem 1.3(ii) and 1.3(iii) for the Heisenberg-filtered dynamics of Theorem 1.2(a), each as a single
statement: the storage bound of Theorem 1.2(a) is no longer a hypothesis but is derived.

* Mixing times. Theorem 1.2(a) gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
  with `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟(τ) W`. The decoder `𝒟_W` is a channel, hence a
  trace-norm contraction, and `ℰ_W` is a channel, hence maps states to states, so the abstract mixing
  bound applies with `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. For a time-independent filtered generator `L` with trace dual `L†`, the three side
  conditions of Theorem 1.2(a) that are not assumed here follow from the other hypotheses.
  - KMS detailed balance contains the trace duality of `L` and `L†`.
  - Trace preservation of the channels `Φ_t` and the master equation give `Tr(L X) = 0` for all `X`,
    that is `L†(1) = 0`.
  - KMS detailed balance gives `L(σ) = σ^{1/2} L†(1) σ^{1/2} = 0`, and a time-independent generator
    with `L(σ) = 0` leaves `σ` invariant, so `Φ_t(σ) = σ` for all `t ≥ 0`.
  Theorem 1.2(a) then gives the storage bound, and the abstract gap theorem gives the gap bound.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

/-! ### Theorem 1.3(ii) for the filtered dynamics -/

/-- **Theorem 1.3(ii)** for the Heisenberg-filtered dynamics of Theorem 1.2(a) (exponential
mixing-time lower bound). For constants `Δ, r, r_A, s, d₀, K₀, α₀` there is a size `n₁` such that for
every `n ≥ n₁`: for every CSS code, perturbation `V`, inverse temperature `β ≥ β₀` and evolution by
channels `Φ_t` fixing the Gibbs state and solving the master equation of generators `L_u` in the
Heisenberg-filtered class, all exactly as in Theorem 1.2(a); for every encoding isometry `W` onto the
code space (`W† W = 1`, `W W† = Π`) and any two orthonormal logical vectors `x`, `y`; with `c` the
exponent of Theorem 1.2(a) and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`. -/
theorem thm_1_3_ii_filtered_proof (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ),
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
  obtain ⟨n₁, h1⟩ := thm_1_2_a_proof Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₁, fun n hn mX mZ C hinc hsound hdist κ _ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs
    hdual hint hgen hclass Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  obtain ⟨E⟩ := dec_reps_exist C
  have hstore := h1 n hn mX mZ C E hinc hsound hdist κ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs
    hdual hint hgen hclass
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ C.decChan E)
    (sandwich W W) (h15_traceNorm_map_le (isChannel_decode_of_isometry C E W hW hWW))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### Theorem 1.3(iii) for the filtered dynamics -/

/-- **Theorem 1.3(iii)** for the Heisenberg-filtered dynamics of Theorem 1.2(a) (exponentially small
KMS spectral gap). Fix constants `Δ, r, r_A, s, d₀, K₀, α₀`, an inverse temperature `β ≥ β₀ =
2 log 2 / λ` (`λ = s d₀ / 80`) and any `c'' < c` (`c` the exponent of Theorem 1.2(a)). There is a size
`n₃` such that for every `n ≥ n₃`: for every CSS code on `n` qubits with (Q1), (Q3), distance at
least `d₀ n` and `k ≥ 1`, every perturbation `V` as in Theorem 1.1, every time-independent generator
`L` with trace dual `L†` that satisfies KMS detailed balance with respect to `σ_β(H)` (`H = H₀ + V`)
and whose adjoint `L†` lies in the Heisenberg-filtered class of Proposition 5.2 over the contractions
on at most `r_* = max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`, and every
evolution by channels `Φ_t` solving the master equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The
conditions `L†(1) = 0` and `Φ_t(σ_β) = σ_β` of Theorem 1.2(a) are not assumed: they follow from the
trace preservation of `Φ_t` and from KMS detailed balance. -/
theorem thm_1_3_iii_filtered_proof (Δ r rA : ℕ) (s d₀ K₀ α₀ β cpp : ℝ) (hs : 0 < s)
    (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (hcpp : cpp < cRate s d₀ (max r rA) Δ) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) → 1 ≤ C.k →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        IsKMSDetailedBalance (gibbsState β (checkHam C + ∑ j, v j)) L Ld →
        InFilteredClass (checkHam C + ∑ j, v j) (localContractions n (max r rA)) Ld
          (K₀ * (n : ℝ) ^ α₀) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₁, h1⟩ := thm_1_2_a_proof Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀
  obtain ⟨n₃, h3⟩ := thm_1_3_iii_proof Δ (max r rA) s d₀ β cpp hs hd₀ hβpos hcpp
  refine ⟨max n₁ n₃, fun n hn mX mZ C hinc hsound hdist hk κ _ v Sv hv hV ε hVn hε L Ld hKMS
    hclass Φ hΦ hint hgen => ?_⟩
  obtain ⟨E⟩ := dec_reps_exist C
  have hstat := e2_gibbs_stationary C Δ hinc (∑ j, v j) hV ε hVn β hβpos.le L Ld hKMS Φ hΦ hint hgen
  have hLd1 : Ld 1 = 0 :=
    h2_Ld_one L Ld hKMS.1 (h2_tr_L Φ L hint hgen fun t ht => (hΦ t ht).2)
  have hstore := h1 n (le_of_max_le_left hn) mX mZ C E hinc hsound hdist κ v Sv hv hV ε β hVn hε hβ
    Φ (fun _ => L) (fun _ => Ld) hΦ (fun t ht => rf_gibbs_const L Φ _ hstat hint hgen t ht)
    (fun _ => hKMS.1) hint hgen (Filter.Eventually.of_forall fun _ _ => ⟨hLd1, hclass⟩)
  exact h3 n (le_of_max_le_right hn) mX mZ C E hinc hk κ v hV ε hVn hε L Ld Φ hKMS hΦ hint hgen
    fun t ht0 htT => (hstore t ht0 htT).1

end PassiveMemory
