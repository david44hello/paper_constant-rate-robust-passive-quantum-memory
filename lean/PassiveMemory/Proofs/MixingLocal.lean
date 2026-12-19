-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Proofs.MainLocal
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.KmsGapQubits
public import PassiveMemory.Proofs.DecoderKraus
public import PassiveMemory.Proofs.DecoderWeights
public import PassiveMemory.Proofs.ReductionLocal
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.AmpliationChannels

/-!
# Mixing times and the KMS gap under local Markovian dynamics

Theorem 1.3(ii) and 1.3(iii) for the local Markovian dynamics of Theorem 1.1, each as a single
statement: the storage bound of Theorem 1.1 is no longer a hypothesis but is derived.

* Mixing times. Theorem 1.1 gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`, with
  `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟(τ) W`. The decoder `𝒟_W` is a channel, hence a trace-norm
  contraction, and `ℰ_W` is a channel, hence maps states to states, so the abstract mixing bound
  applies with `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. For a time-independent local generator `L` the two side conditions of Theorem 1.1 that are
  not assumed here follow from the other hypotheses.
  - Trace preservation of the channels `Φ_t` and the master equation give `Tr(L X) = 0` for all `X`.
    With the trace dual `L†(X) = i γ [H, X] + Σ_μ S_μ† X T_μ` this is `L†(1) = Σ_μ S_μ† T_μ = 0`.
  - KMS detailed balance gives `L(σ) = L(σ^{1/2} 1 σ^{1/2}) = σ^{1/2} L†(1) σ^{1/2}`, and
    `L†(1) = 0` by the same trace argument, so the Gibbs state is stationary.
  Theorem 1.1 then gives the storage bound, and the abstract gap theorem gives the gap bound.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

/-! ### Side conditions of a time-independent generator -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The trace pairing is nondegenerate: if `Tr(A X) = 0` for every `X`, then `A = 0`. -/
theorem e2_eq_zero_of_tr (A : E →L[ℂ] E) (h : ∀ X : E →L[ℂ] E, tr (A * X) = 0) : A = 0 := by
  have h1 := h2_Ld_one (sandwich A 1)
    (sandwich (ContinuousLinearMap.adjoint 1) (ContinuousLinearMap.adjoint A))
    (isTraceDual_sandwich A 1) fun X => by
      simp only [am_sandwich_apply, ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.mul_def,
        mul_one]
      exact h X
  simpa only [am_sandwich_apply, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def, one_mul] using h1

/-- The trace of the local generator: `Tr(L(X)) = Tr((Σ_μ S_μ† T_μ) X)`. -/
theorem e2_tr_lindblad {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (X : E →L[ℂ] E) :
    tr (lindbladLocal γ H T S X) = tr ((∑ μ, star (S μ) * T μ) * X) := by
  unfold lindbladLocal
  rw [cf_tr_add, cf_tr_smul, cf_tr_sub, cf_tr_mul_comm H X, sub_self, mul_zero, zero_add,
    am_tr_sum, Finset.sum_mul, am_tr_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [cf_tr_mul_comm]
  simp only [mul_assoc]

/-- If the local generator has zero trace on every operator, then `Σ_μ S_μ† T_μ = 0`. -/
theorem e2_trace_cond {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (L : SuperOp E E) (hL : ∀ X, L X = lindbladLocal γ H T S X) (htr : ∀ X, tr (L X) = 0) :
    ∑ μ, star (S μ) * T μ = 0 :=
  e2_eq_zero_of_tr _ fun X => by rw [← e2_tr_lindblad, ← hL]; exact htr X

/-- A generator in KMS detailed balance with respect to a faithful state `σ`, whose evolution
consists of trace-preserving maps, has `σ` as a stationary state. -/
theorem e2_stationary (σ : E →L[ℂ] E) (hσ : IsDensity σ) (Cσ : ℝ)
    (hσlow : ∀ x : E, Real.exp (-Cσ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ)
    (L Ld : SuperOp E E) (hKMS : IsKMSDetailedBalance σ L Ld) (Φ : ℝ → SuperOp E E)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X))
    (hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t)) :
    L σ = 0 := by
  have hσsa := h2_sigma_sa hσ
  have hge : ∀ x ∈ spectrum ℝ σ, Real.exp (-Cσ) ≤ x :=
    (algebraMap_le_iff_le_spectrum hσsa).1 (h2_lower hσ _ hσlow)
  have hpos : ∀ x ∈ spectrum ℝ σ, 0 < x := fun x hx => (Real.exp_pos _).trans_le (hge x hx)
  exact h2_L_sigma L Ld (h2_sqrt_mul_sqrt hσsa hpos) hKMS.2.2
    (h2_Ld_one L Ld hKMS.1 (h2_tr_L Φ L hint hgen hΦtr))

end Generator

/-! ### The Gibbs state on qubits -/

section Qubits

variable {n mX mZ : ℕ}

/-- For a CSS code with combined qubit incidence at most `Δ` and a perturbation `V = V†` with
`‖V‖ ≤ ε n`, a generator in KMS detailed balance with respect to `σ_β(H₀ + V)`, `β ≥ 0`, whose
evolution consists of channels, has `σ_β(H₀ + V)` as a stationary state. -/
theorem e2_gibbs_stationary (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (hV : IsSelfAdjoint V) (ε : ℝ) (hVn : ‖V‖ ≤ ε * n) (β : ℝ)
    (hβ : 0 ≤ β) (L Ld : SuperOp (Qubits n) (Qubits n))
    (hKMS : IsKMSDetailedBalance (gibbsState β (checkHam C + V)) L Ld)
    (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
      Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) :
    L (gibbsState β (checkHam C + V)) = 0 := by
  have := h15_qubits_nontrivial n
  have hlo := h15_form_lo C Δ hinc V ε hVn
  have hhi := h15_form_hi C Δ hinc V ε hVn
  have hHsa : IsSelfAdjoint (checkHam C + V) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (qb_checkHam_selfAdjoint C) hV
  exact e2_stationary _ (h15_gibbs_isDensity _ hHsa hβ hlo hhi) _
    (app_b_gibbs_lower_proof _ hHsa n (tq_finrank_le n) β _ _ hβ hlo hhi) L Ld hKMS Φ hint hgen
    fun t ht => (hΦ t ht).2

end Qubits

/-! ### Theorem 1.3(ii) for the local dynamics -/

/-- **Theorem 1.3(ii)** for the local Markovian dynamics of Theorem 1.1 (exponential mixing-time
lower bound). For constants `Δ, r, r_dyn, s, d₀, K₀, α₀` there is a size `n₀` such that for every
`n ≥ n₀`: for every CSS code, perturbation `V`, inverse temperature `β ≥ β₀` and evolution by
channels `Φ_t` solving the master equation of a local Lindblad generator, all exactly as in
Theorem 1.1; for every encoding isometry `W` onto the code space (`W† W = 1`, `W W† = Π`) and any two
orthonormal logical vectors `x`, `y`; with `c` the exponent of Theorem 1.1 and
`ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`. -/
theorem thm_1_3_ii_local_proof (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ),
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
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ (max r rdyn) Δ * n) →
          2 * (1 - Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n)) / 2 →
          ENNReal.ofReal (Real.exp (cRate s d₀ (max r rdyn) Δ * n)) ≤ tmixTr Φ σ εm ∧
            tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  obtain ⟨n₀, h0⟩ := thm_1_1_proof Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₀, fun n hn mX mZ C hinc hsound hdist κ _ v Sv hv hV ε β hVn hε hβ ι _ γ T S ST hT
    htr hrate hstat Φ hΦ hint hgen Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  obtain ⟨E⟩ := dec_reps_exist C
  have hstore := h0 n hn mX mZ C E hinc hsound hdist κ v Sv hv hV ε β hVn hε hβ ι γ T S ST hT htr
    hrate hstat Φ hΦ hint hgen
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ C.decChan E)
    (sandwich W W) (h15_traceNorm_map_le (isChannel_decode_of_isometry C E W hW hWW))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### Theorem 1.3(iii) for the local dynamics -/

/-- **Theorem 1.3(iii)** for the local Markovian dynamics of Theorem 1.1 (exponentially small KMS
spectral gap). Fix constants `Δ, r, r_dyn, s, d₀, K₀, α₀`, an inverse temperature `β ≥ β₀ =
2 log 2 / λ` (`λ = s d₀ / 80`) and any `c'' < c` (`c` the exponent of Theorem 1.1). There is a size
`n₃` such that for every `n ≥ n₃`: for every CSS code on `n` qubits with (Q1), (Q3), distance at
least `d₀ n` and `k ≥ 1`, every perturbation `V` as in Theorem 1.1, every time-independent local
Lindblad generator `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†` (`H = H₀ + V`) with every `T_μ` on at most
`r_dyn` qubits and rates `|γ|, Σ_μ ‖T_μ‖ ‖S_μ‖ ≤ K₀ n^{α₀}`, which satisfies KMS detailed balance with
respect to `σ_β(H)` (with trace dual `L†`), and every evolution by channels `Φ_t` solving the master
equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The conditions `Σ_μ S_μ† T_μ = 0` and `L(σ_β) = 0` of
Theorem 1.1 are not assumed: they follow from the trace preservation of `Φ_t` and from KMS detailed
balance. -/
theorem thm_1_3_iii_local_proof (Δ r rdyn : ℕ) (s d₀ K₀ α₀ β cpp : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hK₀ : 0 < K₀) (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (hcpp : cpp < cRate s d₀ (max r rdyn) Δ) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) → 1 ≤ C.k →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ) (T S : ι → Qubits n →L[ℂ] Qubits n)
        (ST : ι → Finset (Fin n)),
        (∀ μ, SupportedOn (T μ) (ST μ) ∧ (ST μ).card ≤ rdyn) →
        |γ| ≤ K₀ * (n : ℝ) ^ α₀ → ∑ μ, ‖T μ‖ * ‖S μ‖ ≤ K₀ * (n : ℝ) ^ α₀ →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        (∀ X, L X = lindbladLocal γ (checkHam C + ∑ j, v j) T S X) →
        IsKMSDetailedBalance (gibbsState β (checkHam C + ∑ j, v j)) L Ld →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₀, h0⟩ := thm_1_1_proof Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀
  obtain ⟨n₃, h3⟩ := thm_1_3_iii_proof Δ (max r rdyn) s d₀ β cpp hs hd₀ hβpos hcpp
  refine ⟨max n₀ n₃, fun n hn mX mZ C hinc hsound hdist hk κ _ v Sv hv hV ε hVn hε ι _ γ T S ST
    hT hγ hTS L Ld hL hKMS Φ hΦ hint hgen => ?_⟩
  obtain ⟨E⟩ := dec_reps_exist C
  have hstat := e2_gibbs_stationary C Δ hinc (∑ j, v j) hV ε hVn β hβpos.le L Ld hKMS Φ hΦ hint hgen
  have htr := e2_trace_cond γ _ T S L hL
    (h2_tr_L Φ L hint hgen fun t ht => (hΦ t ht).2)
  have hint' : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun u => lindbladLocal γ (checkHam C + ∑ j, v j) T S (Φ u X)) MeasureTheory.volume 0 t := by
    intro X t ht
    simpa only [hL] using hint X t ht
  have hgen' : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ u in (0 : ℝ)..t, lindbladLocal γ (checkHam C + ∑ j, v j) T S (Φ u X) := by
    intro X t ht
    simpa only [hL] using hgen X t ht
  have hstore := h0 n (le_of_max_le_left hn) mX mZ C E hinc hsound hdist κ v Sv hv hV ε β hVn hε hβ
    ι (fun _ => γ) (fun _ => T) (fun _ => S) (fun _ => ST) (fun _ μ => hT μ) (fun _ => htr)
    (Filter.Eventually.of_forall fun _ _ => ⟨hγ, hTS⟩)
    (Filter.Eventually.of_forall fun _ _ => by rw [← hL]; exact hstat) Φ hΦ hint' hgen'
  exact h3 n (le_of_max_le_right hn) mX mZ C E hinc hk κ v hV ε hVn hε L Ld Φ hKMS hΦ hint hgen
    fun t ht0 htT => (hstore t ht0 htT).1

end PassiveMemory
