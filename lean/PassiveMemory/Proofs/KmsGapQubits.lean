-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.DecoderChannel
public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Proofs.CodeDim
public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.AmpliationChannels
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.DecoderBlocks
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.Sizes
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# An exponentially small KMS spectral gap for CSS codes on qubits

Let `Π` be the code space projection of a CSS code on `n` qubits with `k ≥ 1` logical qubits, and
let `σ = σ_β(H₀ + V)` be the Gibbs state of the check Hamiltonian plus a perturbation with
`‖V‖ ≤ ε n`. Suppose the evolution `Φ_t` of a generator satisfying KMS detailed balance with respect
to `σ` stores the code space up to the error `e^{-c n}` in diamond norm for all `0 ≤ t ≤ T = e^{c n}`.

* The code space `ran Π` is a Hilbert space with the inclusion `W` as encoding isometry:
  `W† W = 1` and `W W† = Π`, since `Π` is a self-adjoint idempotent.
* The decoder `τ ↦ W† 𝒟(τ) W` is a trace-norm contraction: `𝒟` is a channel (Kraus operators
  `Π E_j†` with `Σ_j E_j Π E_j† = 1`), and conjugation by the contraction `W†` does not increase
  the trace norm.
* Two orthonormal codewords therefore stay at trace distance `≥ 2 (1 - e^{-c n})` at time `T`, so one
  of the two encoded states `ρ₀` has `‖Φ_T(ρ₀) - σ‖₁ ≥ 1 - e^{-c n} ≥ 1/2` for large `n`.
* From `0 ≤ H₀ ≤ Δ n` and `|⟨V x, x⟩| ≤ ε n ‖x‖²`, the Gibbs state satisfies `σ ≥ e^{-C}` with
  `C = n log 2 + β (Δ n + 2 ε n)`.
* The abstract gap bound gives `gap ≤ (C/2 + log 2) / T`, and `C/2 + log 2` grows linearly in `n`,
  so this is at most `e^{-c'' n}` for every `c'' < c` once `n` is large.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace ComplexOrder

local notation "adj" => ContinuousLinearMap.adjoint

/-! ### Channels and the trace norm -/

section Channels

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-- A channel does not increase the trace norm. -/
theorem h15_traceNorm_map_le {Ψ : SuperOp E F} (hΨ : IsChannel Ψ) (Y : E →L[ℂ] E) :
    traceNorm (Ψ Y) ≤ traceNorm Y := by
  have hD : DiamondLe Ψ 1 := diamondLe_of_forall_isDensity hΨ.1.map_adjoint
    fun R _ _ _ w hw => (h7_traceNorm_density _ (hΨ.ampl_isDensity hw)).le
  simpa using h7_traceNorm_le_of_diamondLe Ψ 1 hD Y

/-- Conjugation `X ↦ W X W†` by an isometry is a channel. -/
theorem h15_isChannel_sandwich (W : E →L[ℂ] F) (hW : adj W ∘L W = 1) :
    IsChannel (sandwich W W) := by
  have h := isChannel_sum_sandwich (Finset.univ : Finset Unit) (fun _ => W)
    (by rw [Finset.univ_unique, Finset.sum_singleton]; exact hW)
  rwa [Finset.univ_unique, Finset.sum_singleton] at h

end Channels

/-! ### The code space of a star projection -/

section Range

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The range of an operator, as a subspace. -/
noncomputable abbrev h15_range (p : E →L[ℂ] E) : Submodule ℂ E :=
  LinearMap.range (p : E →ₗ[ℂ] E)

instance h15_range_complete (p : E →L[ℂ] E) : CompleteSpace (h15_range p) :=
  FiniteDimensional.complete ℂ _

/-- The inclusion of a subspace is an isometry: `W† W = 1`. -/
theorem h15_range_isometry (p : E →L[ℂ] E) :
    adj (h15_range p).subtypeL ∘L (h15_range p).subtypeL = 1 := by
  rw [Submodule.adjoint_subtypeL]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- For a star projection `p`, the inclusion `W` of its range has `W W† = p`. -/
theorem h15_range_proj (p : E →L[ℂ] E) (hp : IsStarProjection p) :
    (h15_range p).subtypeL ∘L adj (h15_range p).subtypeL = p := by
  obtain ⟨_, hP'⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  rw [Submodule.adjoint_subtypeL]
  exact hP'.symm

omit [CompleteSpace E] in
/-- A subspace of dimension at least two contains two orthonormal vectors. -/
theorem h15_two_orthonormal (K : Submodule ℂ E) (hdim : 2 ≤ Module.finrank ℂ K) :
    ∃ x y : K, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 := by
  set b := stdOrthonormalBasis ℂ K
  refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b.orthonormal.1 _, b.orthonormal.1 _, ?_⟩
  exact b.orthonormal.2 (by simp [Fin.ext_iff])

/-- The decoder `τ ↦ W† D(τ) W`, for a channel `D` and the inclusion `W` of a subspace, is a
trace-norm contraction. -/
theorem h15_dec_contr (K : Submodule ℂ E) [CompleteSpace K] {D : SuperOp E E} (hD : IsChannel D)
    (Y : E →L[ℂ] E) :
    traceNorm ((sandwich (adj K.subtypeL) (adj K.subtypeL) ∘ₗ D) Y) ≤ traceNorm Y := by
  have hW : ‖K.subtypeL‖ ≤ 1 := Submodule.norm_subtypeL_le _
  have hWa : ‖adj K.subtypeL‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hWaa : ‖adj (adj K.subtypeL)‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint_adjoint]
  rw [LinearMap.comp_apply]
  exact (h7_traceNorm_conj_le _ _ hWa hWaa _).trans (h15_traceNorm_map_le hD Y)

/-- If a memory with code space `ran p` (of dimension at least two) and decoding channel `D` stores
with error `δ` at some time, then some encoded density operator is at trace distance at least
`1 - δ` from any given operator `σ` at that time. -/
theorem h15_far_state (p : E →L[ℂ] E) (hp : IsStarProjection p)
    (hdim : 2 ≤ Module.finrank ℂ (h15_range p)) {D : SuperOp E E} (hD : IsChannel D)
    (Φt : SuperOp E E) (σ : E →L[ℂ] E) (δ : ℝ)
    (hstore : ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg]
      [FiniteDimensional ℂ Lg] [CompleteSpace Lg] (W : Lg →L[ℂ] E),
      adj W ∘L W = 1 → W ∘L adj W = p →
      DiamondLe (sandwich (adj W) (adj W) ∘ₗ D ∘ₗ Φt ∘ₗ sandwich W W - LinearMap.id) δ) :
    ∃ ρ₀ : E →L[ℂ] E, IsDensity ρ₀ ∧ 1 - δ ≤ traceNorm (Φt ρ₀ - σ) := by
  set W := (h15_range p).subtypeL
  have hst := hstore (h15_range p) W (h15_range_isometry p) (h15_range_proj p hp)
  obtain ⟨x, y, hx, hy, hxy⟩ := h15_two_orthonormal _ hdim
  have hsep := h7_separation Φt (sandwich (adj W) (adj W) ∘ₗ D) (sandwich W W)
    (h15_dec_contr _ hD) δ (by rw [LinearMap.comp_assoc]; exact hst) x y hx hy hxy
  have hEnc := h15_isChannel_sandwich W (h15_range_isometry p)
  set a := Φt (sandwich W W ((innerSL ℂ x).smulRight x))
  set b := Φt (sandwich W W ((innerSL ℂ y).smulRight y))
  have htri := h7_traceNorm_add (a - σ) (σ - b)
  rw [sub_add_sub_cancel, h7_traceNorm_sub_comm σ b] at htri
  rcases le_or_gt (1 - δ) (traceNorm (a - σ)) with h | h
  · exact ⟨_, hEnc.map_isDensity (h7_density_rankOne x hx), h⟩
  · exact ⟨_, hEnc.map_isDensity (h7_density_rankOne y hy), by linarith⟩

end Range

/-! ### The decoder -/

section Code

variable {n mX mZ : ℕ}

/-- The Kraus operators `Π E_j†` of the decoder satisfy `Σ_j E_j Π Π E_j† = 1`. -/
theorem h15_decChan_kraus (C : CSSCode n mX mZ) (E : C.MinWeightReps) :
    ∑ j ∈ C.feasible, adj (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2)) ∘L
      (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2)) = ContinuousLinearMap.id ℂ _ := by
  have h := dec_identity C E
  rw [CSSCode.decObs] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, dec_proj_star C,
    ← ContinuousLinearMap.mul_def]
  calc pauli (E.rep j).1 (E.rep j).2 * C.codeProj * (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2))
      = pauli (E.rep j).1 (E.rep j).2 * (C.codeProj * C.codeProj) *
          star (pauli (E.rep j).1 (E.rep j).2) := by simp only [mul_assoc]
    _ = _ := by rw [dec_proj_idem C]

/-- The minimum-weight decoder is a channel. -/
theorem h15_isChannel_decChan (C : CSSCode n mX mZ) (E : C.MinWeightReps) :
    IsChannel (C.decChan E) :=
  isChannel_sum_sandwich _ _ (h15_decChan_kraus C E)

/-- The code space projection is a star projection. -/
theorem h15_codeProj_isStarProjection (C : CSSCode n mX mZ) : IsStarProjection C.codeProj :=
  ⟨dec_proj_idem C, dec_proj_star C⟩

/-- With `k ≥ 1` the code space has dimension at least two. -/
theorem h15_code_dim (C : CSSCode n mX mZ) (hk : 1 ≤ C.k) :
    2 ≤ Module.finrank ℂ (LinearMap.range (C.codeProj : Qubits n →ₗ[ℂ] Qubits n)) := by
  rw [sec_2_2_code_dim_proof C]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ C.k := Nat.pow_le_pow_right (by norm_num) hk

end Code

/-! ### The Gibbs state -/

section Gibbs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- `|Re ⟨V x, x⟩| ≤ ‖V‖ ‖x‖²`. -/
theorem h15_abs_re_inner_le (V : E →L[ℂ] E) (x : E) :
    |RCLike.re ⟪V x, x⟫_ℂ| ≤ ‖V‖ * ‖x‖ ^ 2 := by
  calc |RCLike.re ⟪V x, x⟫_ℂ| ≤ ‖⟪V x, x⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖V x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖V‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (V.le_opNorm x) (norm_nonneg _)
    _ = ‖V‖ * ‖x‖ ^ 2 := by ring

/-- With quadratic-form bounds `a ≤ H ≤ b`, the Gibbs state of `H` is a density operator. -/
theorem h15_gibbs_isDensity [Nontrivial E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {β a b : ℝ}
    (hβ : 0 ≤ β) (hlo : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ)
    (hhi : ∀ x : E, RCLike.re ⟪H x, x⟫_ℂ ≤ b * ‖x‖ ^ 2) : IsDensity (gibbsState β H) := by
  obtain ⟨r, hr, hpos, -⟩ := h12_tr_gibbs_bounds H hH hβ (h12_spectrum_ge H hH hlo)
    (h12_spectrum_le H hH hhi)
  have hG : (gibbsWeight β H).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (cfc_nonneg fun x _ => (Real.exp_pos _).le)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  refine ⟨?_, ?_⟩
  · unfold gibbsState
    rw [hr]
    refine hG.smul_of_nonneg ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hpos.le)
  · unfold gibbsState
    rw [cf_tr_smul, hr]
    exact inv_mul_cancel₀ hr0

end Gibbs

section GibbsQubits

variable {n mX mZ : ℕ}

theorem h15_qubits_nontrivial (n : ℕ) : Nontrivial (Qubits n) :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos)

/-- Lower quadratic-form bound for `H₀ + V`. -/
theorem h15_form_lo (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ) (hV : ‖V‖ ≤ ε * n) (x : Qubits n) :
    -(ε * n) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(checkHam C + V) x, x⟫_ℂ := by
  have h0 := ((app_b_check_bounds_proof Δ).1 mX mZ C hinc x).1
  have h1 := neg_abs_le (RCLike.re ⟪V x, x⟫_ℂ)
  have h2 := h15_abs_re_inner_le V x
  have h3 := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖x‖)
  rw [_root_.add_apply, inner_add_left, map_add]
  linarith

/-- Upper quadratic-form bound for `H₀ + V`. -/
theorem h15_form_hi (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ) (hV : ‖V‖ ≤ ε * n) (x : Qubits n) :
    RCLike.re ⟪(checkHam C + V) x, x⟫_ℂ ≤ ((Δ : ℝ) * n + ε * n) * ‖x‖ ^ 2 := by
  have h0 := ((app_b_check_bounds_proof Δ).1 mX mZ C hinc x).2
  have h1 := le_abs_self (RCLike.re ⟪V x, x⟫_ℂ)
  have h2 := h15_abs_re_inner_le V x
  have h3 := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖x‖)
  rw [_root_.add_apply, inner_add_left, map_add]
  linarith

end GibbsQubits

/-! ### Sizes -/

/-- For `0 < c` and `c'' < c`, eventually `e^{-c n} ≤ 1/2` and
`(n M / 2 + log 2) / e^{c n} ≤ e^{-c'' n}`. -/
theorem h15_eventually (c cpp M : ℝ) (hc : 0 < c) (hcpp : cpp < c) (hM : 0 ≤ M) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → Real.exp (-c * n) ≤ 1 / 2 ∧
      (n * M / 2 + Real.log 2) / Real.exp (c * n) ≤ Real.exp (-cpp * n) := by
  have hd : 0 < c - cpp := sub_pos.2 hcpp
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⌈Real.log 2 / c + M / (c - cpp) ^ 2⌉₊, fun n hn => ⟨?_, ?_⟩⟩
  · have hn' : Real.log 2 / c + M / (c - cpp) ^ 2 ≤ n := (Nat.ceil_le.1 hn)
    have h1 : Real.log 2 / c ≤ n := by
      have : 0 ≤ M / (c - cpp) ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ hc] at h1
    rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  · have hn' : Real.log 2 / c + M / (c - cpp) ^ 2 ≤ n := (Nat.ceil_le.1 hn)
    have h1 : M / (c - cpp) ^ 2 ≤ n := by
      have : 0 ≤ Real.log 2 / c := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdn : 0 ≤ (c - cpp) * n := mul_nonneg hd.le hn0
    have hq := Real.quadratic_le_exp_of_nonneg hdn
    have hM2 : n * M ≤ ((c - cpp) * n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hn0
      nlinarith
    have hlog1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos two_pos
      linarith
    have hnum : n * M / 2 + Real.log 2 ≤ Real.exp ((c - cpp) * n) := by
      nlinarith
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine hnum.trans (le_of_eq ?_)
    congr 1
    ring

/-! ### The theorem -/

theorem thm_1_3_iii_proof (Δ rstar : ℕ) (s d₀ β cpp : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hβ : 0 < β)
    (hcpp : cpp < cRate s d₀ rstar Δ) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → 1 ≤ C.k →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n), IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)) (Φ : ℝ → SuperOp (Qubits n) (Qubits n)),
        IsKMSDetailedBalance (gibbsState β (checkHam C + ∑ j, v j)) L Ld →
        (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        (∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ rstar Δ * n) →
          ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
            [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
            ContinuousLinearMap.adjoint W ∘L W = 1 →
            W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
            DiamondLe
              (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
                C.decChan E ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
              (Real.exp (-(cRate s d₀ rstar Δ) * n))) →
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hc : 0 < cRate s d₀ rstar Δ :=
    div_pos (h6_kappa_sizes_pos Δ rstar s d₀ hs hd₀) (by norm_num)
  have hM : 0 ≤ Real.log 2 + β * (Δ + 2 * (s * d₀ / 80 / 4)) :=
    add_nonneg (Real.log_pos one_lt_two).le (by positivity)
  obtain ⟨n₃, hn₃⟩ := h15_eventually _ cpp _ hc hcpp hM
  refine ⟨n₃, fun n hn mX mZ C E hinc hk κ _ v hV ε hε hεle L Ld Φ hKMS hΦ hint hgen hstore => ?_⟩
  obtain ⟨hhalf, hfinal⟩ := hn₃ n hn
  have := h15_qubits_nontrivial n
  set T := Real.exp (cRate s d₀ rstar Δ * n) with hTdef
  have hT : 0 < T := Real.exp_pos _
  have hlo := h15_form_lo C Δ hinc (∑ j, v j) ε hε
  have hhi := h15_form_hi C Δ hinc (∑ j, v j) ε hε
  have hHsa : IsSelfAdjoint (checkHam C + ∑ j, v j) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (qb_checkHam_selfAdjoint C) hV
  have hσ := h15_gibbs_isDensity _ hHsa hβ.le hlo hhi
  have hσlow := app_b_gibbs_lower_proof _ hHsa n (tq_finrank_le n) β _ _ hβ.le hlo hhi
  obtain ⟨ρ₀, hρ₀, hfar⟩ := h15_far_state C.codeProj (h15_codeProj_isStarProjection C)
    (h15_code_dim C hk) (h15_isChannel_decChan C E) (Φ T) (gibbsState β (checkHam C + ∑ j, v j))
    _ (hstore T hT.le le_rfl)
  have hsep : 1 / 2 ≤ traceNorm (Φ T ρ₀ - gibbsState β (checkHam C + ∑ j, v j)) := by
    linarith
  have hgap := thm_1_3_iii_gap_proof _ hσ _ hσlow L Ld hKMS Φ hint hgen (fun t ht => (hΦ t ht).2)
    ρ₀ hρ₀ T hT hsep
  refine hgap.trans (le_trans (div_le_div_of_nonneg_right ?_ hT.le) hfinal)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := mul_le_mul_of_nonneg_left hεle (mul_nonneg hβ.le hn0)
  nlinarith

end PassiveMemory
