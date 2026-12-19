-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.CSS
public import PassiveMemory.Defs.Lindblad
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Defs.Decoder
public import PassiveMemory.Defs.DecoderRef
public import PassiveMemory.Defs.Channels
public import PassiveMemory.Defs.DecoderChannel
public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Defs.CKG
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Algebra.Field.ZMod
public import PassiveMemory.Proofs.Css
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.Storage
public import PassiveMemory.Proofs.Unitary
public import PassiveMemory.Proofs.Threshold
public import PassiveMemory.Proofs.Transfer
public import PassiveMemory.Proofs.Windows
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.DecoderCommutator
public import PassiveMemory.Proofs.DecoderObs
public import PassiveMemory.Proofs.DecoderReference
public import PassiveMemory.Proofs.QubitReference
public import PassiveMemory.Proofs.Instantiation
public import PassiveMemory.Proofs.GibbsInvariance
public import PassiveMemory.Proofs.CodeDim
public import PassiveMemory.Proofs.PauliNoise
public import PassiveMemory.Proofs.StabBand
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.BarrierCommutator
public import PassiveMemory.Proofs.DecoderKraus
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.KmsGapQubits
public import PassiveMemory.Proofs.TransferDiamond
public import PassiveMemory.Proofs.ReductionLocal
public import PassiveMemory.Proofs.ReductionUnitary
public import PassiveMemory.Proofs.ReductionFiltered
public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.BarrierStorage
public import PassiveMemory.Proofs.BarrierFiltered
public import PassiveMemory.Proofs.BarrierUnitary
public import PassiveMemory.Proofs.PauliNoiseReach
public import PassiveMemory.Proofs.MainLocal
public import PassiveMemory.Proofs.MainFiltered
public import PassiveMemory.Proofs.MainSampler
public import PassiveMemory.Proofs.MainUnitary
public import PassiveMemory.Proofs.BarrierLevel
public import PassiveMemory.Proofs.BarrierSampler
public import PassiveMemory.Proofs.MixingLocal
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.MixingFiltered
public import PassiveMemory.Proofs.MixingSampler
public import PassiveMemory.Proofs.BarrierMixingSampler
public import PassiveMemory.Proofs.BarrierMixingFiltered
public import PassiveMemory.Proofs.CkgPlancherel
public import PassiveMemory.Proofs.CkgWindows
public import PassiveMemory.Proofs.CkgTail
public import PassiveMemory.Proofs.CkgMass
public import PassiveMemory.Proofs.CkgIntegrable
public import PassiveMemory.Proofs.CkgDissipative
public import PassiveMemory.Proofs.CkgCoherent
public import PassiveMemory.Proofs.CkgMain

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. Operators act on a
finite-dimensional complex Hilbert space `E`; the paper's `E` is `(ℂ²)^{⊗ n}`, and every operator
result below holds for every such space, with `dim E ≤ 2ⁿ` assumed where the paper uses `dim = 2ⁿ`.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- **Proposition 2.1**, counts: under (Q1)–(Q2), `d ≥ 2` and no zero rows,
`min(m_X, m_Z) ≥ R₀ n / w` and `m_X + m_Z ≤ Δ n`. -/
theorem prop_2_1_counts {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ : ℝ) (hw : 0 < w)
    (hrow : C.RowWtLe w) (hinc : C.IncidenceLe Δ) (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2)
    (hz : C.NoZeroRows) :
    R₀ * n / w ≤ mX ∧ R₀ * n / w ≤ mZ ∧ mX + mZ ≤ Δ * n :=
  prop_2_1_counts_proof C w Δ R₀ hw hrow hinc hk hd hz

/-- **Proposition 2.1**, soundness, general form: if `min(m_X, m_Z) ≥ c_m n` and both check matrices
satisfy the normalized soundness inequality with constant `ρ`, then (Q3) holds with `s = ρ c_m`. -/
theorem prop_2_1_sound {n mX mZ : ℕ} (C : CSSCode n mX mZ) (ρ cm : ℝ) (hρ : 0 < ρ) (hcm : 0 < cm)
    (hn : 0 < n) (hmX : cm * n ≤ mX) (hmZ : cm * n ≤ mZ) (hX : NormSound C.HX ρ)
    (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * cm) :=
  prop_2_1_sound_proof C ρ cm hρ hcm hn hmX hmZ hX hZ

/-- **Proposition 2.1**, soundness: under (Q1)–(Q2), `d ≥ 2`, no zero rows and the normalized
soundness inequality for both check matrices, (Q3) holds with `s = ρ R₀ / w`. -/
theorem prop_2_1_sound_rate {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ ρ : ℝ) (hw : 0 < w)
    (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hn : 0 < n) (hrow : C.RowWtLe w) (hinc : C.IncidenceLe Δ)
    (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2) (hz : C.NoZeroRows) (hX : NormSound C.HX ρ)
    (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * R₀ / w) :=
  prop_2_1_sound_rate_proof C w Δ R₀ ρ hw hR₀ hρ hn hrow hinc hk hd hz hX hZ

/-- **Lemma 2.3**, first assertion (bandwidth), on `n` qubits: if every qubit lies in at most `Δ`
checks of the CSS code, then every operator `T` supported on a set `S` of qubits has no matrix
elements between eigenspaces of the check Hamiltonian `H₀` whose energies differ by more than any
`B ≥ |S| Δ`: `T` and `T†` map `ran 1{H₀ ≤ t}` into `ran 1{H₀ ≤ t + B}` for every `t`. -/
theorem lemma_2_3_bandwidth {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (S : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) (B : ℝ)
    (hB : (S.card : ℝ) * Δ ≤ B) :
    HasBandwidth (checkHam C) T B ∧ HasBandwidth (checkHam C) (star T) B :=
  lemma_2_3_bandwidth_proof C Δ hinc S T hT B hB

/-- **Lemma 3.2** on `n` qubits, as printed: for the check Hamiltonian `H₀` of a CSS code with
combined qubit incidence at most `Δ`, a perturbation `V = Σ_j v_j` with each `v_j` supported on at
most `r` qubits, `V = V†`, `‖V‖ ≤ ε n`, `ε ≤ λ/4`, and `B = max(1, r Δ)`: for all `n ≥ 1` and
`b - a ≥ λ`, both overlaps `‖(I - P_b) Q_a‖` and `‖(I - Q_b) P_a‖` are at most `e^{-η n}`. -/
theorem lemma_3_2_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    {ι : Type*} [Fintype ι] (v : ι → Qubits n →L[ℂ] Qubits n) (S : ι → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (S j) ∧ (S j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (hn : 1 ≤ n) (lam ε : ℝ) (hlam : 0 < lam) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ lam / 4)
    (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - specProj (checkHam C) (b * n)) * specProj (checkHam C + ∑ j, v j) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) ∧
      ‖(1 - specProj (checkHam C + ∑ j, v j) (b * n)) * specProj (checkHam C) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) :=
  lemma_3_2_qubits_of C Δ r hinc v S hv hV hn lam ε hlam hVn hε a b hab (@lemma_3_2_proof (Qubits n) _ _ _ _)

/-- **Lemma 3.1** (rectangular Sylvester bound): if `A₁ ≥ u` and `A₂ ≤ v` are self-adjoint with
`u > v`, then `A₁ X - X A₂ = Y` has exactly one solution `X`, and `‖X‖ ≤ ‖Y‖ / (u - v)`. -/
theorem lemma_3_1 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [CompleteSpace F]
    (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F) (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) (u v : ℝ)
    (huv : v < u) (hu : ∀ x : E, u * ‖x‖ ^ 2 ≤ RCLike.re ⟪A₁ x, x⟫_ℂ)
    (hv : ∀ y : F, RCLike.re ⟪A₂ y, y⟫_ℂ ≤ v * ‖y‖ ^ 2) (Y : F →L[ℂ] E) :
    (∃! X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y) ∧
      ∀ X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y → ‖X‖ ≤ ‖Y‖ / (u - v) :=
  lemma_3_1_proof A₁ A₂ h₁ h₂ u v huv hu hv Y

/-- **Lemma 3.2** (spectral-window comparison): let `H₀`, `V` be self-adjoint, `V` of `H₀`-bandwidth
`B > 0`, `‖V‖ ≤ ε n` with `ε ≤ λ / 4`. Then for all `n ≥ 1` and `b - a ≥ λ`, both overlaps
`‖(I - P_b) Q_a‖` and `‖(I - Q_b) P_a‖` are at most `e^{-η n}`, `η = λ log 2 / (2B)`, where
`P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H₀ + V ≤ a n}`. -/
theorem lemma_3_2 (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - specProj H₀ (b * n)) * specProj (H₀ + V) (a * n)‖ ≤ Real.exp (-(eta lam B) * n) ∧
      ‖(1 - specProj (H₀ + V) (b * n)) * specProj H₀ (a * n)‖ ≤ Real.exp (-(eta lam B) * n) :=
  lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab

/-- **Lemma 3.2**, last sentence: the estimate is unchanged upon tensoring with `I_R` for any
reference space `R`: both overlaps of the operators `P ⊗ I_R`, `Q ⊗ I_R` are at most `e^{-η n}`. -/
theorem lemma_3_2_reference (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - (specProj H₀ (b * n)).rTensor R) * (specProj (H₀ + V) (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) ∧
    ‖(1 - (specProj (H₀ + V) (b * n)).rTensor R) * (specProj H₀ (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) :=
  lemma_3_2_reference_proof R H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab

/-- **Proposition 4.1** (time-uniform energy confinement), for the physical state: let `Φ` be a
positive, trace-preserving linear map fixing the Gibbs state `σ_β(H₀ + V)` with `β ≥ 2 log 2 / λ`,
and `ρ₀` a density operator supported in `ran P_{λ/2}`. Under the hypotheses of Lemma 3.2 and
`dim E ≤ 2ⁿ`, with `Q = Q_{5λ/2}`, the number `Tr((I - Q) Φ(ρ₀))` is real and
`Tr((I - Q) Φ(ρ₀)) ≤ 2 e^{-η n} + e^{(log 2 - β λ) n} ≤ 3 e^{-κ₀ n}`. -/
theorem prop_4_1 (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β) (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ A : E →L[ℂ] E, A.IsPositive → (Φ A).IsPositive)
    (hΦtr : ∀ A : E →L[ℂ] E, tr (Φ A) = tr A)
    (hΦgibbs : Φ (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V)) (ρ₀ : E →L[ℂ] E)
    (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀) :
    (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).im = 0 ∧
      (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).re ≤
        2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ∧
      2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ≤
        3 * Real.exp (-(kappa0 lam B) * n) :=
  prop_4_1_of_window H₀ V hH₀ hV n hn B lam ε β hlam hdim hβ Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (lam / 2) (3 * lam / 2)
      (by linarith)).2

/-- **Lemma 4.2**, the decoded-observable estimate behind (4.2): let `ρ_t` (`t ≥ 0`) be density
operators with `Tr(D ρ_t) - Tr(D ρ_0) = ∫₀ᵗ Tr(M_s ρ_s) ds` (an absolutely continuous evolution with
`d/dt Tr(D ρ_t) = Tr(M_t ρ_t)`), confined as in Proposition 4.1 (`Tr((I - Q) ρ_t) ≤ 3 e^{-κ₀ n}`),
with `‖M_t‖ ≤ p` and `‖M_t Q‖ ≤ p e^{-κ₀ n / 2}` for almost every `t ≥ 0`. If
`(1 + √3) p ≤ e^{κ₀ n / 4}`, then `|Tr(D (ρ_t - ρ_0))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
`c = κ₀ / 8`. -/
theorem lemma_4_2_observable (Q D : E →L[ℂ] E) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (ρ M : ℝ → E →L[ℂ] E) (n : ℕ) (κ₀ p : ℝ) (hκ₀ : 0 < κ₀) (hp : 0 < p)
    (hρ : ∀ t, 0 ≤ t → IsDensity (ρ t))
    (hconf : ∀ t, 0 ≤ t → (tr ((1 - Q) * ρ t)).re ≤ 3 * Real.exp (-κ₀ * n))
    (hM : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      ‖M t‖ ≤ p ∧ ‖M t * Q‖ ≤ p * Real.exp (-κ₀ * n / 2))
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (M s * ρ s)) MeasureTheory.volume 0 t)
    (hFTC : ∀ t, 0 ≤ t → tr (D * ρ t) - tr (D * ρ 0) = ∫ s in (0 : ℝ)..t, tr (M s * ρ s))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (κ₀ * n / 4)) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht : t ≤ Real.exp (κ₀ / 8 * n)) :
    ‖tr (D * (ρ t - ρ 0))‖ ≤ Real.exp (-(κ₀ / 8) * n) :=
  lemma_4_2_observable_proof Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht

/-- **Theorem 1.1**, the storage estimate in abstract operator form (no reference system). Let `H₀`,
`V` be as in Lemma 3.2 with `dim E ≤ 2ⁿ`, `β ≥ 2 log 2 / λ`, and let `D` be any operator with
`‖D‖ ≤ 1`, `[H₀, D] = 0` and `[D, T] P_h = 0` (`h = 16 λ`) for `T = V` and for every local operator
`T_μ(s)` of a local Lindblad generator `L_s(ρ) = -i γ(s) [H, ρ] + Σ_μ T_μ(s) ρ S_μ(s)†` that
annihilates traces (`Σ_μ S_μ† T_μ = 0`) and has polynomial rate (`|γ(s)| ≤ K₀ n^{α₀}`,
`Σ_μ ‖T_μ(s)‖ ‖S_μ(s)‖ ≤ K₀ n^{α₀}` for a.e. `s ≥ 0`). Let `Φ_t` (`t ≥ 0`) be positive,
trace-preserving maps fixing the Gibbs state of `H = H₀ + V`, and `ρ₀` a density operator supported
in `ran P_{λ/2}` whose evolution `ρ_t = Φ_t(ρ₀)` obeys the master equation for `D`:
`Tr(D ρ_t) - Tr(D ρ₀) = ∫₀ᵗ Tr(D L_s(ρ_s)) ds`. If `(1 + √3) p ≤ e^{κ₀ n / 4}` with
`p = 2 K₀ n^{α₀} (1 + (λ/4) n)`, then `|Tr(D (ρ_t - ρ₀))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`,
`c = κ₀ / 8`. (In the paper `D` is the Heisenberg-picture decoded observable, whose properties are
Lemma 2.3.) -/
theorem thm_1_1_abstract (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (hDT : ∀ s μ, (D * T s μ - T s μ * D) * specProj H₀ (16 * lam * n) = 0)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, A.IsPositive → (Φ t A).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, tr (Φ t A) = tr A)
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (D * Φ t ρ₀) - tr (D * ρ₀) =
      ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    ‖tr (D * (Φ t ρ₀ - ρ₀))‖ ≤ Real.exp (-(kappa0 lam B / 8) * n) :=
  thm_1_1_abstract_of H₀ V D hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ hD hDH₀
    hDV γ T S hDT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (5 * lam / 2) (16 * lam)
      (by linarith)).1
    (fun s hs => (prop_4_1 H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ (Φ s) (hΦpos s hs)
        (hΦtr s hs) (hΦgibbs s hs) ρ₀ hρ₀ hsupp).2.1.trans
      (prop_4_1 H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ (Φ s) (hΦpos s hs)
        (hΦtr s hs) (hΦgibbs s hs) ρ₀ hρ₀ hsupp).2.2)
    (fun Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht =>
      lemma_4_2_observable Q D hQ hQQ ρ M n κ₀ p hκ₀ hp hρ hconf hM hint hFTC hsize t ht₀ ht)
    t ht₀ ht

/-- **Theorem 1.2(c)**, zero-temperature closed-system storage in abstract operator form (no reference
system). Let `H₀`, `V` be as in Lemma 3.2 and `D` any operator with `‖D‖ ≤ 1`, `[H₀, D] = 0` and
`[D, V] P_h = 0` (`h = 16 λ`). For every density operator `ρ₀` supported in `ran P_{λ/2}` and every
`|t| ≤ e^{η n / 2}`, the unitary evolution `ρ_t = e^{-itH} ρ₀ e^{itH}` (`H = H₀ + V`) obeys
`|Tr(D (ρ_t - ρ₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`. (In the paper `D` is the decoded observable, whose
properties are Lemma 2.3.) -/
theorem thm_1_2_c_abstract (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0) (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    ‖tr (D * (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (H₀ + V)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2)) :=
  thm_1_2_c_abstract_of H₀ V D hH₀ hV n hn B lam ε hB hlam hVn hε hband hD hDH₀ hDV ρ₀ hρ₀ hsupp t ht
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (lam / 2) (3 * lam / 2) (by linarith)).2
    (lemma_3_2 H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (3 * lam / 2) (16 * lam)
      (by linarith)).1

/-- **Lemma 5.1(a)** (windows for evolved local operators), abstract form: let `H₀`, `V` be as in
Lemma 3.2 with `B ≤ λ n` (which follows from the paper's `n ≥ n_loc`), and `S` with `‖S‖ ≤ 1` of `H₀`-bandwidth `B`
(as for an operator on at most `r_*` qubits, Lemma 2.3). Then for every real `t` and `j ≥ 0`,
`‖(I - Q_{(j+3)λ}) S(t) Q_{jλ}‖ ≤ 2 e^{-η n}`, where `S(t) = e^{itH} S e^{-itH}`, `H = H₀ + V`. -/
theorem lemma_5_1_a (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (t j : ℝ) (hj : 0 ≤ j) :
    ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * heis (H₀ + V) S t *
        specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_a_proof H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS t j hj

/-- **Lemma 5.1(b)**, abstract form: under the hypotheses of Lemma 5.1(a), for any `D` with
`‖D‖ ≤ 1`, `[H₀, D] = 0`, `[D, V] P_h = 0` and `[D, S] P_h = 0` (`h = 16 λ`), every real `t` and
`0 ≤ j ≤ 12`: `‖[D, S(t)] Q_{jλ}‖ ≤ (6 + 4 ε n |t|) e^{-η n}`. -/
theorem lemma_5_1_b (H₀ V S D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS : (D * S - S * D) * specProj H₀ (16 * lam * n) = 0) (t j : ℝ) (hj₀ : 0 ≤ j)
    (hj : j ≤ 12) :
    ‖(D * heis (H₀ + V) S t - heis (H₀ + V) S t * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_b_proof H₀ V S D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS hD hDH₀ hDV hDS t j hj₀ hj

/-- **Lemma 5.1(c)**, abstract form: if `S₁`, `S₂` both satisfy the hypotheses on `S` of
Lemma 5.1(b), then for all real `t₁, t₂` and `0 ≤ j ≤ 9`:
`‖[D, S₁(t₁) S₂(t₂)] Q_{jλ}‖ ≤ (16 + 4 ε n (|t₁| + |t₂|)) e^{-η n}`. -/
theorem lemma_5_1_c (H₀ V S₁ S₂ D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hS₁band : HasBandwidth H₀ S₁ B) (hS₁ : ‖S₁‖ ≤ 1) (hS₂band : HasBandwidth H₀ S₂ B)
    (hS₂ : ‖S₂‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₁ : (D * S₁ - S₁ * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₂ : (D * S₂ - S₂ * D) * specProj H₀ (16 * lam * n) = 0) (t₁ t₂ j : ℝ) (hj₀ : 0 ≤ j)
    (hj : j ≤ 9) :
    ‖(D * (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) -
          (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) :=
  lemma_5_1_c_proof H₀ V S₁ S₂ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hS₁band hS₁ hS₂band hS₂ hD hDH₀ hDV hDS₁ hDS₂ t₁ t₂ j hj₀ hj

/-- **Section 2.2**, existence of the representatives: every CSS code has a choice of minimum-weight
Pauli representatives of its feasible syndromes, with the identity for the zero syndrome. -/
theorem sec_2_2_reps_exist {n mX mZ : ℕ} (C : CSSCode n mX mZ) : Nonempty C.MinWeightReps :=
  dec_reps_exist C

/-- **Section 2.2**, the decoded observable: for an operator `A` on the code space with `‖A‖ ≤ 1`,
the decoded observable `D = Σ_j E_j A E_j†` satisfies `‖D‖ ≤ 1` and `[H₀, D] = 0`. -/
theorem sec_2_2_decoded_obs {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObs E A‖ ≤ 1 ∧ C.decObs E A * checkHam C = checkHam C * C.decObs E A :=
  sec_2_2_decoded_obs_proof C E A hA hA₁

/-- **Lemma 2.3**, second assertion (exact local commutator), on `n` qubits: assume (Q1) with
incidence `Δ`, (Q3) with constant `s > 0`, distance at least `d₀ n` with `d₀ > 0`, and
`n > 10 (r Δ / s + r) / d₀` (which follows from the paper's `n ≥ n_loc`). Then for every operator `A` on the code space
and every operator `T` supported on at most `r` qubits, `[D, T] P_h = 0`, where `D` is the decoded
observable of `A` and `P_h = 1{H₀ ≤ h n}` with `h = s d₀ / 5`. -/
theorem lemma_2_3_commutator {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (S : Finset (Fin n))
    (hS : S.card ≤ r) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObs E A * T - T * C.decObs E A) * specProj (checkHam C) (s * d₀ / 5 * n) = 0 :=
  lemma_2_3_commutator_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA S hS T hT

/-- **Theorem 1.1** on `n` qubits, for one decoded observable and no reference system: a CSS code
with (Q1) (incidence `Δ`), (Q3) (constant `s`) and distance at least `d₀ n`; `λ = s d₀ / 80`,
`B = max(1, r Δ)`, `n > 10 (r Δ / s + r) / d₀` and `B ≤ λ n` (both follow from the paper's `n ≥ n_loc`); a perturbation
`V = Σ_j v_j = V†` with each `v_j` on at most `r` qubits, `‖V‖ ≤ ε n`, `ε ≤ λ/4`; `β ≥ 2 log 2 / λ`;
a local generator `L_s(ρ) = -i γ(s) [H, ρ] + Σ_μ T_μ(s) ρ S_μ(s)†` (`H = H₀ + V`) with every `T_μ(s)`
on at most `r` qubits, `Σ_μ S_μ† T_μ = 0` and polynomial rates; positive trace-preserving evolution
maps `Φ_t` fixing the Gibbs state; a density operator `ρ₀` supported in `ran P_{λ/2}` whose evolution
obeys the master equation for `D` in integrated form. Then for the decoded observable `D` of any
operator `A` on the code space with `‖A‖ ≤ 1`: `|Tr(D(Φ_t(ρ₀) - ρ₀))| ≤ e^{-c n}` for
`0 ≤ t ≤ e^{c n}`, `c = κ₀ / 8`, whenever `(1 + √3) · 2 K₀ n^{α₀} (1 + (λ/4) n) ≤ e^{κ₀ n / 4}`. -/
theorem thm_1_1_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (C.decObs E A *
      lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (C.decObs E A * Φ t ρ₀) - tr (C.decObs E A * ρ₀) =
      ∫ u in (0 : ℝ)..t, tr (C.decObs E A *
        lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n)) :
    ‖tr (C.decObs E A * (Φ t ρ₀ - ρ₀))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) :=
  thm_1_1_qubits_of C E Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ A hA
    hA₁ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs ρ₀ hρ₀ hsupp hint hmaster hsize t ht₀ ht
    (@sec_2_2_decoded_obs n mX mZ) (@lemma_2_3_commutator n mX mZ) (@thm_1_1_abstract (Qubits n) _ _ _ _)

/-- **Theorem 1.2(c)** on `n` qubits, for one decoded observable and no reference system: under the
code, perturbation and size hypotheses of `thm_1_1_qubits` (without `B ≤ λ n`), for every operator
`A` on the code space with `‖A‖ ≤ 1`, every density operator `ρ₀` supported in `ran P_{λ/2}` and
every `|t| ≤ e^{η n / 2}`: `|Tr(D (e^{-itH} ρ₀ e^{itH} - ρ₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`. -/
theorem thm_1_2_c_qubits {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    ‖tr (C.decObs E A * (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :=
  thm_1_2_c_qubits_of C E Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε A hA hA₁ ρ₀ hρ₀ hsupp t
    ht (@sec_2_2_decoded_obs n mX mZ) (@lemma_2_3_commutator n mX mZ)
    (@thm_1_2_c_abstract (Qubits n) _ _ _ _)

/-- **Section 2.2** with a reference system `R`: for an operator `A` on `Qubits n ⊗ R` supported on
`(code space) ⊗ R` with `‖A‖ ≤ 1`, the decoded observable `D = (𝒟† ⊗ id_R)(A)` satisfies `‖D‖ ≤ 1`
and `[H₀ ⊗ I, D] = 0`. -/
theorem sec_2_2_decoded_obs_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObsRef E R A‖ ≤ 1 ∧
      C.decObsRef E R A * (checkHam C).rTensor R = (checkHam C).rTensor R * C.decObsRef E R A :=
  sec_2_2_decoded_obs_ref_proof C E R A hA hA₁

/-- **Lemma 2.3**, second assertion, with a reference system `R`: under the hypotheses of
`lemma_2_3_commutator`, for every operator `A` on `(code space) ⊗ R` and every `T` supported on at
most `r` qubits, `[D, T ⊗ I] (P_h ⊗ I) = 0` for the decoded observable `D = (𝒟† ⊗ id_R)(A)`. -/
theorem lemma_2_3_commutator_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (Δ r : ℕ) (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hsound : C.Sound s) (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (S : Finset (Fin n)) (hS : S.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObsRef E R A * T.rTensor R - T.rTensor R * C.decObsRef E R A) *
      (specProj (checkHam C) (s * d₀ / 5 * n)).rTensor R = 0 :=
  lemma_2_3_commutator_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn R A hA S hS T hT

/-- **Theorem 1.1** on `n` qubits with a reference system `R`, for every decoded test: under the
hypotheses of `thm_1_1_qubits`, let `ω_t` (`t ≥ 0`) be density operators on `Qubits n ⊗ R` whose
physical marginals `ρ̄_t` (`Tr((X ⊗ I) ω_t) = Tr(X ρ̄_t)` for all `X`) evolve as `ρ̄_t = Φ_t(ρ̄_0)`, with
`ρ̄_0` supported in `ran P_{λ/2}`, and whose evolution obeys the master equation for `D` with the
generator `L_s ⊗ id_R` in integrated form. Then for every operator `A` on `(code space) ⊗ R` with
`‖A‖ ≤ 1` and `D = (𝒟† ⊗ id_R)(A)`: `|Tr(D(ω_t - ω_0))| ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`. -/
theorem thm_1_1_qubits_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (ρbar : ℝ → Qubits n →L[ℂ] Qubits n) (hρbar : IsDensity (ρbar 0))
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρbar 0 *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρbar 0)
    (hevol : ∀ t, 0 ≤ t → ρbar t = Φ t (ρbar 0))
    (ω : ℝ → (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hω : ∀ t, 0 ≤ t → IsDensity (ω t))
    (hmarg : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (X.rTensor R * ω t) = tr (X * ρbar t))
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (C.decObsRef E R A *
      lindbladLocal (γ u) ((checkHam C + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
        (fun μ => (S u μ).rTensor R) (ω u))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (C.decObsRef E R A * ω t) - tr (C.decObsRef E R A * ω 0) =
      ∫ u in (0 : ℝ)..t, tr (C.decObsRef E R A *
        lindbladLocal (γ u) ((checkHam C + ∑ j, v j).rTensor R) (fun μ => (T u μ).rTensor R)
          (fun μ => (S u μ).rTensor R) (ω u)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n)) :
    ‖tr (C.decObsRef E R A * (ω t - ω 0))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) :=
  thm_1_1_qubits_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn hBn v Sv hv hV ε β K₀ α₀ hK₀ hVn hε hβ γ T S ST hT htrace hrate Φ hΦpos hΦtr hΦgibbs R ρbar hρbar hsupp hevol ω hω hmarg A hA hA₁ hint hmaster hsize t ht₀ ht

/-- **Theorem 1.2(c)** on `n` qubits with a reference system `R`, for every decoded test: under the
code and perturbation hypotheses of `thm_1_2_c_qubits`, for every density operator `ω₀` on
`Qubits n ⊗ R` supported in `ran(P_{λ/2} ⊗ I)`, every operator `A` on `(code space) ⊗ R` with
`‖A‖ ≤ 1` and every `|t| ≤ e^{η n / 2}`:
`|Tr(D ((e^{-itH} ⊗ I) ω₀ (e^{itH} ⊗ I) - ω₀))| ≤ (4 + 2 ε n) e^{-η n / 2}`, `D = (𝒟† ⊗ id_R)(A)`. -/
theorem thm_1_2_c_qubits_ref {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1)
    (ω₀ : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj (checkHam C) (s * d₀ / 80 / 2 * n)).rTensor R * ω₀ *
      (specProj (checkHam C) (s * d₀ / 80 / 2 * n)).rTensor R = ω₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    ‖tr (C.decObsRef E R A *
        ((NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j))).rTensor R * ω₀ *
          (NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j))).rTensor R - ω₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) :=
  thm_1_2_c_qubits_ref_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε R A hA hA₁ ω₀ hω₀ hsupp t ht

/-- **Theorem 1.1**, the threshold `n₀`: for constants `K₀, κ₀, ε₀ > 0` and any `α₀`, the size condition
`(1 + √3) · 2 K₀ n^{α₀} (1 + ε₀ n) ≤ e^{κ₀ n / 4}` of Lemma 4.2 holds for all sufficiently large `n`. -/
theorem thm_1_1_n0 (K₀ α₀ κ₀ ε₀ : ℝ) (hK₀ : 0 < K₀) (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + ε₀ * n)) ≤ Real.exp (κ₀ * n / 4) :=
  thm_1_1_n0_proof K₀ α₀ κ₀ ε₀ hK₀ hκ₀ hε₀

/-! ## Channels, diamond-norm storage and the main theorems -/

/-- **Section 2.2**, the dimension of the code space: the code space of a CSS code has dimension
`2^k`, `k = n - rank H_X - rank H_Z`. -/
theorem sec_2_2_code_dim {n mX mZ : ℕ} (C : CSSCode n mX mZ) :
    Module.finrank ℂ (LinearMap.range (C.codeProj : Qubits n →ₗ[ℂ] Qubits n)) = 2 ^ C.k :=
  sec_2_2_code_dim_proof C

/-- **Definition 2.2**, the minimum-weight decoder is a channel: `𝒟` is completely positive and
trace-preserving, its outputs live on the code space, it fixes every operator on the code space
(`𝒟 ∘ ℰ_enc = id`), and its Heisenberg picture is `𝒟†(A) = Σ_j E_j Π A Π E_j†`. -/
theorem def_2_2_decoder_channel {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) :
    IsChannel (C.decChan E) ∧ IsTraceDual (C.decChan E) (C.decChanDual E) ∧
      (∀ τ : Qubits n →L[ℂ] Qubits n, C.codeProj * C.decChan E τ * C.codeProj = C.decChan E τ) ∧
      ∀ τ : Qubits n →L[ℂ] Qubits n, C.codeProj * τ * C.codeProj = τ → C.decChan E τ = τ :=
  def_2_2_decoder_channel_proof C E

/-- **Lemma 4.2**, the Hermitianization step: if a superoperator `Ψ` preserves adjoints and
`‖(Ψ ⊗ id_R)(ω)‖₁ ≤ δ` for every finite-dimensional reference space `R` and every density operator
`ω` on `E ⊗ R`, then `‖Ψ‖_◇ ≤ δ`. -/
theorem lemma_4_2_hermitianization {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (Ψ : SuperOp E F)
    (hΨ : ∀ X : E →L[ℂ] E, Ψ (star X) = star (Ψ X)) (δ : ℝ)
    (hstates : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (ω : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), IsDensity ω → traceNorm (ampl Ψ R ω) ≤ δ) :
    DiamondLe Ψ δ :=
  lemma_4_2_hermitianization_proof Ψ hΨ δ hstates

/-- **Section 4.2**, Gibbs invariance from stationarity: if `Φ_t` solves the master equation
`Φ_t(X) - X = ∫₀ᵗ L_s(Φ_s(X)) ds` with an essentially bounded generator and `L_s(σ) = 0` for almost
every `s ≥ 0`, then `Φ_t(σ) = σ` for all `t ≥ 0`. -/
theorem sec_4_2_gibbs_invariance (σ : E →L[ℂ] E) (L Φ : ℝ → SuperOp E E) (Kb : ℝ)
    (hbound : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ∀ X : E →L[ℂ] E, ‖L s X‖ ≤ Kb * ‖X‖)
    (hstat : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → L s σ = 0)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (t : ℝ) (ht : 0 ≤ t) : Φ t σ = σ :=
  sec_4_2_gibbs_invariance_proof σ L Φ Kb hbound hstat hint hgen t ht

/-- **Lemma 4.2**, equation (4.2), for decoded states. Let `H₀`, `V` be as in Lemma 3.2 with
`dim E ≤ 2ⁿ` and `β ≥ 2 log 2 / λ`; let `Φ_t` (`t ≥ 0`) be channels fixing the Gibbs state of
`H = H₀ + V` and solving the master equation `Φ_t(X) - X = ∫₀ᵗ L_s(Φ_s(X)) ds` with adjoint
generators `L_s†`; let `𝒟` be a channel with Heisenberg picture `𝒟†` such that, for every
finite-dimensional reference space `R` and every contraction `A`, the operator
`M_s = (L_s† ⊗ id_R)(D)`, `D = (𝒟† ⊗ id_R)(A)`, satisfies `‖M_s‖ ≤ p` and
`‖M_s Q‖ ≤ p e^{-κ₀ n / 2}` (`Q = Q_{5λ/2}`) for almost every `s ≥ 0`. If
`(1 + √3) p ≤ e^{κ₀ n / 4}`, then for every joint density operator `ω₀` supported in
`ran(P_{λ/2} ⊗ I_R)` and every `0 ≤ t ≤ e^{c n}`, `c = κ₀ / 8`:
`‖(𝒟 ⊗ id_R)(ω_t - ω₀)‖₁ ≤ e^{-c n}`, where `ω_t = (Φ_t ⊗ id_R)(ω₀)`. -/
theorem lemma_4_2_states {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β p : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hp : 0 < p) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hM : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 → ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        ‖ampl (Ld s) R (ampl Decd R A)‖ ≤ p ∧
        ‖ampl (Ld s) R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          p * Real.exp (-(kappa0 lam B) * n / 2))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (kappa0 lam B * n / 4))
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (ω₀ : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj H₀ (lam / 2 * n)).rTensor R * ω₀ * (specProj H₀ (lam / 2 * n)).rTensor R = ω₀)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    traceNorm (ampl Dec R (ampl (Φ t) R ω₀ - ω₀)) ≤ Real.exp (-(kappa0 lam B / 8) * n) :=
  lemma_4_2_states_proof H₀ V hH₀ hV n hn B lam ε β p hB hlam hp hVn hε hband hdim hβ Φ L Ld hΦ
    hΦgibbs hdual hint hgen Dec Decd hDec hDecd hM hsize R ω₀ hω₀ hsupp t ht₀ ht

/-- **Lemma 4.2**, equation (4.3), transfer to diamond-norm storage: under the hypotheses of
`lemma_4_2_states`, for every preparation channel `ℱ` whose outputs are supported in `ran P_{λ/2}` and
every `0 ≤ t ≤ e^{c n}`: `‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ e^{-c n}`, `c = κ₀ / 8`. -/
theorem lemma_4_2_diamond {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β p : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hp : 0 < p) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hM : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 → ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        ‖ampl (Ld s) R (ampl Decd R A)‖ ≤ p ∧
        ‖ampl (Ld s) R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          p * Real.exp (-(kappa0 lam B) * n / 2))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  lemma_4_2_diamond_proof H₀ V hH₀ hV n hn B lam ε β p hB hlam hp hVn hε hband hdim hβ Φ L Ld hΦ
    hΦgibbs hdual hint hgen Dec Decd hDec hDecd hM hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- **Proposition 5.2** (abstract filtered class), the two bounds: let `H₀`, `V` be as in Lemma 3.2
with `B ≤ λ n`, let `𝒮` be a set of contractions of `H₀`-bandwidth `B`, and let the adjoint generator
`L†` annihilate the identity and lie in the Heisenberg-filtered class over `𝒮` with first-moment mass
at most `𝖬`. For a reference space `R` and an operator `D` on `E ⊗ R` with `‖D‖ ≤ 1`,
`[H₀ ⊗ I, D] = 0`, `[D, V ⊗ I] (P_h ⊗ I) = 0` and `[D, S ⊗ I] (P_h ⊗ I) = 0` for all `S ∈ 𝒮`
(`h = 16 λ`), the operator `M = (L† ⊗ id_R)(D)` satisfies
`‖M‖ ≤ 2 𝖬` and `‖M Q_{5λ/2}‖ ≤ (16 + 8 ε n) 𝖬 e^{-η n}`. -/
theorem prop_5_2 (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (𝒮 : Set (E →L[ℂ] E)) (Ld : SuperOp E E) (mass : ℝ) (hLd1 : Ld 1 = 0)
    (hclass : InFilteredClass (H₀ + V) 𝒮 Ld mass)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B ∧
      (D * S.rTensor R - S.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0) :
    ‖ampl Ld R D‖ ≤ 2 * mass ∧
      ‖ampl Ld R D * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
        (16 + 8 * ε * n) * mass * Real.exp (-(eta lam B) * n) :=
  prop_5_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband 𝒮 Ld mass hLd1 hclass R D hD hDH₀ hDV
    h𝒮

/-- **Section 7**, the reduction to (P1)–(P3), local Markovian storage: Theorem 1.1 for any decoder
with properties (P2)–(P3). Let `H₀`, `V`
be as in Lemma 3.2 with `dim E ≤ 2ⁿ`, `β ≥ 2 log 2 / λ`; let `Φ_t` be channels solving the master
equation of a local Lindblad generator `L_s(ρ) = -i γ(s) [H, ρ] + Σ_μ T_μ(s) ρ S_μ(s)†` that
annihilates traces, has polynomial rate and satisfies `L_s(σ_β) = 0` for almost every `s ≥ 0`. Let `𝒟`
be a channel whose Heisenberg picture `D = (𝒟† ⊗ id_R)(A)` satisfies, for every reference space `R` and
contraction `A`: `‖D‖ ≤ 1`, `[H₀ ⊗ I, D] = 0` (P2), and `[D, T ⊗ I] (P_h ⊗ I) = 0` for `T = V` and
every `T_μ(s)` (P3, `h = 16 λ`). If `(1 + √3) · 2 K₀ n^{α₀} (1 + (λ/4) n) ≤ e^{κ₀ n / 4}`, then for
every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}` and every `0 ≤ t ≤ e^{c n}`:
`‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ e^{-c n}`, `c = κ₀ / 8`. (Theorem 1.1 is the case of the minimum-weight
decoder of a CSS code; Theorem 1.4 applies this to the reachability decoder.) -/
theorem sec_7_reduction_local {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * (n : ℝ) ^ α₀)
    (hstat : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      lindbladLocal (γ s) (H₀ + V) (T s) (S s) (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s => lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ s in (0 : ℝ)..t, lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ s μ, (ampl Decd R A * (T s μ).rTensor R - (T s μ).rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_local_proof H₀ V hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ γ T
    S htrace hrate hstat Φ hΦ hint hgen Dec Decd hDec hDecd hP hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- **Section 7**, the reduction to (P1)–(P3), Heisenberg-filtered storage: Theorem 1.2(a) for any
decoder with properties (P2)–(P3). Let `H₀`, `V` be as in Lemma 3.2 with `B ≤ λ n`, `dim E ≤ 2ⁿ`, `β ≥ 2 log 2 / λ`; let `Φ_t`
be channels fixing the Gibbs state and solving the master equation of generators `L_s` whose adjoints
`L_s†` annihilate the identity and lie, for almost every `s ≥ 0`, in the Heisenberg-filtered class of
Proposition 5.2 over a set `𝒮` of contractions of `H₀`-bandwidth `B`, with first-moment mass at most
`K₀ n^{α₀}`. Let `𝒟` be a channel with (P2) and with (P3) for `V` and every `S ∈ 𝒮`. If
`(1 + √3) (16 + 8 (λ/4) n) K₀ n^{α₀} ≤ e^{κ₀ n / 4}`, then for every preparation channel `ℱ` with
outputs supported in `ran P_{λ/2}` and every `0 ≤ t ≤ e^{c n}`:
`‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ e^{-c n}`. -/
theorem sec_7_reduction_filtered {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4)
    (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (𝒮 : Set (E →L[ℂ] E)) (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B)
    (hclass : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      Ld s 1 = 0 ∧ InFilteredClass (H₀ + V) 𝒮 (Ld s) (K₀ * (n : ℝ) ^ α₀))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ S ∈ 𝒮, (ampl Decd R A * S.rTensor R - S.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * ((16 + 8 * (lam / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_filtered_proof H₀ V hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hBn hK₀ hVn hε hband hdim hβ
    Φ L Ld hΦ hΦgibbs hdual hint hgen 𝒮 h𝒮 hclass Dec Decd hDec hDecd hP hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- **Section 7**, the reduction to (P1)–(P3), storage under a Gibbs sampler with the bounds of
Propositions 5.5 and 5.6 (the deduction of Theorem 1.2(b)), for any decoder with property (P2). Let `H₀`, `V` be as in Lemma 3.2 with
`dim E ≤ 2ⁿ`, `β ≥ 2 log 2 / λ`. Let `Φ_t` be channels solving the master equation of a
time-independent generator `L` with `L(σ_β) = 0`, whose adjoint is
`L†(X) = κ (i [B_γ, X] + Φ_γ†(X))`, `0 ≤ κ`. Assume, for every reference space `R` and contraction
`A`, with `D = (𝒟† ⊗ id_R)(A)`: `‖D‖ ≤ 1`; `‖B_γ‖ ≤ b`; `‖(Φ_γ† ⊗ id_R)(D)‖ ≤ 2` and
`‖(Φ_γ† ⊗ id_R)(D) Q‖ ≤ a₅ e^{-η n / 2}` (the form of Proposition 5.5); and
`‖[D, B_γ ⊗ I] Q‖ ≤ a₆ e^{-η n}` (the form of Proposition 5.6), `Q = Q_{5λ/2}`. If
`(1 + √3) κ (2 + 2 b + a₅ + a₆) ≤ e^{κ₀ n / 4}`, then for every preparation channel `ℱ` with outputs
supported in `ran P_{λ/2}` and every `0 ≤ t ≤ e^{c n}`: `‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ e^{-c n}`. -/
theorem sec_7_reduction_sampler {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (L Ld Φd : SuperOp E E) (Bγ : E →L[ℂ] E) (κc b a₅ a₆ : ℝ) (hκc : 0 < κc) (hb : 0 ≤ b)
    (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆)
    (hdual : IsTraceDual L Ld)
    (hLd : ∀ X : E →L[ℂ] E, Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X))
    (hstat : L (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hBγ : ‖Bγ‖ ≤ b)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧
        ‖ampl Φd R (ampl Decd R A)‖ ≤ 2 ∧
        ‖ampl Φd R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          a₅ * Real.exp (-(eta lam B) * n / 2) ∧
        ‖(ampl Decd R A * Bγ.rTensor R - Bγ.rTensor R * ampl Decd R A) *
            (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ a₆ * Real.exp (-(eta lam B) * n))
    (hsize : (1 + Real.sqrt 3) * (κc * (2 + 2 * b + a₅ + a₆)) ≤ Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_sampler_proof H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ L Ld Φd Bγ
    κc b a₅ a₆ hκc hb ha₅ ha₆ hdual hLd hstat Φ hΦ hint hgen Dec Decd hDec hDecd hBγ hP hsize K 𝓕 h𝓕
    hsupp t ht₀ ht

/-- **Section 7**, the reduction to (P1)–(P3), zero-temperature unitary storage: Theorem 1.2(c) for
any decoder with properties (P2)–(P3). Let `H₀`, `V` be as in Lemma 3.2 and `𝒟` a channel whose Heisenberg picture
`D = (𝒟† ⊗ id_R)(A)` satisfies `‖D‖ ≤ 1`, `[H₀ ⊗ I, D] = 0` and `[D, V ⊗ I] (P_h ⊗ I) = 0`
(`h = 16 λ`) for every reference space `R` and contraction `A`. Then for every preparation channel `ℱ`
with outputs supported in `ran P_{λ/2}` and every `|t| ≤ e^{η n / 2}`, with
`𝒰_t(ρ) = e^{-itH} ρ e^{itH}`: `‖𝒟 ∘ 𝒰_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ (4 + 2 ε n) e^{-η n / 2}`. -/
theorem sec_7_reduction_unitary {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    DiamondLe
      (Dec ∘ₗ sandwich (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)))
          (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))) ∘ₗ 𝓕 - Dec ∘ₗ 𝓕)
      ((4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2))) :=
  sec_7_reduction_unitary_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband Dec Decd hDec hDecd hP
    K 𝓕 h𝓕 hsupp t ht

/-- **Theorem 1.1** (constant-rate robust passive quantum memory under local Markovian dynamics).
For constants `Δ, r, r_dyn, s, d₀, K₀, α₀` there is a size `n₀` such that for every `n ≥ n₀`: for
every CSS code on `n` qubits with combined qubit incidence at most `Δ` (Q1), global linear soundness
`s` (Q3) and distance at least `d₀ n` (Q2), with minimum-weight decoder `𝒟`; every perturbation
`V = Σ_j v_j = V†` of terms on at most `r` qubits with `‖V‖ ≤ ε n`, `ε ≤ ε₀ = λ/4`, `λ = s d₀ / 80`;
every `β ≥ β₀ = 2 log 2 / λ`; and every evolution by channels `Φ_t` solving the master equation of a
local Lindblad generator `L_u(ρ) = -i γ(u) [H, ρ] + Σ_μ T_μ(u) ρ S_μ(u)†` (`H = H₀ + V`) with every
`T_μ(u)` on at most `r_dyn` qubits, `Σ_μ S_μ† T_μ = 0`, polynomial rates `≤ K₀ n^{α₀}` and Gibbs
stationarity `L_u(σ_β) = 0` for almost every `u ≥ 0`: for all `0 ≤ t ≤ e^{c n}`,
`c = κ₀ / 8` with `B = max(1, max(r, r_dyn) Δ)`,
* for every encoding isometry `W` onto the code space (`W† W = 1`, `W W† = Π`), with
  `ℰ_enc(τ) = W τ W†` and the decoder `τ ↦ W† 𝒟(τ) W`:
  `‖𝒟 ∘ Φ_t ∘ ℰ_enc - id‖_◇ ≤ e^{-c n}`;
* for every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}`:
  `‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ e^{-c n}`. -/
theorem thm_1_1 (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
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
            (Real.exp (-(cRate s d₀ (max r rdyn) Δ) * n)) :=
  thm_1_1_proof Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀

/-- **Theorem 1.1**, last sentence (pre-storage Pauli noise): for a CSS code with (Q1) and distance at
least `d₀ n`, and `λ = s d₀ / 80` with `s > 0` (soundness is not needed for this sentence), let `K_a`
be operators in the linear span of the Pauli
strings of weight at most `n min{λ/(2Δ), d₀/3}` with `Σ_a K_a† K_a = 1`, and `𝒩(τ) = Σ_a K_a τ K_a†`.
Then for every operator `τ` on the code space, `𝒩(τ)` is supported in `ran P_{λ/2}` and
`𝒟(𝒩(τ)) = τ`: the preparation `ℱ = 𝒩 ∘ ℰ_enc` has outputs in `ran P_{λ/2}` and `𝒟 ∘ ℱ = id`. -/
theorem thm_1_1_pauli_noise {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hdist : C.DistAtLeast (d₀ * n)) {ι : Type*} [Fintype ι] (Kr : ι → Qubits n →L[ℂ] Qubits n)
    (hKr : ∀ a, Kr a ∈ Submodule.span ℂ {P : Qubits n →L[ℂ] Qubits n |
      ∃ x z : Fin n → ZMod 2, P = pauli x z ∧
        (pauliWt x z : ℝ) ≤ n * min (s * d₀ / 80 / (2 * Δ)) (d₀ / 3)})
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Qubits n →L[ℂ] Qubits n)
    (hτ : C.codeProj * τ * C.codeProj = τ) :
    specProj (checkHam C) (s * d₀ / 80 / 2 * n) * (∑ a, Kr a * τ * star (Kr a)) *
        specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ∑ a, Kr a * τ * star (Kr a) ∧
      C.decChan E (∑ a, Kr a * τ * star (Kr a)) = τ :=
  thm_1_1_pauli_noise_proof C E Δ hinc s d₀ hs hd₀ hdist Kr hKr hsum τ hτ

/-- **Theorem 1.2(a)** (abstract Heisenberg-filtered generators). For constants `Δ, r, r_A, s, d₀,
K₀, α₀` there is a size `n₁` such that for every `n ≥ n₁`: for every CSS code, perturbation `V` and
`β ≥ β₀` as in Theorem 1.1, and every evolution by channels `Φ_t` fixing the Gibbs state and solving
the master equation of generators `L_u` whose adjoints annihilate the identity and lie, for almost
every `u ≥ 0`, in the Heisenberg-filtered class of Proposition 5.2 over the contractions on at most
`r_* = max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`: for all `0 ≤ t ≤ e^{c n}`, the two
diamond-norm bounds of Theorem 1.1 hold (`B = max(1, max(r, r_A) Δ)`). -/
theorem thm_1_2_a (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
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
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) :=
  thm_1_2_a_proof Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀

/-- **Theorem 1.2(b)** (exact Gibbs samplers), given the bounds of Propositions 5.5 and 5.6 and Gibbs
stationarity. For constants `Δ, r, r_A, s, d₀`, a fixed `β ≥ β₀`, `c₀` and the constants `C_b`, `C₁`,
`C_β` of Propositions 5.5 and 5.6, there is a size `n₂` such that for every `n ≥ n₂`: for every CSS
code and perturbation `V` as in Theorem 1.1, and every evolution by channels `Φ_t` solving the master
equation of a time-independent generator `L = κ ℒ` (`0 < κ ≤ n^{c₀}`) that satisfies `L(σ_β) = 0`
([CKG25, Theorem I.1] for the Gaussian and shifted-Metropolis generators) and whose adjoint is
`κ (i [B_γ, X] + Φ_γ†(X))` with, for every decoded observable `D`, the bounds
`‖B_γ‖ ≤ C_b log(2 + β (Δ + ε₀) n)`, `‖Φ_γ†(D)‖ ≤ 2`,
`‖Φ_γ†(D) Q‖ ≤ C₁ (1 + ε₀)² (1 + β)² n² e^{-η n / 2}` and `‖[D, B_γ] Q‖ ≤ C_β n³ e^{-η n}`
(Propositions 5.5 and 5.6): for all `0 ≤ t ≤ e^{c n}`, the two diamond-norm bounds of Theorem 1.1
hold. -/
theorem thm_1_2_b (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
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
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) :=
  thm_1_2_b_proof Δ r rA s d₀ β c₀ Cb C₁ Cβ hs hd₀ hβ hCb hC₁ hCβ

/-- **Theorem 1.2(c)** (zero-temperature closed-system unitary storage) on `n` qubits, in diamond
norm: for a CSS code with (Q1), (Q3) and distance at least `d₀ n`, `n > 10 (r Δ / s + r) / d₀` (which
follows from the paper's `n ≥ n_loc`), a perturbation `V` as in Theorem 1.1 and every
`|t| ≤ e^{η n / 2}`, with `𝒰_t(ρ) = e^{-itH} ρ e^{itH}`:
* for every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}`:
  `‖𝒟 ∘ 𝒰_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ (4 + 2 ε n) e^{-η n / 2}`;
* for every encoding isometry `W` onto the code space:
  `‖𝒟 ∘ 𝒰_t ∘ ℰ_enc - id‖_◇ ≤ (4 + 2 ε n) e^{-η n / 2}`. -/
theorem thm_1_2_c {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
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
          ((4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2))) :=
  thm_1_2_c_proof C E Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV ε hVn hε t ht

/-- **Theorem 1.3(i)** (explicit instantiation), given the code family of [CHLT26, Theorem 1.2]:
assume constants `α, δ, ρ, c_m > 0` and an integer `Δ_c ≥ 1` such that for infinitely many `n` there is
a binary CSS code on `n` qubits with `k ≥ α n`, distance at least `δ n`, every row and column of both
check matrices of weight at most `Δ_c`, `m_X, m_Z ≥ c_m n`, and the normalized soundness inequality
with constant `ρ` for both check matrices. Then (Q1)–(Q3) hold along this family with the uniform
constants `w = Δ_c`, `Δ = 2 Δ_c`, `R₀ = α`, `d₀ = δ`, `s = ρ c_m`, so that Theorems 1.1 and 1.2 apply
to it with the common exponent `c`. -/
theorem thm_1_3_i (α δ ρ cm : ℝ) (Δc : ℕ) (hα : 0 < α) (hδ : 0 < δ) (hρ : 0 < ρ) (hcm : 0 < cm)
    (hΔc : 1 ≤ Δc)
    (hCHLT : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      α * n ≤ C.k ∧ C.DistAtLeast (δ * n) ∧ C.RowWtLe Δc ∧
      (∀ i : Fin n, (Finset.univ.filter fun a => C.HX a i ≠ 0).card ≤ Δc ∧
        (Finset.univ.filter fun b => C.HZ b i ≠ 0).card ≤ Δc) ∧
      cm * n ≤ mX ∧ cm * n ≤ mZ ∧ NormSound C.HX ρ ∧ NormSound C.HZ ρ) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      C.RowWtLe Δc ∧ C.IncidenceLe (2 * Δc) ∧ α * n ≤ C.k ∧ C.DistAtLeast (δ * n) ∧
      C.Sound (ρ * cm) :=
  thm_1_3_i_proof α δ ρ cm Δc hα hδ hρ hcm hΔc hCHLT

/-- **Theorem 1.3(ii)** (exponential mixing-time lower bound). Let `ℰ_enc` map density operators to
density operators and let the decoder `𝒟` be contractive in trace norm. If
`‖𝒟 ∘ Φ_t ∘ ℰ_enc - id‖_◇ ≤ δ` for all `0 ≤ t ≤ T` (the conclusion of Theorems 1.1 and 1.2 with
`δ = e^{-c n}`, `T = e^{c n}`), then for any two orthonormal logical vectors `x`, `y` and all
`0 ≤ t ≤ T`, the evolved codewords stay separated: `½ ‖Φ_t(ρ_x) - Φ_t(ρ_y)‖₁ ≥ 1 - δ`; and for every
state `σ` and every `ε < (1 - δ)/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ T`. -/
theorem thm_1_3_ii {Lg : Type} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg]
    [FiniteDimensional ℂ Lg] [CompleteSpace Lg] (Φ : ℝ → SuperOp E E) (DecL : SuperOp E Lg)
    (Enc : SuperOp Lg E) (hcontr : ∀ Y : E →L[ℂ] E, traceNorm (DecL Y) ≤ traceNorm Y)
    (hEnc : ∀ τ : Lg →L[ℂ] Lg, IsDensity τ → IsDensity (Enc τ)) (δ T : ℝ) (hT : 0 ≤ T)
    (hstore : ∀ t, 0 ≤ t → t ≤ T → DiamondLe (DecL ∘ₗ Φ t ∘ₗ Enc - LinearMap.id) δ)
    (x y : Lg) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    (∀ t, 0 ≤ t → t ≤ T → 2 * (1 - δ) ≤
        traceNorm (Φ t (Enc ((innerSL ℂ x).smulRight x)) - Φ t (Enc ((innerSL ℂ y).smulRight y)))) ∧
      ∀ (σ : E →L[ℂ] E) (εm : ℝ), εm < (1 - δ) / 2 →
        ENNReal.ofReal T ≤ tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_3_ii_proof Φ DecL Enc hcontr hEnc δ T hT hstore x y hx hy hxy

/-- **Theorem 1.3(iii)** (exponentially small KMS spectral gap), the gap inequality of Appendix B: let `σ` be a density
operator with `σ ≥ e^{-C} I`, and let `Φ_t = e^{tL}` solve the master equation of a time-independent
generator `L` that satisfies KMS detailed balance with respect to `σ`. If some density operator `ρ₀`
has `‖Φ_t(ρ₀) - σ‖₁ ≥ 1/2` at a time `t > 0`, then `gap_KMS(L) ≤ (C/2 + log 2) / t`. (With
`t = e^{c n}`, `C = C̃_β n` and the separation of Theorem 1.3(ii) this is the paper's bound
`g ≤ (C̃_β n / 2 + log 2) e^{-c n}`.) -/
theorem thm_1_3_iii_gap (σ : E →L[ℂ] E) (hσ : IsDensity σ) (Cσ : ℝ)
    (hσlow : ∀ x : E, Real.exp (-Cσ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ)
    (L Ld : SuperOp E E) (hKMS : IsKMSDetailedBalance σ L Ld) (Φ : ℝ → SuperOp E E)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t))
    (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀) (t : ℝ) (ht : 0 < t)
    (hsep : 1 / 2 ≤ traceNorm (Φ t ρ₀ - σ)) :
    kmsGap σ Ld ≤ (Cσ / 2 + Real.log 2) / t :=
  thm_1_3_iii_gap_proof σ hσ Cσ hσlow L Ld hKMS Φ hint hgen hΦtr ρ₀ hρ₀ t ht hsep

/-! ## Section 7: stabilizer codes with a linear Pauli energy barrier -/

/-- **Section 7**, property (P1), bandwidth: for a Pauli stabilizer code in which every qubit lies
in at most `Δ` checks, every operator `T` supported on a set `S` of qubits has no matrix elements
between eigenspaces of the check Hamiltonian `H₀` whose energies differ by more than any `B ≥ |S| Δ`:
`T` and `T†` map `ran 1{H₀ ≤ t}` into `ran 1{H₀ ≤ t + B}` for every `t`. -/
theorem sec_7_bandwidth {n m : ℕ} (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (Sq : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T Sq) (B : ℝ)
    (hB : (Sq.card : ℝ) * Δ ≤ B) :
    HasBandwidth S.ham T B ∧ HasBandwidth S.ham (star T) B :=
  sec_7_bandwidth_proof S Δ hinc Sq T hT B hB

/-- **Definition 7.1** and property (P2): the reachability decoder `𝒟_reach` with a reference state
`τ₀` (any density operator; the paper takes a logical state, which these properties do not need) is a
channel; its Heisenberg picture is
`reachDecDual`; it fixes every operator on the code space (`𝒟_reach ∘ ℰ_enc = id`); and for every
reference space `R` and contraction `A`, the operator `D = (𝒟_reach† ⊗ id_R)(A)` satisfies `‖D‖ ≤ 1`
and `[H₀ ⊗ I, D] = 0`. -/
theorem def_7_1_reach_decoder {n m : ℕ} (S : StabCode n m) (Estar : ℕ) (Rp : S.ReachReps Estar)
    (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀) :
    IsChannel (S.reachDec Estar Rp τ₀) ∧
      IsTraceDual (S.reachDec Estar Rp τ₀) (S.reachDecDual Estar Rp τ₀) ∧
      (∀ τ : Qubits n →L[ℂ] Qubits n, S.sector 0 * τ * S.sector 0 = τ →
        S.reachDec Estar Rp τ₀ τ = τ) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
          ‖ampl (S.reachDecDual Estar Rp τ₀) R A‖ ≤ 1 ∧
          ampl (S.reachDecDual Estar Rp τ₀) R A * S.ham.rTensor R =
            S.ham.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A :=
  def_7_1_reach_decoder_proof S Estar Rp τ₀ hτ₀

/-- **Lemma 7.2** (local commutator invariance under a linear Pauli energy barrier), property (P3):
for a Pauli stabilizer code with qubit incidence at most `Δ`, a level `E_*` with
`h n + r Δ ≤ E_* < E_bar` (`h = b/2`; this is (7.2)), reachable representatives below `E_*`, every
reference space `R`, every operator `A` and every operator `T` supported on at most `r` qubits:
`[D_reach, T ⊗ I] (P_h ⊗ I) = 0` for `D_reach = (𝒟_reach† ⊗ id_R)(A)` and `P_h = 1{H₀ ≤ h n}`. -/
theorem lemma_7_2 {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (Sq : Finset (Fin n)) (hSq : Sq.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T Sq) :
    (ampl (S.reachDecDual Estar Rp τ₀) R A * T.rTensor R -
        T.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
      (specProj S.ham (b / 2 * n)).rTensor R = 0 :=
  lemma_7_2_proof S Δ r hinc b Estar hlow hbar Rp τ₀ R A Sq hSq T hT

/-- **Theorem 1.4** (arbitrary stabilizer codes with a linear Pauli energy barrier), local Markovian
storage. For constants `Δ, r, r_dyn, b, K₀, α₀` there is a size `n₀` such that for every `n ≥ n₀`:
for every Pauli stabilizer code on `n` qubits with qubit incidence at most `Δ` and Pauli energy
barrier `E_bar ≥ b n`, with reachability decoder `𝒟_reach` at the level `E_* = ⌊3 b n / 4⌋` and any
reference logical state `τ₀`; every perturbation `V = Σ_j v_j = V†` of terms on at most `r` qubits
with `‖V‖ ≤ ε n`, `ε ≤ λ/4`, `λ = b/32`; every `β ≥ 2 log 2 / λ`; and every evolution by channels
`Φ_t` solving the master equation of a local Lindblad generator as in Theorem 1.1 (every `T_μ(u)` on at
most `r_dyn` qubits, trace-annihilating, polynomial rates `≤ K₀ n^{α₀}`, `L_u(σ_β) = 0` for almost
every `u ≥ 0`): for all `0 ≤ t ≤ e^{c n}`, `c = κ₀ / 8` with `B = max(1, max(r, r_dyn) Δ)`,
* for every encoding isometry `W` onto the code space:
  `‖𝒟_reach ∘ Φ_t ∘ ℰ_enc - id‖_◇ ≤ e^{-c n}`;
* for every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}`:
  `‖𝒟_reach ∘ Φ_t ∘ ℱ - 𝒟_reach ∘ ℱ‖_◇ ≤ e^{-c n}`. -/
theorem thm_1_4 (Δ r rdyn : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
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
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) :=
  thm_1_4_proof Δ r rdyn b K₀ α₀ hb hK₀

/-! ## Theorem 1.3(iii) in the form of the print, and Theorem 1.4 for the other dynamics -/

/-- **Appendix B**, the lower bound on the Gibbs state: if `a ≤ H ≤ b` and `dim E ≤ 2ⁿ`, then for
`β ≥ 0` the Gibbs state satisfies `σ_β ≥ exp(-(n log 2 + β (b - a))) I`. (With `a = -ε₀ n` and
`b = (Δ + ε₀) n` this is `‖σ_β⁻¹‖ ≤ exp((log 2 + β (Δ + 2 ε₀)) n)`.) -/
theorem app_b_gibbs_lower (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (β a b : ℝ) (hβ : 0 ≤ β)
    (hlo : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ)
    (hhi : ∀ x : E, RCLike.re ⟪H x, x⟫_ℂ ≤ b * ‖x‖ ^ 2) (x : E) :
    Real.exp (-(n * Real.log 2 + β * (b - a))) * ‖x‖ ^ 2 ≤ RCLike.re ⟪gibbsState β H x, x⟫_ℂ :=
  app_b_gibbs_lower_proof H hH n hdim β a b hβ hlo hhi x

/-- **Appendix B**, the bounds `0 ≤ H₀ ≤ Δ n` on the check Hamiltonian: for a CSS code with combined
qubit incidence at most `Δ`, and for a Pauli stabilizer code with qubit incidence at most `Δ` whose
checks are nontrivial Pauli strings. -/
theorem app_b_check_bounds {n : ℕ} (Δ : ℕ) :
    (∀ (mX mZ : ℕ) (C : CSSCode n mX mZ), C.IncidenceLe Δ → ∀ x : Qubits n,
      0 ≤ RCLike.re ⟪checkHam C x, x⟫_ℂ ∧ RCLike.re ⟪checkHam C x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2) ∧
    ∀ (m : ℕ) (S : StabCode n m), S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) →
      ∀ x : Qubits n,
      0 ≤ RCLike.re ⟪S.ham x, x⟫_ℂ ∧ RCLike.re ⟪S.ham x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2 :=
  app_b_check_bounds_proof Δ

/-- **Theorem 1.3(iii)** (exponentially small KMS spectral gap). Fix `β > 0`, constants `Δ, s, d₀`, a
support bound `r_*` and any `c'' < c` (`c` the exponent of Theorems 1.1 and 1.2). There is a size `n₃`
such that for every `n ≥ n₃`: for every CSS code on `n` qubits with combined qubit incidence at most
`Δ` and `k ≥ 1`, every perturbation `V = V†` with `‖V‖ ≤ ε n`, `ε ≤ ε₀ = λ/4`, and every
time-independent generator `L` satisfying KMS detailed balance with respect to `σ_β(H)`, whose
evolution `Φ_t` (channels solving the master equation) obeys the storage bound of Theorems 1.1 and 1.2
(`‖𝒟 ∘ Φ_t ∘ ℰ_enc - id‖_◇ ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`):
`gap_KMS(L) ≤ e^{-c'' n}`. -/
theorem thm_1_3_iii (Δ rstar : ℕ) (s d₀ β cpp : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hβ : 0 < β)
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
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_3_iii_proof Δ rstar s d₀ β cpp hs hd₀ hβ hcpp

/-- **Theorem 1.4**, pre-storage Pauli noise for the reachability decoder: for a Pauli stabilizer code
with qubit incidence at most `Δ`, a level `E_*` with `λ n / 2 ≤ E_* < E_bar` (`λ = b/32`) and reachable
representatives below `E_*`, let `K_a` be operators in the linear span of the Pauli strings of weight at
most `λ n / (2Δ)` with `Σ_a K_a† K_a = 1`, and `𝒩(τ) = Σ_a K_a τ K_a†`. Then for every operator `τ` on
the code space, `𝒩(τ)` is supported in `ran P_{λ/2}` and `𝒟_reach(𝒩(τ)) = τ`. -/
theorem thm_1_4_pauli_noise {n m : ℕ} (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (hb : 0 < b) (Estar : ℕ) (hlow : b / 32 / 2 * n ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) {ι : Type*} [Fintype ι]
    (Kr : ι → Qubits n →L[ℂ] Qubits n)
    (hKr : ∀ a, Kr a ∈ Submodule.span ℂ {P : Qubits n →L[ℂ] Qubits n |
      ∃ x z : Fin n → ZMod 2, P = pauli x z ∧ (pauliWt x z : ℝ) ≤ b / 32 * n / (2 * Δ)})
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Qubits n →L[ℂ] Qubits n)
    (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    specProj S.ham (b / 32 / 2 * n) * (∑ a, Kr a * τ * star (Kr a)) *
        specProj S.ham (b / 32 / 2 * n) = ∑ a, Kr a * τ * star (Kr a) ∧
      S.reachDec Estar Rp τ₀ (∑ a, Kr a * τ * star (Kr a)) = τ :=
  thm_1_4_pauli_noise_proof S Δ hinc b hb Estar hlow hbar Rp τ₀ Kr hKr hsum τ hτ

/-- **Theorem 1.4**, zero-temperature unitary storage with the reachability decoder (the analogue of
Theorem 1.2(c)): for a Pauli stabilizer code with qubit incidence at most `Δ`, a level `E_*` with
`h n + r Δ ≤ E_* < E_bar` (`h = b/2`), reachable representatives below `E_*` and a reference logical
state `τ₀`, a perturbation `V = Σ_j v_j = V†` of terms on at most `r` qubits with `‖V‖ ≤ ε n`,
`ε ≤ λ/4`, `λ = b/32`, and every `|t| ≤ e^{η n / 2}`, with `𝒰_t(ρ) = e^{-itH} ρ e^{itH}`:
* for every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}`:
  `‖𝒟_reach ∘ 𝒰_t ∘ ℱ - 𝒟_reach ∘ ℱ‖_◇ ≤ (4 + 2 ε n) e^{-η n / 2}`;
* for every encoding isometry `W` onto the code space:
  `‖𝒟_reach ∘ 𝒰_t ∘ ℰ_enc - id‖_◇ ≤ (4 + 2 ε n) e^{-η n / 2}`. -/
theorem thm_1_4_c {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar)
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (hτ₀ : IsDensity τ₀) (hτ₀c : S.sector 0 * τ₀ * S.sector 0 = τ₀)
    {κ : Type*} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2)) :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
        [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
        (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
          specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
        DiamondLe
          (S.reachDec Estar Rp τ₀ ∘ₗ
              sandwich (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j)))
                (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j))) ∘ₗ 𝓕 -
            S.reachDec Estar Rp τ₀ ∘ₗ 𝓕)
          ((4 + 2 * ε * n) * Real.exp (-(eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2)))) ∧
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
        DiamondLe
          (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              S.reachDec Estar Rp τ₀ ∘ₗ
              sandwich (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j)))
                (NormedSpace.exp ((-(t * Complex.I)) • (S.ham + ∑ j, v j))) ∘ₗ sandwich W W -
            LinearMap.id)
          ((4 + 2 * ε * n) * Real.exp (-(eta (b / 32) (max 1 ((r : ℝ) * Δ)) * n / 2))) :=
  thm_1_4_c_proof S Δ r hinc b hb hn Estar hlow hbar Rp τ₀ hτ₀ hτ₀c v Sv hv hV ε hVn hε t ht

/-- **Theorem 1.4**, Heisenberg-filtered storage with the reachability decoder (the analogue of
Theorem 1.2(a)). For constants `Δ, r, r_A, b, K₀, α₀` there is a size `n₁` such that for every
`n ≥ n₁`: for every Pauli stabilizer code with qubit incidence at most `Δ` and `E_bar ≥ b n`, with
reachability decoder at the level `E_* = ⌊3 b n / 4⌋`, a perturbation `V` and `β` as in `thm_1_4`, and
every evolution by channels `Φ_t` fixing the Gibbs state and solving the master equation of generators
whose adjoints annihilate the identity and lie, for almost every `u ≥ 0`, in the Heisenberg-filtered
class of Proposition 5.2 over the contractions on at most `r_* = max(r, r_A)` qubits with first-moment
mass at most `K₀ n^{α₀}`: for all `0 ≤ t ≤ e^{c n}`, the two diamond-norm bounds of `thm_1_4` hold. -/
theorem thm_1_4_a (Δ r rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ t, 0 ≤ t → Φ t (gibbsState β (S.ham + ∑ j, v j)) = gibbsState β (S.ham + ∑ j, v j)) →
        (∀ u, IsTraceDual (L u) (Ld u)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
          InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) (Ld u)
            (K₀ * (n : ℝ) ^ α₀)) →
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
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) :=
  thm_1_4_a_proof Δ r rA b K₀ α₀ hb hK₀

/-! ## Further rows: the level condition, the sampler analogue and assembled corollaries -/

/-- **Section 7**, the level condition (7.2): for a Pauli stabilizer code on `n` qubits with Pauli
energy barrier `E_bar ≥ b n` (`b > 0`), set `h = b / 2`, `λ = b / 32`, `B = max(1, r_* Δ)`,
`E_* = ⌊3 b n / 4⌋` and `n_loc^bar = 1 + ⌈max(4 (r_* Δ + 1) / b, B / λ)⌉`. For every
`n ≥ n_loc^bar`: `h n + r_* Δ ≤ E_*`, the barrier exceeds `E_*` (`E_* < E_bar`), and `B ≤ λ n`. -/
theorem sec_7_level {n m : ℕ} (S : StabCode n m) (Δ rstar : ℕ) (b : ℝ) (hb : 0 < b)
    (hbar : S.BarrierAtLeast (b * n))
    (hn : 1 + ⌈max (4 * ((rstar : ℝ) * Δ + 1) / b) (max 1 ((rstar : ℝ) * Δ) / (b / 32))⌉₊ ≤ n) :
    b / 2 * n + (rstar : ℝ) * Δ ≤ ⌊3 * b * n / 4⌋₊ ∧ S.BarrierGt ⌊3 * b * n / 4⌋₊ ∧
      max 1 ((rstar : ℝ) * Δ) ≤ b / 32 * n :=
  sec_7_level_proof S Δ rstar b hb hbar hn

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
theorem thm_1_4_b (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ : ℝ) (hb : 0 < b)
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
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) :=
  thm_1_4_b_proof Δ r rA b β c₀ Cb C₁ Cβ hb hβ hCb hC₁ hCβ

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
theorem thm_1_3_ii_local (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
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
            tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_3_ii_local_proof Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀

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
theorem thm_1_3_iii_local (Δ r rdyn : ℕ) (s d₀ K₀ α₀ β cpp : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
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
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_3_iii_local_proof Δ r rdyn s d₀ K₀ α₀ β cpp hs hd₀ hK₀ hβ hcpp

/-- **Theorem 1.4**, last sentence, the exponential mixing-time lower bound of Theorem 1.3(ii). For
constants `Δ, r, r_dyn, b, K₀, α₀` there is a size `n₀` such that for every `n ≥ n₀`: for every Pauli
stabilizer code on `n` qubits with qubit incidence at most `Δ` and Pauli energy barrier `E_bar ≥ b n`,
every perturbation `V`, inverse temperature `β ≥ 2 log 2 / λ` (`λ = b/32`) and evolution by channels
`Φ_t` solving the master equation of a local Lindblad generator, all exactly as in Theorem 1.4; for
every encoding isometry `W` onto the code space (`W† W = 1`, `W W† = Π₀`) and any two orthonormal
logical vectors `x`, `y`; with `c = κ₀ / 8` the exponent of Theorem 1.4 and
`ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The reachability decoder only enters the proof (with the encoded state `W |x⟩⟨x| W†` as its
reference state), so it does not appear in the statement. -/
theorem thm_1_4_mixing (Δ r rdyn : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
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
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t →
          t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n) →
          2 * (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) /
            2 →
          ENNReal.ofReal
              (Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n)) ≤
            tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_4_mixing_proof Δ r rdyn b K₀ α₀ hb hK₀

/-- **Theorem 1.4**, last sentence, the exponentially small KMS spectral gap of Theorem 1.3(iii).
Fix constants `Δ, r, r_dyn, b, K₀, α₀`, an inverse temperature
`β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`) and any `c'' < c` (`c = κ₀ / 8` the exponent of Theorem 1.4).
There is a size `n₃` such that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with
qubit incidence at most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and
a code space of dimension at least two (`k ≥ 1`); every perturbation `V = Σ_j v_j = V†` of
terms on at most `r` qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent local Lindblad
generator `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†` (`H = H₀ + V`) with every `T_μ` on at most `r_dyn`
qubits and rates `|γ|, Σ_μ ‖T_μ‖ ‖S_μ‖ ≤ K₀ n^{α₀}`, which satisfies KMS detailed balance with
respect to `σ_β(H)` (with trace dual `L†`); and every evolution by channels `Φ_t` solving the master
equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The conditions `Σ_μ S_μ† T_μ = 0` and `L(σ_β) = 0` of
Theorem 1.4 are not assumed: they follow from the trace preservation of `Φ_t` and from KMS detailed
balance. The reachability decoder (at the level `E_* = ⌊3 b n / 4⌋`, with a reference state on the
code space) only enters the proof, so it does not appear in the statement. -/
theorem thm_1_4_gap (Δ r rdyn : ℕ) (b K₀ α₀ β cpp : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ) (T Sj : ι → Qubits n →L[ℂ] Qubits n)
        (ST : ι → Finset (Fin n)),
        (∀ μ, SupportedOn (T μ) (ST μ) ∧ (ST μ).card ≤ rdyn) →
        |γ| ≤ K₀ * (n : ℝ) ^ α₀ → ∑ μ, ‖T μ‖ * ‖Sj μ‖ ≤ K₀ * (n : ℝ) ^ α₀ →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        (∀ X, L X = lindbladLocal γ (S.ham + ∑ j, v j) T Sj X) →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_4_gap_proof Δ r rdyn b K₀ α₀ β cpp hb hK₀ hβ hcpp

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
theorem thm_1_3_ii_filtered (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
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
            tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_3_ii_filtered_proof Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀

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
theorem thm_1_3_iii_filtered (Δ r rA : ℕ) (s d₀ K₀ α₀ β cpp : ℝ) (hs : 0 < s)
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
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_3_iii_filtered_proof Δ r rA s d₀ K₀ α₀ β cpp hs hd₀ hK₀ hβ hcpp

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
theorem thm_1_3_ii_sampler (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ : ℝ) (hs : 0 < s)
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
            tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_3_ii_sampler_proof Δ r rA s d₀ β c₀ Cb C₁ Cβ hs hd₀ hβ hCb hC₁ hCβ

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
theorem thm_1_3_iii_sampler (Δ r rA : ℕ) (s d₀ β c₀ Cb C₁ Cβ cpp : ℝ) (hs : 0 < s)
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
        kmsGap (gibbsState β (checkHam C + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_3_iii_sampler_proof Δ r rA s d₀ β c₀ Cb C₁ Cβ cpp hs hd₀ hβ hCb hC₁ hCβ hcpp

/-- **Theorem 1.4**, last sentence, for exact Gibbs samplers (the analogue of Theorem 1.2(b)): the
exponential mixing-time lower bound of Theorem 1.3(ii). For constants `Δ, r, r_A, b`, a fixed
`β ≥ 2 log 2 / λ` (`λ = b/32`), `c₀` and the constants `C_b`, `C₁`, `C_β` of Propositions 5.5
and 5.6, there is a size `n₂` such that for every `n ≥ n₂`: for every Pauli stabilizer code with
qubit incidence at most `Δ` and `E_bar ≥ b n`, reachability decoder at the level `E_* = ⌊3 b n / 4⌋`
with a reference logical state `τ₀`, perturbation `V`, and evolution by channels `Φ_t` solving the
master equation of a time-independent generator `L = κ ℒ` with `L(σ_β) = 0` and the bounds of
Propositions 5.5 and 5.6, all exactly as in `thm_1_4_b`; for every encoding isometry `W` onto the
code space (`W† W = 1`, `W W† = Π₀`) and any two orthonormal logical vectors `x`, `y`; with
`c = κ₀ / 8` the exponent of `thm_1_4_b` and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The decoder stays in the statement because the bounds of Propositions 5.5 and 5.6 are stated for
its decoded observables. -/
theorem thm_1_4_mixing_sampler (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ : ℝ) (hb : 0 < b)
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
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t →
          t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) →
          2 * (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) /
            2 →
          ENNReal.ofReal
              (Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n)) ≤
            tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_4_mixing_sampler_proof Δ r rA b β c₀ Cb C₁ Cβ hb hβ hCb hC₁ hCβ

/-- **Theorem 1.4**, last sentence, for exact Gibbs samplers (the analogue of Theorem 1.2(b)): the
exponentially small KMS spectral gap of Theorem 1.3(iii). Fix constants `Δ, r, r_A, b`, an inverse
temperature `β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`), `c₀`, the constants `C_b`, `C₁`, `C_β` of
Propositions 5.5 and 5.6, and any `c'' < c` (`c = κ₀ / 8` the exponent of `thm_1_4_b`). There is a
size `n₃` such that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with qubit
incidence at most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and a
code space of dimension at least two (`k ≥ 1`), with reachability decoder at the level
`E_* = ⌊3 b n / 4⌋` and a reference logical state `τ₀`; every perturbation `V = Σ_j v_j = V†` of
terms on at most `r` qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent generator
`L = κ ℒ` (`0 < κ ≤ n^{c₀}`) which satisfies KMS detailed balance with respect to `σ_β(H)`
(`H = H₀ + V`, with trace dual `L†`), whose adjoint is `κ (i [B_γ, X] + Φ_γ†(X))` and which
satisfies the bounds of Propositions 5.5 and 5.6 on the decoded observables exactly as in
`thm_1_4_b`; and every evolution by channels `Φ_t` solving the master equation of `L`:
`gap_KMS(L) ≤ e^{-c'' n}`. The condition `L(σ_β) = 0` of `thm_1_4_b` is not assumed: it follows from
KMS detailed balance and the trace preservation of `Φ_t`. -/
theorem thm_1_4_gap_sampler (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ cpp : ℝ) (hb : 0 < b)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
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
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_4_gap_sampler_proof Δ r rA b β c₀ Cb C₁ Cβ cpp hb hβ hCb hC₁ hCβ hcpp

/-- **Theorem 1.4**, last sentence, the exponential mixing-time lower bound of Theorem 1.3(ii), for
the Heisenberg-filtered dynamics of Theorem 1.2(a). For constants `Δ, r, r_A, b, K₀, α₀` there is a
size `n₀` such that for every `n ≥ n₀`: for every Pauli stabilizer code on `n` qubits with qubit
incidence at most `Δ` and Pauli energy barrier `E_bar ≥ b n`, every perturbation `V`, inverse
temperature `β ≥ 2 log 2 / λ` (`λ = b/32`) and every evolution by channels `Φ_t` fixing the Gibbs
state and solving the master equation of generators whose adjoints annihilate the identity and lie,
for almost every `u ≥ 0`, in the Heisenberg-filtered class of Proposition 5.2 over the contractions
on at most `r_* = max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`, all exactly as in
the filtered storage theorem `thm_1_4_a`; for every encoding isometry `W` onto the code space
(`W† W = 1`, `W W† = Π₀`) and any two orthonormal logical vectors `x`, `y`; with `c = κ₀ / 8` the
exponent of Theorem 1.4 (`B = max(1, r_* Δ)`) and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The reachability decoder only enters the proof (with the encoded state `W |x⟩⟨x| W†` as its
reference state), so it does not appear in the statement. -/
theorem thm_1_4_mixing_filtered (Δ r rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ t, 0 ≤ t → Φ t (gibbsState β (S.ham + ∑ j, v j)) = gibbsState β (S.ham + ∑ j, v j)) →
        (∀ u, IsTraceDual (L u) (Ld u)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
          InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) (Ld u)
            (K₀ * (n : ℝ) ^ α₀)) →
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t →
          t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) →
          2 * (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) /
            2 →
          ENNReal.ofReal
              (Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n)) ≤
            tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm :=
  thm_1_4_mixing_filtered_proof Δ r rA b K₀ α₀ hb hK₀

/-- **Theorem 1.4**, last sentence, the exponentially small KMS spectral gap of Theorem 1.3(iii),
for the Heisenberg-filtered dynamics of Theorem 1.2(a). Fix constants `Δ, r, r_A, b, K₀, α₀`, an
inverse temperature `β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`) and any `c'' < c` (`c = κ₀ / 8` the
exponent of Theorem 1.4, `B = max(1, r_* Δ)`, `r_* = max(r, r_A)`). There is a size `n₃` such
that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with qubit incidence at
most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and a code space of
dimension at least two (`k ≥ 1`); every perturbation `V = Σ_j v_j = V†` of terms on at most `r`
qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent generator `L` whose adjoint `L†` lies
in the Heisenberg-filtered class of Proposition 5.2 over the contractions on at most `r_*` qubits
with first-moment mass at most `K₀ n^{α₀}`, and which satisfies KMS detailed balance with respect
to `σ_β(H)` (`H = H₀ + V`, with trace dual `L†`); and every evolution by channels `Φ_t` solving
the master equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The conditions `L†(1) = 0` and
`Φ_t(σ_β) = σ_β` of the filtered storage theorem are not assumed: they follow from the trace
preservation of `Φ_t`, from KMS detailed balance and from the master equation. The reachability
decoder (at the level `E_* = ⌊3 b n / 4⌋`, with a reference state on the code space) only enters
the proof, so it does not appear in the statement. -/
theorem thm_1_4_gap_filtered (Δ r rA : ℕ) (b K₀ α₀ β cpp : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) Ld
          (K₀ * (n : ℝ) ^ α₀) →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) :=
  thm_1_4_gap_filtered_proof Δ r rA b K₀ α₀ β cpp hb hK₀ hβ hcpp

/-- **Lemma 5.3(a)** (Plancherel): for `β > 0` and a bounded measurable operator-valued `F`,
`ω ↦ F̂(ω)† F̂(ω)` is integrable and `∫ F̂(ω)† F̂(ω) dω = ∫ |f(t)|² F(t)† F(t) dt`. -/
theorem lemma_5_3_a (β : ℝ) (hβ : 0 < β) (F : ℝ → E →L[ℂ] E)
    (hFm : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume)
    (hFb : ∃ M : ℝ, ∀ t, ‖F t‖ ≤ M) :
    MeasureTheory.Integrable (fun ω => star (filtTransform β F ω) * filtTransform β F ω) ∧
      ∫ ω : ℝ, star (filtTransform β F ω) * filtTransform β F ω =
        ∫ t : ℝ, ((ckgFilter β t ^ 2 : ℝ) : ℂ) • (star (F t) * F t) :=
  lemma_5_3_a_proof β hβ F hFm hFb

/-- **Lemma 5.3(b)** (window and commutator), abstract form: let `H₀`, `V` be as in Lemma 5.1 and
`A` with `A`, `A†` of `H₀`-bandwidth `B`. For every real `j ≥ 0` and `ω`,
`‖(I - Q_{(j+3)λ}) Â(ω) Q_{jλ}‖ ≤ 2 ‖A‖ ‖f‖₁ (2π)^{-1/2} e^{-η n}`; and for `D` on `E ⊗ R` with the
hypotheses of Lemma 5.1(b) (for `S = A` and `S = A†`), every `0 ≤ j ≤ 12` and `ω`,
`‖[D, Â(ω)] Q_{jλ}‖` and `‖[D, Â(ω)†] Q_{jλ}‖` are at most
`‖A‖ ‖f‖₁ (2π)^{-1/2} (6 + 4 ε n β) e^{-η n}`. -/
theorem lemma_5_3_b (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hAband : HasBandwidth H₀ A B) (hAdband : HasBandwidth H₀ (star A) B) :
    (∀ j ω : ℝ, 0 ≤ j →
      ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * oft β (H₀ + V) A ω *
          specProj (H₀ + V) (j * lam * n)‖ ≤
        2 * ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(eta lam B) * n)) ∧
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), ‖D‖ ≤ 1 → D * H₀.rTensor R = H₀.rTensor R * D →
      (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      (D * (star A).rTensor R - (star A).rTensor R * D) *
        (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      ∀ j ω : ℝ, 0 ≤ j → j ≤ 12 →
        ‖(D * (oft β (H₀ + V) A ω).rTensor R - (oft β (H₀ + V) A ω).rTensor R * D) *
            (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
          ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) ∧
        ‖(D * (star (oft β (H₀ + V) A ω)).rTensor R -
              (star (oft β (H₀ + V) A ω)).rTensor R * D) *
            (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
          ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) :=
  lemma_5_3_b_proof H₀ V A hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband hβ hAband hAdband

/-- **Lemma 5.3(c)** (negative-frequency spectral tail): let `H` be self-adjoint with
`E_min ≥ Emin` (`⟨v, H v⟩ ≥ Emin ‖v‖²`), `β > 0` and `b ≥ 0`. For every `ω < Emin - b n`,
`‖Â(ω) Q_b‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(Emin - b n - ω)²)`. -/
theorem lemma_5_3_c (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b Emin : ℝ)
    (hβ : 0 < β) (hb : 0 ≤ b) (hEmin : ∀ v : E, Emin * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re) (ω : ℝ)
    (hω : ω < Emin - b * n) :
    ‖oft β H A ω * specProj H (b * n)‖ ≤
      ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(β ^ 2 / 4 * (Emin - b * n - ω) ^ 2)) :=
  lemma_5_3_c_proof H A hH n β b Emin hβ hb hEmin ω hω

/-- **Corollary 5.4** (frequency mass): let `H` be self-adjoint with `E_min ≥ -ε n` (`ε ≥ 0`),
`β > 0`, `γ ∈ {γ_G, γ_M}`, `b ≥ 0` and `p ∈ {1/2, 1}`. Then `ω ↦ γ(ω) ‖Â(ω) Q_b‖^p` is integrable
and `∫ γ(ω) ‖Â(ω) Q_b‖^p dω ≤ (‖A‖ ‖f‖₁ (2π)^{-1/2})^p ((b + ε) n + 8/β)`. -/
theorem cor_5_4 (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b ε p : ℝ) (hβ : 0 < β)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hEmin : ∀ v : E, -(ε * n) * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) (hp : p = 1 / 2 ∨ p = 1) :
    MeasureTheory.Integrable (fun ω => γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p) ∧
      ∫ ω : ℝ, γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p ≤
        (‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ p *
          ((b + ε) * n + 8 / β) :=
  cor_5_4_proof H A hH n β b ε p hβ hb hε hEmin γ hγ hp

/-- **Section 5.3** (the Gaussian weight): `γ_G` is measurable with values in `[0, 1]`. -/
theorem sec_5_3_weight_gaussian (β : ℝ) :
    Measurable (gammaG β) ∧ ∀ ω, 0 ≤ gammaG β ω ∧ gammaG β ω ≤ 1 :=
  gammaG_measurable_bounded β

/-- **Section 5.3** (the shifted-Metropolis weight): for `β > 0`, `γ_M` is measurable with values
in `[0, 1]`. -/
theorem sec_5_3_weight_metropolis (β : ℝ) (hβ : 0 < β) :
    Measurable (gammaM β) ∧ ∀ ω, 0 ≤ gammaM β ω ∧ gammaM β ω ≤ 1 :=
  gammaM_measurable_bounded β hβ

/-- **Section 5.3** (the integrals that define the sampler converge): for `β > 0`, a self-adjoint
`H` and a measurable weight `γ` with values in `[0, 1]`, the three frequency integrands of the
sampler generator are integrable: `γ(ω) Â(ω)† Â(ω)`, and `γ(ω)` times the
Lindblad term of `Â(ω)` in the Schrödinger and in the Heisenberg picture. -/
theorem sec_5_3_integrable (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (γ : ℝ → ℝ)
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) :
    MeasureTheory.Integrable
        (fun ω : ℝ => (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) ∧
      MeasureTheory.Integrable
        (fun ω : ℝ => ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H A ω)) :
          (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))) ∧
      MeasureTheory.Integrable
        (fun ω : ℝ => ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω)) :
          (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))) :=
  ckg_integrable β hβ H A hH γ hγm hγ

/-- **Proposition 5.5** (CKG dissipative part) on `n` qubits: there is an absolute constant `C₁`
such that for a CSS code with (Q1), (Q3) and distance at least `d₀ n`, `n ≥ n_loc` (for
`r_* = max(r, r_A)`), a perturbation `V` as in Theorem 1.1, `β > 0`, a jump family on at most `r_A`
qubits each, `γ ∈ {γ_G, γ_M}`, and every decoded observable `D = (𝒟† ⊗ id_R)(A)` of a contraction:
`‖Φ_γ†(D)‖ ≤ 2` and `‖Φ_γ†(D) Q_{5λ/2}‖ ≤ C₁ (1 + ε₀)² (1 + β)² n² e^{-η n / 2}`
(`λ = s d₀/80`, `ε₀ = λ/4`, `B = max(1, r_* Δ)`, `η = λ log 2/(2B)`). -/
theorem prop_5_5 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β →
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
            (ampl (C.decChanDual E) R Ao)‖ ≤ 2 ∧
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
              (ampl (C.decChanDual E) R Ao) *
            (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
          C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
            Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) :=
  prop_5_5_proof

/-- **Proposition 5.6** (CKG coherent part from the energy-basis formula) on `n` qubits: there is an
absolute constant `C`, and for fixed `Δ, r, r_A, s, d₀, β > 0` a constant `C_β`, such that in the
setting of Proposition 5.5, for every measurable weight `γ : ℝ → [0, 1]`, the coherent term `B_γ` of
[CKG25, Lemma II.1] satisfies `‖B_γ‖ ≤ C log(2 + β ‖H‖)` and, for every decoded observable `D` of a
contraction, `‖[D, B_γ] Q_{5λ/2}‖ ≤ C_β n³ e^{-η n}`. -/
theorem prop_5_6 : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β → ∃ Cβ : ℝ, 0 ≤ Cβ ∧
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, Measurable γ → (∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) →
      ‖ckgCoherent β γ (checkHam C + ∑ j, v j) A‖ ≤
          Cc * Real.log (2 + β * ‖checkHam C + ∑ j, v j‖) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
          ‖(ampl (C.decChanDual E) R Ao *
                (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R -
              (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R *
                ampl (C.decChanDual E) R Ao) *
              (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
            Cβ * (n : ℝ) ^ 3 *
              Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n) :=
  prop_5_6_proof

/-- **Theorem 1.2(b)** (exact Gibbs samplers) for the constructed CKG generator, given only
[CKG25, Theorem I.1]. For constants `Δ, r, r_A, s, d₀`, a fixed `β ≥ β₀` and `c₀`, there is a size
`n₂` such that for every `n ≥ n₂`: for every CSS code and perturbation `V` as in Theorem 1.1, every
jump family on at most `r_A` qubits each, `γ ∈ {γ_G, γ_M}`, `0 < κ ≤ n^{c₀}` with
`ℒ_β(σ_β) = 0` ([CKG25, Theorem I.1]), and every evolution by channels `Φ_t` solving the master
equation of `L = κ ℒ_β`: for all `0 ≤ t ≤ e^{c n}`, the two diamond-norm bounds of Theorem 1.1 hold. -/
theorem thm_1_2_b_ckg (Δ r rA : ℕ) (s d₀ β c₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
        (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
      ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
      ∀ κc : ℝ, 0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        ckgGen β γ (checkHam C + ∑ j, v j) A (gibbsState β (checkHam C + ∑ j, v j)) = 0 →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable
            (fun u => ((κc : ℂ) • ckgGen β γ (checkHam C + ∑ j, v j) A) (Φ u X))
            MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, ((κc : ℂ) • ckgGen β γ (checkHam C + ∑ j, v j) A) (Φ u X)) →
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
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) :=
  thm_1_2_b_ckg_proof Δ r rA s d₀ β c₀ hs hd₀ hβ

end PassiveMemory
