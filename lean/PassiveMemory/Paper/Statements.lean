-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Algebra.Field.ZMod
public import PassiveMemory.Proofs.Css
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.Transfer
public import PassiveMemory.Proofs.Windows
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.DecoderCommutator
public import PassiveMemory.Proofs.DecoderObs
public import PassiveMemory.Proofs.DecoderReference
public import PassiveMemory.Proofs.GibbsInvariance
public import PassiveMemory.Proofs.CodeDim
public import PassiveMemory.Proofs.StabBand
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.BarrierCommutator
public import PassiveMemory.Proofs.DecoderKraus
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.TransferDiamond
public import PassiveMemory.Proofs.ReductionLocal
public import PassiveMemory.Proofs.ReductionUnitary
public import PassiveMemory.Proofs.ReductionFiltered
public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.BarrierUnitary
public import PassiveMemory.Proofs.PauliNoiseReach
public import PassiveMemory.Proofs.BarrierLevel
public import PassiveMemory.Proofs.BarrierExample
public import PassiveMemory.Proofs.CkgPlancherel
public import PassiveMemory.Proofs.CkgWindows
public import PassiveMemory.Proofs.CkgTail
public import PassiveMemory.Proofs.CkgMass
public import PassiveMemory.Proofs.CkgIntegrable
public import PassiveMemory.Proofs.CkgDissipative
public import PassiveMemory.Proofs.CkgCoherent

/-!
# The propositions and lemmas

The main theorems are in `Paper/Theorems.lean`. Each theorem here states one result that they rest on,
named by its number in the paper. Operators act on a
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

/-! ## The decoder as a channel, and the transfer to diamond-norm storage -/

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

/-! ## Appendix B, and Theorem 1.4 at a general level `E_*` -/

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

/-! ## The level condition, and the Gibbs samplers of Section 5.3 -/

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

/-- **Section 7**, the example: a stabilizer code of distance at least `d` with linear energy confinement up to the range `g`, that is
`E(P) ≥ κ dist(P, N(S))` whenever `dist(P, N(S)) ≤ g`, has a Pauli energy barrier `E_bar ≥ κ min(⌊d/2⌋, ⌊g⌋)`. With `d ≥ d₀ n` and
`g = γ n` the barrier is linear. Here `E(P)` is the number of violated checks, `N(S)` is the set of the Pauli strings with zero
syndrome, and `dist` is the least weight of a difference. -/
theorem sec_7_example {n m : ℕ} (S : StabCode n m) (d : ℕ) (κ g : ℝ)
    (hdist : ∀ x z, S.syn x z = 0 → ¬ S.InStab x z → d ≤ pauliWt x z)
    (hconf : ∀ (x z : Fin n → ZMod 2) (t : ℕ),
      IsLeast {w | ∃ x' z', S.syn x' z' = 0 ∧ w = pauliWt (x - x') (z - z')} t → (t : ℝ) ≤ g → κ * t ≤ hw (S.syn x z)) :
    S.BarrierAtLeast (κ * (min (d / 2) ⌊g⌋₊ : ℕ)) :=
  sec_7_example_proof S d κ g hdist hconf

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

end PassiveMemory
