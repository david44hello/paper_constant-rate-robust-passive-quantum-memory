-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.CkgPlancherel
public import PassiveMemory.Proofs.CkgWindows
public import PassiveMemory.Proofs.CkgTail
public import PassiveMemory.Proofs.CkgMass

/-! # The operator Fourier transform: interface statements for Lemma 5.3 and Corollary 5.4 -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- **Lemma 5.3(a)** (Plancherel): for `β > 0` and a bounded measurable operator-valued `F`,
`ω ↦ F̂(ω)† F̂(ω)` is integrable and `∫ F̂(ω)† F̂(ω) dω = ∫ |f(t)|² F(t)† F(t) dt`. -/
theorem lemma_5_3_a_api (β : ℝ) (hβ : 0 < β) (F : ℝ → E →L[ℂ] E)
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
theorem lemma_5_3_b_api (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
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
theorem lemma_5_3_c_api (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b Emin : ℝ)
    (hβ : 0 < β) (hb : 0 ≤ b) (hEmin : ∀ v : E, Emin * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re) (ω : ℝ)
    (hω : ω < Emin - b * n) :
    ‖oft β H A ω * specProj H (b * n)‖ ≤
      ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(β ^ 2 / 4 * (Emin - b * n - ω) ^ 2)) :=
  lemma_5_3_c_proof H A hH n β b Emin hβ hb hEmin ω hω

/-- **Corollary 5.4** (frequency mass): let `H` be self-adjoint with `E_min ≥ -ε n` (`ε ≥ 0`),
`β > 0`, `γ ∈ {γ_G, γ_M}`, `b ≥ 0` and `p ∈ {1/2, 1}`. Then `ω ↦ γ(ω) ‖Â(ω) Q_b‖^p` is integrable
and `∫ γ(ω) ‖Â(ω) Q_b‖^p dω ≤ (‖A‖ ‖f‖₁ (2π)^{-1/2})^p ((b + ε) n + 8/β)`. -/
theorem cor_5_4_api (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b ε p : ℝ) (hβ : 0 < β)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hEmin : ∀ v : E, -(ε * n) * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) (hp : p = 1 / 2 ∨ p = 1) :
    MeasureTheory.Integrable (fun ω => γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p) ∧
      ∫ ω : ℝ, γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p ≤
        (‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ p *
          ((b + ε) * n + 8 / β) :=
  cor_5_4_proof H A hH n β b ε p hβ hb hε hEmin γ hγ hp

end PassiveMemory
