-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgAssembly
public import PassiveMemory.Proofs.CkgDissipative
public import PassiveMemory.Proofs.CkgCoherent

/-! # Theorem 1.2(b) for the constructed sampler generator -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

/-- **Theorem 1.2(b)** (exact Gibbs samplers) for the constructed CKG generator, given only
[CKG25, Theorem I.1]. For constants `Δ, r, r_A, s, d₀`, a fixed `β ≥ β₀` and `c₀`, there is a size
`n₂` such that for every `n ≥ n₂`: for every CSS code and perturbation `V` as in Theorem 1.1, every
jump family on at most `r_A` qubits each, `γ ∈ {γ_G, γ_M}`, `0 < κ ≤ n^{c₀}` with
`ℒ_β(σ_β) = 0` ([CKG25, Theorem I.1]), and every evolution by channels `Φ_t` solving the master
equation of `L = κ ℒ_β`: for all `0 ≤ t ≤ e^{c n}`, the two diamond-norm bounds of Theorem 1.1 hold. -/
theorem thm_1_2_b_ckg_proof (Δ r rA : ℕ) (s d₀ β c₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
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
  thm_1_2_b_ckg_of_props prop_5_5_proof prop_5_6_proof Δ r rA s d₀ β c₀ hs hd₀ hβ

end PassiveMemory
