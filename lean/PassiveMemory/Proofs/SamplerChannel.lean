-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.SamplerChannel.Semigroup
public import PassiveMemory.Proofs.SamplerChannel.Sampler

/-!
# The evolution of a quantum Gibbs sampler consists of channels

The theorem of Lindblad and of Gorini, Kossakowski and Sudarshan for the generators of the paper:
`exp(t κ ℒ_β)` is completely positive and trace-preserving for `t ≥ 0`, and it solves the master
equation.

The proof is in three steps: exponentials in a closed cone of a Banach algebra and the evolution
equation (`SamplerChannel/Banach.lean`), the cone of the completely positive maps and the semigroup of a
generator `G X + X G† + Ψ(X)` (`SamplerChannel/Cone.lean`, `SamplerChannel/Semigroup.lean`), and this form of the
sampler generator (`SamplerChannel/Sampler.lean`).
-/

public section

namespace PassiveMemory

variable {n : ℕ}

/-- For `β > 0`, `κ ≥ 0`, a self-adjoint `H` and any finite family of operators `A`, the evolution `Φ_t = exp(t κ ℒ_β)`,
`t ≥ 0`, consists of channels and solves the master equation of `κ ℒ_β`. -/
theorem sampler_evolution_is_channel (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β)
    (H : Qubits n →L[ℂ] Qubits n) (hH : IsSelfAdjoint H) {ι : Type} [Fintype ι]
    (A : ι → Qubits n →L[ℂ] Qubits n) (κ : ℝ) (hκ : 0 ≤ κ) :
    Solves (superExp ((κ : ℂ) • ckgGen β γ H A)) fun _ => (κ : ℂ) • ckgGen β γ H A := by
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβ hγ
  obtain ⟨G, Ψ, hΨ, hform⟩ := ec_ckgGen_form hβ hγm hγb hH A
  have htr := ec_tr_ckgGen hβ hγm hγb hH A
  refine ⟨fun t ht => ?_, fun X t _ =>
    ec_master (LinearMap.toContinuousLinearMap ((κ : ℂ) • ckgGen β γ H A)) X t⟩
  exact ec_isChannel_exp (G := (κ : ℂ) • G) (Ψ := (κ : ℂ) • Ψ) (ec_isCP_smul hΨ hκ)
    (fun X => ec_smul_form κ (hform X)) (fun X => ec_tr_smul_eq_zero _ (htr X)) ht

end PassiveMemory
