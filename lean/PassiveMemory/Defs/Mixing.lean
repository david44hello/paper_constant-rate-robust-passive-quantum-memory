-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Channels
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Mixing times and the KMS spectral gap

The worst-case trace-norm and diamond-norm mixing times of an evolution `Φ_t` towards a state `σ`, and
the KMS inner product and KMS spectral gap of a generator, as defined in Section 1.1 of the paper.
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The trace-norm mixing time `t_mix^Tr(ε) = inf { t ≥ 0 : sup_ρ ½ ‖Φ_t(ρ) - σ‖₁ ≤ ε }`, with value
`∞` when no such `t` exists. -/
noncomputable def tmixTr (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (ε : ℝ) : ENNReal :=
  sInf {τ : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
    ∀ ρ : E →L[ℂ] E, IsDensity ρ → traceNorm (Φ t ρ - σ) / 2 ≤ ε}

/-- The diamond-norm mixing time `t_mix^◇(ε) = inf { t ≥ 0 : ½ ‖Φ_t - R_σ‖_◇ ≤ ε }`, where
`R_σ(ρ) = Tr(ρ) σ` is the replacement channel, with value `∞` when no such `t` exists. -/
noncomputable def tmixDiamond (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (ε : ℝ) : ENNReal :=
  sInf {τ : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
    DiamondLe (Φ t - replaceChan σ) (2 * ε)}

/-- The square root `σ^{1/2}` of a positive operator. -/
noncomputable def sqrtOp (σ : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => Real.sqrt x) σ

/-- The KMS inner product `⟨A, B⟩_σ = Tr(σ^{1/2} A† σ^{1/2} B)`. -/
noncomputable def kmsInner (σ A B : E →L[ℂ] E) : ℂ :=
  tr (sqrtOp σ * star A * sqrtOp σ * B)

/-- KMS detailed balance of a generator `L` with adjoint `Ld` with respect to `σ`: `Ld` is the trace
dual of `L`, is self-adjoint for the KMS inner product, and `L(Γ(A)) = Γ(Ld(A))` with
`Γ(A) = σ^{1/2} A σ^{1/2}`. -/
def IsKMSDetailedBalance (σ : E →L[ℂ] E) (L Ld : SuperOp E E) : Prop :=
  IsTraceDual L Ld ∧ (∀ A B : E →L[ℂ] E, kmsInner σ A (Ld B) = kmsInner σ (Ld A) B) ∧
    ∀ A : E →L[ℂ] E, L (sqrtOp σ * A * sqrtOp σ) = sqrtOp σ * Ld A * sqrtOp σ

/-- The KMS spectral gap, the Rayleigh infimum
`inf { ⟨A, -L†(A)⟩_σ / ⟨A, A⟩_σ : A ≠ 0, Tr(σ A) = 0 }`. -/
noncomputable def kmsGap (σ : E →L[ℂ] E) (Ld : SuperOp E E) : ℝ :=
  sInf {x : ℝ | ∃ A : E →L[ℂ] E, A ≠ 0 ∧ tr (σ * A) = 0 ∧
    (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re = x}

end PassiveMemory
