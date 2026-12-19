-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.FilteredBounds
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The ampliated adjoint dissipator as one integral

For jump operators `Ĵ_a(ω) = Â^a(ω)`, the ampliation `(Φ_γ† ⊗ id_R)(D)` of the adjoint dissipator
equals `Σ_a ∫ γ(ω) ((Ĵ† ⊗ I) D (Ĵ ⊗ I) - ½ ((Ĵ†Ĵ ⊗ I) D + D (Ĵ†Ĵ ⊗ I))) dω`.

The ampliation is linear in the superoperator, so the sum over `a` comes out. For each `a`,
evaluating the integral of superoperators at an operator is the integral of the evaluations; the
block expansion of the ampliation commutes with that integral; and pointwise the ampliation of
`X ↦ J† X J - ½ (J†J X + X J†J)` is computed block by block.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- `sandwich J† J† X = J† X J`. -/
theorem k2_sandwich_star (J X : E →L[ℂ] E) :
    sandwich (star J) (star J) X = star J * X * J := by
  change star J ∘L X ∘L ContinuousLinearMap.adjoint (star J) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, mul_assoc]
  rfl

omit [FiniteDimensional ℂ E] in
/-- The Heisenberg-picture Lindblad term, evaluated at `X`. -/
theorem k2_lindbladTermDual_apply (J X : E →L[ℂ] E) :
    lindbladTermDual J X =
      star J * X * J - (1 / 2 : ℂ) • (star J * J * X + X * (star J * J)) := by
  simp only [lindbladTermDual, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, k2_sandwich_star]

/-- The weighted Lindblad term as a continuous superoperator, evaluated at `X`. -/
theorem k2_integrand_apply (c : ℂ) (J X : E →L[ℂ] E) :
    (c • LinearMap.toContinuousLinearMap (lindbladTermDual J)) X =
      c • (star J * X * J - (1 / 2 : ℂ) • (star J * J * X + X * (star J * J))) := by
  rw [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
    k2_lindbladTermDual_apply]

/-- Pointwise: the ampliation of `X ↦ c (J† X J - ½ (J†J X + X J†J))`. -/
theorem k2_amplF_point (c : ℂ) (J : E →L[ℂ] E)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => (c • LinearMap.toContinuousLinearMap (lindbladTermDual J)) X) D =
      c • ((star J).rTensor R * D * J.rTensor R -
        (1 / 2 : ℂ) • ((star J * J).rTensor R * D + D * (star J * J).rTensor R)) := by
  refine (h3_amplF_congr R (fun X => k2_integrand_apply c J X) D).trans ?_
  rw [h3_amplF_smul, h3_amplF_sub, h3_amplF_sandwich, h3_amplF_smul, h3_amplF_add,
    h3_amplF_left, h3_amplF_right]

/-- One jump operator: the ampliation of `∫ γ(ω) L_{Â(ω)}† dω` as an integral over `E ⊗ R`. -/
theorem k2_term (β : ℝ) (γ : ℝ → ℝ) (H A : E →L[ℂ] E)
    (hint : Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω))))
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl ((∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap
        (lindbladTermDual (oft β H A ω)) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E) R D =
      ∫ ω, (γ ω : ℂ) • ((star (oft β H A ω)).rTensor R * D * (oft β H A ω).rTensor R -
        (1 / 2 : ℂ) • ((star (oft β H A ω) * oft β H A ω).rTensor R * D +
          D * (star (oft β H A ω) * oft β H A ω).rTensor R)) := by
  have hX : ∀ X : E →L[ℂ] E, Integrable (fun ω => ((γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω))) X) := fun X => by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) X).integrable_comp hint
  calc _ = h3_amplF R (fun X => ∫ ω, ((γ ω : ℂ) •
          LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω))) X) D :=
        h3_amplF_congr R (fun X => ContinuousLinearMap.integral_apply hint X) D
    _ = ∫ ω, h3_amplF R (fun X => ((γ ω : ℂ) •
          LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω))) X) D :=
        h3_amplF_integral R volume (fun ω X => ((γ ω : ℂ) •
          LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω))) X) hX D
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        k2_amplF_point (γ ω : ℂ) (oft β H A ω) R D)

/-- The ampliated adjoint dissipator as one integral over `E ⊗ R` (with `Ĵ = Â^a(ω) ⊗ I`):
`(Φ_γ† ⊗ id_R)(D) = Σ_a ∫ γ (Ĵ† D Ĵ - ½ ((Â†Â ⊗ I) D + D (Â†Â ⊗ I)))`, provided each weighted
Lindblad term is integrable as a function of `ω` with values in superoperators. -/
theorem d55_ampl_eq_pf {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E)
    (hint : ∀ a, Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H (A a) ω))))
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (ckgDissipatorDual β γ H A) R D =
      ∑ a, ∫ ω, (γ ω : ℂ) • ((star (oft β H (A a) ω)).rTensor R * D *
          (oft β H (A a) ω).rTensor R -
        (1 / 2 : ℂ) • ((star (oft β H (A a) ω) * oft β H (A a) ω).rTensor R * D +
          D * (star (oft β H (A a) ω) * oft β H (A a) ω).rTensor R)) := by
  rw [ckgDissipatorDual, ampl_sum_left]
  exact Finset.sum_congr rfl fun a _ => k2_term β γ H (A a) (hint a) R D

end PassiveMemory
