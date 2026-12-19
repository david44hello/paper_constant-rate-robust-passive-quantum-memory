-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Channels
public import PassiveMemory.Defs.Evolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Chen–Kastoryano–Gilyén quantum Gibbs samplers

The generator of [CKG25, Eqs. (1.1)–(1.3), (1.5), (1.8)] with `σ_E = 1/β`:
`ℒ_β(ρ) = -i [B_γ, ρ] + Σ_a ∫ γ(ω) (Â^a(ω) ρ Â^a(ω)† - ½ {Â^a(ω)† Â^a(ω), ρ}) dω`, built from

* the Gaussian time filter `f(t) = e^{-t²/β²} / √(β √(π/2))`;
* the operator Fourier transform `Â(ω) = (2π)^{-1/2} ∫ e^{itH} A e^{-itH} e^{-iωt} f(t) dt`;
* the Gaussian weight `γ_G` and the shifted-Metropolis weight `γ_M`;
* the coherent term `B_γ` prescribed in the energy eigenbasis of `H` by [CKG25, Lemma II.1]:
  `(B_γ)_{kj} = (i/2) tanh(β (E_k - E_j)/4) K_{kj}`, `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω`.

Integrability. For `β > 0` the integrand of `Â(ω)` is continuous and bounded by
`‖A‖ e^{2|t|‖H‖} f(t)`, which is integrable; in finite dimensions `Â(ω)` is a finite sum of Gaussians
in `ω` centred at the Bohr frequencies, so `ω ↦ γ(ω) Â(ω)† Â(ω)` is integrable for every bounded
measurable weight, including the non-integrable `γ_M`. The integrals below are therefore genuine
integrals, not the zero value of a non-integrable function. (For `β ≤ 0` the filter is `0`.)
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The Gaussian time filter `f(t) = e^{-t²/β²} / √(β √(π/2))` of [CKG25, Eq. (1.3)] with
`σ_E = 1/β`. -/
noncomputable def ckgFilter (β t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2))

/-- The filtered Fourier transform `F̂(ω) = (2π)^{-1/2} ∫ F(t) e^{-iωt} f(t) dt` of an
operator-valued function `F` (Lemma 5.3(a)). -/
noncomputable def filtTransform (β : ℝ) (F : ℝ → E →L[ℂ] E) (ω : ℝ) : E →L[ℂ] E :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
    ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t

/-- The operator Fourier transform `Â(ω) = (2π)^{-1/2} ∫ e^{itH} A e^{-itH} e^{-iωt} f(t) dt` of
[CKG25, Eq. (1.3)]. -/
noncomputable def oft (β : ℝ) (H A : E →L[ℂ] E) (ω : ℝ) : E →L[ℂ] E :=
  filtTransform β (heis H A) ω

/-- The Gaussian transition weight `γ_G(ω) = exp(-(βω + 1)²/2)` of [CKG25, Eq. (1.5)]. -/
noncomputable def gammaG (β ω : ℝ) : ℝ :=
  Real.exp (-((β * ω + 1) ^ 2) / 2)

/-- The shifted-Metropolis transition weight `γ_M(ω) = exp(-β max(ω + 1/(2β), 0))` of
[CKG25, Eq. (1.8)]. -/
noncomputable def gammaM (β ω : ℝ) : ℝ :=
  Real.exp (-(β * max (ω + 1 / (2 * β)) 0))

/-- A family of jump operators as in Section 5.3: invariant under taking adjoints with
multiplicities (an involution `σ` of the index set with `A^{σ a} = (A^a)†`), and with
`Σ_a ‖A^a‖² ≤ 1`. -/
def IsJumpFamily {ι : Type*} [Fintype ι] (A : ι → E →L[ℂ] E) : Prop :=
  (∃ σ : ι ≃ ι, ∀ a, A (σ a) = star (A a)) ∧ ∑ a, ‖A a‖ ^ 2 ≤ 1

/-- The operator `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω` inside the anticommutator of [CKG25, Eq. (1.1)]
(the operator `R` of [CKG25, Lemma II.1]). -/
noncomputable def ckgK {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ a, ∫ ω : ℝ, (γ ω : ℂ) • (star (oft β H (A a) ω) * oft β H (A a) ω)

/-- The eigenprojection `1{H = x}` of a self-adjoint operator `H` (zero unless `x` is an
eigenvalue). -/
noncomputable def eigProj (H : E →L[ℂ] E) (x : ℝ) : E →L[ℂ] E :=
  cfc (fun y : ℝ => if y = x then (1 : ℝ) else 0) H

/-- The coherent term `B_γ` prescribed in the energy eigenbasis by [CKG25, Lemma II.1]:
"B = (i/2) Σ_ν tanh(βν/4) R_ν", with `R = K` and `R_ν = Σ_{E_k - E_j = ν} P_{E_k} R P_{E_j}`, i.e.
`B_γ = (i/2) Σ_{x, y} tanh(β (x - y)/4) 1{H = x} K 1{H = y}` (a finite sum over the spectrum). -/
noncomputable def ckgCoherent {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : E →L[ℂ] E :=
  (Complex.I / 2) • ∑ᶠ (x : ℝ) (y : ℝ),
    (Real.tanh (β * (x - y) / 4) : ℂ) • (eigProj H x * ckgK β γ H A * eigProj H y)

/-- The Lindblad term `ρ ↦ J ρ J† - ½ {J† J, ρ}` of one jump operator `J`. -/
noncomputable def lindbladTerm (J : E →L[ℂ] E) : SuperOp E E :=
  sandwich J J - (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J))

/-- The Heisenberg-picture Lindblad term `X ↦ J† X J - ½ {J† J, X}` of one jump operator `J`. -/
noncomputable def lindbladTermDual (J : E →L[ℂ] E) : SuperOp E E :=
  sandwich (star J) (star J) -
    (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J))

/-- The dissipative part of the CKG generator [CKG25, Eq. (1.1)]:
`Φ_γ(ρ) = Σ_a ∫ γ(ω) (Â^a(ω) ρ Â^a(ω)† - ½ {Â^a(ω)† Â^a(ω), ρ}) dω`, an integral of superoperators. -/
noncomputable def ckgDissipator {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  ∑ a, ((∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H (A a) ω)) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)

/-- The adjoint dissipator of Proposition 5.5:
`Φ_γ†(X) = Σ_a ∫ γ(ω) (Â^a(ω)† X Â^a(ω) - ½ {Â^a(ω)† Â^a(ω), X}) dω`. -/
noncomputable def ckgDissipatorDual {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  ∑ a, ((∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H (A a) ω)) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)

/-- The CKG generator `ℒ_β(ρ) = -i [B_γ, ρ] + Φ_γ(ρ)` of [CKG25, Eq. (1.1)] (Schrödinger picture),
with the coherent term of [CKG25, Lemma II.1]. -/
noncomputable def ckgGen {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  (-Complex.I) • (LinearMap.mulLeft ℂ (ckgCoherent β γ H A) -
      LinearMap.mulRight ℂ (ckgCoherent β γ H A)) + ckgDissipator β γ H A

/-- The adjoint CKG generator `ℒ_β†(X) = i [B_γ, X] + Φ_γ†(X)` (Heisenberg picture). -/
noncomputable def ckgGenDual {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  Complex.I • (LinearMap.mulLeft ℂ (ckgCoherent β γ H A) -
      LinearMap.mulRight ℂ (ckgCoherent β γ H A)) + ckgDissipatorDual β γ H A

end PassiveMemory
