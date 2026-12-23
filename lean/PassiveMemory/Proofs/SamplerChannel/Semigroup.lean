-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.SamplerChannel.Cone
import Mathlib.Tactic.Module

/-!
# The semigroup of a generator in Lindblad form

Let `a(X) = G X + X G† + Ψ(X)` with `Ψ` completely positive. For `h > 0` the map
`C_h(X) = (1 + h G) X (1 + h G)† + h Ψ(X) = X + h a(X) + h² G X G†` is completely positive, and
`exp(t (a + h G · G†)) = e^{-t/h} exp((t/h) C_h)`. So the left side is completely positive for `t ≥ 0`,
and `h → 0` gives the claim for `exp(t a)`. If the trace vanishes on the range of `a`, then `exp(t a)`
preserves the trace. The master equation is the fundamental theorem of calculus.
-/

@[expose] public section

namespace PassiveMemory

open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- `sandwich L M X = L X M†`, written with products. -/
theorem ec_sandwich_apply (L M X : E →L[ℂ] E) : sandwich L M X = L * X * star M := rfl

/-- The Euler step `X + h a(X) + h² G X G†` of a generator in Lindblad form is completely positive. -/
theorem ec_isCP_step {a Ψ : ECOp E} {G : E →L[ℂ] E} (hΨ : IsCP (Ψ : SuperOp E E))
    (ha : ∀ X, a X = G * X + X * star G + Ψ X) {h : ℝ} (hh : 0 ≤ h) :
    IsCP (((1 : ECOp E) + (h : ℂ) • (a + (h : ℂ) • LinearMap.toContinuousLinearMap (sandwich G G)) :
      ECOp E) : SuperOp E E) := by
  have he : (((1 : ECOp E) + (h : ℂ) • (a + (h : ℂ) •
      LinearMap.toContinuousLinearMap (sandwich G G)) : ECOp E) : SuperOp E E) =
      sandwich (1 + (h : ℂ) • G) (1 + (h : ℂ) • G) + (h : ℂ) • (Ψ : SuperOp E E) := by
    refine LinearMap.ext fun X => ?_
    change X + (h : ℂ) • (a X + (h : ℂ) • sandwich G G X) =
      sandwich (1 + (h : ℂ) • G) (1 + (h : ℂ) • G) X + (h : ℂ) • Ψ X
    rw [ec_sandwich_apply, ec_sandwich_apply, ha, star_add, star_one, star_smul, Complex.star_def,
      Complex.conj_ofReal]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [he]
  exact (isCP_sandwich _).add (ec_isCP_smul hΨ hh)

/-- The exponential `exp(t a)`, `t ≥ 0`, of a generator in Lindblad form is completely positive. -/
theorem ec_isCP_exp_generator {a Ψ : ECOp E} {G : E →L[ℂ] E} (hΨ : IsCP (Ψ : SuperOp E E))
    (ha : ∀ X, a X = G * X + X * star G + Ψ X) {t : ℝ} (ht : 0 ≤ t) :
    IsCP ((NormedSpace.exp ((t : ℂ) • a) : ECOp E) : SuperOp E E) :=
  ec_exp_generator_mem ec_cone_isCP (fun _ hh => ec_isCP_step hΨ ha hh) ht

/-- If the trace vanishes on the range of `a`, then `exp(t a)` preserves the trace. -/
theorem ec_isTP_exp {a : ECOp E} (ha : ∀ X, tr (a X) = 0) (t : ℝ) :
    IsTP ((NormedSpace.exp ((t : ℂ) • a) : ECOp E) : SuperOp E E) := by
  intro X
  obtain ⟨hint, heq⟩ := ec_master a X t
  have h := (ac_tr_mul_intervalIntegral 1 hint).2
  simp only [one_mul, ha, intervalIntegral.integral_zero] at h
  rw [← heq, cf_tr_sub] at h
  exact sub_eq_zero.1 h

/-- **Lindblad; Gorini, Kossakowski and Sudarshan** (the direct part): the exponential of a generator
`G X + X G† + Ψ(X)` with `Ψ` completely positive and with trace zero on its range is a channel. -/
theorem ec_isChannel_exp {a Ψ : ECOp E} {G : E →L[ℂ] E} (hΨ : IsCP (Ψ : SuperOp E E))
    (ha : ∀ X, a X = G * X + X * star G + Ψ X) (htr : ∀ X, tr (a X) = 0) {t : ℝ} (ht : 0 ≤ t) :
    IsChannel ((NormedSpace.exp ((t : ℂ) • a) : ECOp E) : SuperOp E E) :=
  ⟨ec_isCP_exp_generator hΨ ha ht, ec_isTP_exp htr t⟩

omit [FiniteDimensional ℂ E] in
/-- A real multiple of a generator value in Lindblad form is again in Lindblad form. -/
theorem ec_smul_form (κ : ℝ) {G X Y Z : E →L[ℂ] E} (h : Y = G * X + X * star G + Z) :
    (κ : ℂ) • Y = ((κ : ℂ) • G) * X + X * star ((κ : ℂ) • G) + (κ : ℂ) • Z := by
  rw [h, star_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [smul_mul_assoc, mul_smul_comm, smul_add]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A multiple of an operator with trace zero has trace zero. -/
theorem ec_tr_smul_eq_zero (c : ℂ) {Y : E →L[ℂ] E} (h : tr Y = 0) : tr (c • Y) = 0 := by
  rw [cf_tr_smul, h, mul_zero]

end PassiveMemory
