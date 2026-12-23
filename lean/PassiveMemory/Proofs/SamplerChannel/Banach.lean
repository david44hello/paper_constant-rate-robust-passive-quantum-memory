-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Exponentials in a closed cone of a Banach algebra

Let `P` be a closed convex cone in a complex Banach algebra that contains `1` and is stable under
products. If `1 + h (a + h q)` lies in `P` for all `h ≥ 0`, then `exp(t a)` lies in `P` for `t ≥ 0`:
`exp(t (a + h q)) = e^{-t/h} exp((t/h) (1 + h (a + h q)))` lies in `P`, and `h → 0`.
The second part is the integrated evolution equation of `exp(t a)` for a bounded operator `a`.
-/

public section

namespace PassiveMemory

open MeasureTheory Filter

section Cone

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- A closed convex cone that contains `1` and is stable under products. -/
structure ECCone (P : Set 𝔸) : Prop where
  one : 1 ∈ P
  mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P
  add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P
  smul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, (c : ℂ) • x ∈ P
  closed : IsClosed P

/-- The exponential of an element of the cone lies in the cone. -/
theorem ec_exp_mem {P : Set 𝔸} (hP : ECCone P) {x : 𝔸} (hx : x ∈ P) : NormedSpace.exp x ∈ P := by
  have hzero : (0 : 𝔸) ∈ P := by simpa using hP.smul 0 le_rfl 1 hP.one
  have hpow : ∀ m : ℕ, x ^ m ∈ P := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact hP.one
    | succ m ih => rw [pow_succ]; exact hP.mul _ ih _ hx
  refine hP.closed.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x)
    (Eventually.of_forall fun s => ?_)
  refine Finset.sum_induction _ (· ∈ P) (fun a b ha hb => hP.add a ha b hb) hzero fun m _ => ?_
  have h := hP.smul ((m.factorial : ℝ))⁻¹ (by positivity) _ (hpow m)
  simpa using h

/-- Subtraction of a real multiple of the identity multiplies the exponential by a real factor. -/
theorem ec_exp_sub_smul_one (x : 𝔸) (c : ℝ) :
    NormedSpace.exp (x - (c : ℂ) • (1 : 𝔸)) = ((Real.exp (-c) : ℝ) : ℂ) • NormedSpace.exp x := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  have h1 : NormedSpace.exp ((-(c : ℂ)) • (1 : 𝔸)) = ((Real.exp (-c) : ℝ) : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp,
      Complex.ofReal_neg]
  rw [sub_eq_add_neg, ← neg_smul, NormedSpace.exp_add_of_commute
    ((Commute.one_right x).smul_right _), h1, mul_smul_comm, mul_one]

/-- For `h > 0` the exponential of `t (a + h q)` lies in the cone. -/
theorem ec_exp_corrected_mem {P : Set 𝔸} (hP : ECCone P) {a q : 𝔸}
    (hstep : ∀ h : ℝ, 0 ≤ h → 1 + (h : ℂ) • (a + (h : ℂ) • q) ∈ P) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) : NormedSpace.exp ((t : ℂ) • (a + (h : ℂ) • q)) ∈ P := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have he : (t : ℂ) • (a + (h : ℂ) • q) =
      ((t / h : ℝ) : ℂ) • (1 + (h : ℂ) • (a + (h : ℂ) • q)) - ((t / h : ℝ) : ℂ) • (1 : 𝔸) := by
    rw [smul_add (((t / h : ℝ) : ℂ)), add_sub_cancel_left, smul_smul, Complex.ofReal_div,
      div_mul_cancel₀ _ hh']
  rw [he, ec_exp_sub_smul_one]
  exact hP.smul _ (Real.exp_pos _).le _
    (ec_exp_mem hP (hP.smul _ (div_nonneg ht hh.le) _ (hstep h hh.le)))

/-- If all the Euler steps `1 + h (a + h q)` lie in the cone, then `exp(t a)` lies in the cone for
`t ≥ 0`. -/
theorem ec_exp_generator_mem {P : Set 𝔸} (hP : ECCone P) {a q : 𝔸}
    (hstep : ∀ h : ℝ, 0 ≤ h → 1 + (h : ℂ) • (a + (h : ℂ) • q) ∈ P) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp ((t : ℂ) • a) ∈ P := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  have hcont : Continuous fun h : ℝ => NormedSpace.exp ((t : ℂ) • (a + (h : ℂ) • q)) :=
    NormedSpace.exp_continuous.comp (by fun_prop)
  have hlim := (hcont.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hlim
  exact hP.closed.mem_of_tendsto hlim (Eventually.of_forall fun m =>
    ec_exp_corrected_mem hP hstep ht (Nat.one_div_pos_of_nat (α := ℝ)))

end Cone

section Evolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The orbit `u ↦ exp(u a) x` has the derivative `a (exp(t a) x)` at `t`. -/
theorem ec_hasDerivAt_exp (a : V →L[ℂ] V) (x : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • a) x)
      (a (NormedSpace.exp ((t : ℂ) • a) x)) t := by
  have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • a))
      (a * NormedSpace.exp ((t : ℂ) • a)) (t : ℂ) := hasDerivAt_exp_smul_const' a (t : ℂ)
  have h2 := h1.scomp (𝕜 := ℝ) t Complex.ofRealCLM.hasDerivAt
  have h3 := (((ContinuousLinearMap.apply ℂ V x).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h2
  simpa using! h3

/-- The evolution equation of `exp(t a)` in integrated form. -/
theorem ec_master (a : V →L[ℂ] V) (x : V) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => a (NormedSpace.exp ((u : ℂ) • a) x)) volume 0 t ∧
      NormedSpace.exp ((t : ℂ) • a) x - x =
        ∫ u in (0 : ℝ)..t, a (NormedSpace.exp ((u : ℂ) • a) x) := by
  have hcont : Continuous fun u : ℝ => NormedSpace.exp ((u : ℂ) • a) x :=
    continuous_iff_continuousAt.2 fun u => (ec_hasDerivAt_exp a x u).continuousAt
  have hint : IntervalIntegrable (fun u : ℝ => a (NormedSpace.exp ((u : ℂ) • a) x)) volume 0 t :=
    (a.continuous.comp hcont).intervalIntegrable 0 t
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ec_hasDerivAt_exp a x u) hint,
    Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

end Evolution

end PassiveMemory
