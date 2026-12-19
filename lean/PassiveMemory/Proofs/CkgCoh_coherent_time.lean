-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Proofs.SinhKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The time-domain form of the energy-basis coherent term

For a self-adjoint `H` with finitely many eigenvalues and the spectral expansion
`K(t) = Σ_{x, y} e^{i(x - y)t} 1{H = x} K 1{H = y}`, we prove
`(i/2) Σ_{x,y} tanh(β(x - y)/4) 1{H = x} K 1{H = y} = ∫_0^∞ (K(t) - K(-t)) / (β sinh(2πt/β)) dt`.

The difference `K(t) - K(-t)` has entries `2i sin((x - y)t) 1{H = x} K 1{H = y}`; the integral
passes through the finite sum, and the substitution `u = 2πt/β` reduces each scalar integral to
`∫_0^∞ sin(a u) / sinh u du = (π/2) tanh(π a/2)` at `a = β(x - y)/(2π)`.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- When the eigenprojections have finite support, the double finitary sum of the blocks
`c(x, y) 1{H = x} K 1{H = y}` is the finite double sum over that support. -/
theorem j3_finsum_eq (H K : E →L[ℂ] E) (hfin : (Function.support (eigProj H)).Finite)
    (c : ℝ → ℝ → ℂ) :
    ∑ᶠ (x : ℝ) (y : ℝ), c x y • (eigProj H x * K * eigProj H y) =
      ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset, c x y • (eigProj H x * K * eigProj H y) := by
  have hP : ∀ x, x ∉ (hfin.toFinset : Set ℝ) → eigProj H x = 0 := fun x hx => by
    simpa using hx
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    by_contra h
    exact hy (by simp [hP y h])
  · intro x hx
    by_contra h
    exact hx (by simp [hP x h])

/-- `e^{iθ} - e^{-iθ} = 2i sin θ`. -/
theorem j3_exp_sub (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
/-- The weighted difference `k (K(t) - K(-t))` as a finite double sum of the blocks
`2 k sin((x - y)t) i 1{H = x} K 1{H = y}`. -/
theorem j3_integrand_eq (H : E →L[ℂ] E) (hfin : (Function.support (eigProj H)).Finite)
    (hexp : ∀ (K : E →L[ℂ] E) (t : ℝ), heis H K t = ∑ᶠ (x : ℝ) (y : ℝ),
      Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) • (eigProj H x * K * eigProj H y))
    (K : E →L[ℂ] E) (k t : ℝ) :
    ((k : ℝ) : ℂ) • (heis H K t - heis H K (-t)) =
      ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        ((k * (2 * Real.sin ((x - y) * t)) : ℝ) : ℂ) •
          (Complex.I • (eigProj H x * K * eigProj H y)) := by
  rw [hexp K t, hexp K (-t)]
  simp only [j3_finsum_eq H K hfin]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_smul, smul_smul, smul_smul, show ((x - y) * -t : ℝ) = -((x - y) * t) by ring,
    j3_exp_sub]
  congr 1
  push_cast
  ring

/-- Pointwise rewriting of the kernel for the substitution `u = 2πt/β`. -/
theorem j3_kernel_eq (β d : ℝ) (hβ : 0 < β) (t : ℝ) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (2 * Real.sin (d * t)) =
      2 / β * (Real.sin (d * β / (2 * Real.pi) * (2 * Real.pi / β * t)) /
        Real.sinh (2 * Real.pi / β * t)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hβ' : β ≠ 0 := hβ.ne'
  have harg : d * β / (2 * Real.pi) * (2 * Real.pi / β * t) = d * t := by
    field_simp
  rw [harg, show 2 * Real.pi / β * t = 2 * Real.pi * t / β by ring]
  ring

/-- The change of variables `u = 2πt/β` in the sine-over-sinh integral. -/
theorem j3_change_var (β d : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t => Real.sin (d * β / (2 * Real.pi) * (2 * Real.pi / β * t)) /
        Real.sinh (2 * Real.pi / β * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.sin (d * β / (2 * Real.pi) * (2 * Real.pi / β * t)) /
          Real.sinh (2 * Real.pi / β * t) =
        (2 * Real.pi / β)⁻¹ * (Real.pi / 2 * Real.tanh (Real.pi * (d * β / (2 * Real.pi)) / 2)) := by
  have hb : 0 < 2 * Real.pi / β := by positivity
  constructor
  · have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u => Real.sin (d * β / (2 * Real.pi) * u) / Real.sinh u) 0 hb).mpr
    rw [mul_zero] at h
    exact h (sinhKernel_integrable _)
  · have h := integral_comp_mul_left_Ioi
      (fun u => Real.sin (d * β / (2 * Real.pi) * u) / Real.sinh u) 0 hb
    rw [mul_zero, sinhKernel_integral, smul_eq_mul] at h
    exact h

/-- The scalar kernel integral:
`∫_0^∞ 2 sin(d t) / (β sinh(2πt/β)) dt = (1/2) tanh(β d / 4)`, with integrability. -/
theorem j3_scalar (β d : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (2 * Real.sin (d * t)))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (2 * Real.sin (d * t)) =
        1 / 2 * Real.tanh (β * d / 4) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hβ' : β ≠ 0 := hβ.ne'
  have hfun : (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (2 * Real.sin (d * t))) =
      fun t => 2 / β * (Real.sin (d * β / (2 * Real.pi) * (2 * Real.pi / β * t)) /
        Real.sinh (2 * Real.pi / β * t)) := funext (j3_kernel_eq β d hβ)
  obtain ⟨hi, hv⟩ := j3_change_var β d hβ
  rw [hfun]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv,
    show Real.pi * (d * β / (2 * Real.pi)) / 2 = β * d / 4 by field_simp; ring]
  field_simp

omit [FiniteDimensional ℂ E] in
/-- One block of the time integral: integrability and value. -/
theorem j3_term_integral (β d : ℝ) (hβ : 0 < β) (V : E →L[ℂ] E) :
    Integrable (fun t => (((β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (2 * Real.sin (d * t)) :
        ℝ) : ℂ) • V) (volume.restrict (Set.Ioi 0)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (((β * Real.sinh (2 * Real.pi * t / β))⁻¹ *
          (2 * Real.sin (d * t)) : ℝ) : ℂ) • V =
        ((1 / 2 * Real.tanh (β * d / 4) : ℝ) : ℂ) • V := by
  obtain ⟨hi, hv⟩ := j3_scalar β d hβ
  refine ⟨hi.ofReal.smul_const V, ?_⟩
  rw [integral_smul_const, integral_complex_ofReal, hv]

/-- The time-domain form of the energy-basis coherent term:
`(i/2) Σ_{x,y} tanh(β(x - y)/4) 1{H = x} K 1{H = y} = ∫_0^∞ (K(t) - K(-t)) / (β sinh(2πt/β)) dt`,
given the finite spectral expansion of the Heisenberg evolution `K(t)`. -/
theorem d56_coherent_time_pf (H : E →L[ℂ] E) (β : ℝ) (hβ : 0 < β)
    (hfin : (Function.support (eigProj H)).Finite)
    (hexp : ∀ (K : E →L[ℂ] E) (t : ℝ), heis H K t = ∑ᶠ (x : ℝ) (y : ℝ),
      Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) • (eigProj H x * K * eigProj H y))
    (K : E →L[ℂ] E) :
    (Complex.I / 2) • ∑ᶠ (x : ℝ) (y : ℝ),
        (Real.tanh (β * (x - y) / 4) : ℂ) • (eigProj H x * K * eigProj H y) =
      ∫ t in Set.Ioi (0 : ℝ), (((β * Real.sinh (2 * Real.pi * t / β))⁻¹ : ℝ) : ℂ) •
        (heis H K t - heis H K (-t)) := by
  simp only [j3_integrand_eq H hfin hexp K, j3_finsum_eq H K hfin]
  rw [integral_finsetSum]
  swap
  · intro x _
    exact integrable_finsetSum _ fun y _ => (j3_term_integral β (x - y) hβ _).1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum]
  swap
  · intro y _
    exact (j3_term_integral β (x - y) hβ _).1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(j3_term_integral β (x - y) hβ _).2, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

end PassiveMemory
