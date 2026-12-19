-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Defs.CKG
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Heisenberg evolution in the eigenbasis

For a self-adjoint `H` on a finite-dimensional space, the eigenprojections `1{H = x}` vanish off the
(finite) spectrum and sum to the identity, and `e^{sH} 1{H = x} = e^{sx} 1{H = x}`. Hence
`e^{itH} K e^{-itH} = Σ_{x, y} e^{i(x - y)t} 1{H = x} K 1{H = y}`, a finite sum.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-! ## Eigenprojections -/

/-- The complex spectrum of an operator on a finite-dimensional space is finite. -/
theorem j2_finite_cspec (H : E →L[ℂ] E) : (spectrum ℂ H).Finite := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

omit [FiniteDimensional ℂ E] in
/-- An eigenprojection at a point off the spectrum vanishes. -/
theorem j2_eigProj_eq_zero (H : E →L[ℂ] E) {x : ℝ} (hx : x ∉ spectrum ℝ H) : eigProj H x = 0 := by
  calc eigProj H x = cfc (fun _ : ℝ => (0 : ℝ)) H :=
        cfc_congr fun y hy => by
          have hne : y ≠ x := fun h => hx (h ▸ hy)
          simp [hne]
    _ = 0 := cfc_const_zero ℝ H

/-- The eigenprojections are supported in the spectrum. -/
theorem j2_support_eigProj (H : E →L[ℂ] E) :
    Function.support (eigProj H) ⊆ ((finite_real_spectrum H).toFinset : Set ℝ) := by
  intro x hx
  rw [Set.Finite.coe_toFinset]
  by_contra h
  exact (Function.mem_support.1 hx) (j2_eigProj_eq_zero H h)

/-- The eigenprojections over the spectrum sum to the identity. -/
theorem j2_sum_eig {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) :
    ∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x = 1 := by
  calc ∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x
      = cfc (∑ x ∈ (finite_real_spectrum H).toFinset, fun y : ℝ => if y = x then (1 : ℝ) else 0) H :=
        (cfc_sum _ H _ (fun _ _ => continuousOn_spectrum _ _)).symm
    _ = cfc (fun _ : ℝ => (1 : ℝ)) H := by
        refine cfc_congr fun y hy => ?_
        simp [Finset.sum_apply, hy]
    _ = 1 := cfc_const_one ℝ H hH

omit [FiniteDimensional ℂ E] in
/-- The exponential of `s H` is the complex functional calculus of `z ↦ e^{s z}`. -/
theorem j2_exp_eq_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) :
    NormedSpace.exp (s • H) = cfc (fun z : ℂ => Complex.exp (s * z)) H := by
  have : IsStarNormal H := hH.isStarNormal
  rw [← CFC.complex_exp_eq_normedSpace_exp (a := s • H), ← cfc_comp_smul s Complex.exp H]
  rfl

omit [FiniteDimensional ℂ E] in
/-- On the eigenspace of `x`, the operator `z ↦ e^{s z}` of `H` acts as `e^{s x}`. -/
theorem j2_eig_cfc_complex {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) (z : ℂ)
    (hz : z ∈ spectrum ℂ H) :
    Complex.exp (s * z) * (((if z.re = x then (1 : ℝ) else 0 : ℝ)) : ℂ) =
      Complex.exp (s * x) * (((if z.re = x then (1 : ℝ) else 0 : ℝ)) : ℂ) := by
  have hz' : z = (z.re : ℂ) := hH.mem_spectrum_eq_re hz
  by_cases h : z.re = x
  · rw [hz', Complex.ofReal_re, h]
  · simp [h]

/-- `e^{s H}` times the eigenprojection of `x` is `e^{s x}` times that eigenprojection. -/
theorem j2_exp_mul_eig {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) :
    NormedSpace.exp (s • H) * eigProj H x = Complex.exp (s * x) • eigProj H x := by
  have : IsStarNormal H := hH.isStarNormal
  have hfin := j2_finite_cspec H
  rw [j2_exp_eq_cfc hH, eigProj, cfc_real_eq_complex _ hH,
    ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_const_mul _ _ H (hfin.continuousOn _)]
  exact cfc_congr fun z hz => j2_eig_cfc_complex hH s x z hz

/-- The eigenprojection of `x` times `e^{s H}` is `e^{s x}` times that eigenprojection. -/
theorem j2_eig_mul_exp {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℂ) (x : ℝ) :
    eigProj H x * NormedSpace.exp (s • H) = Complex.exp (s * x) • eigProj H x := by
  have : IsStarNormal H := hH.isStarNormal
  have hfin := j2_finite_cspec H
  rw [j2_exp_eq_cfc hH, eigProj, cfc_real_eq_complex _ hH,
    ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_const_mul _ _ H (hfin.continuousOn _)]
  exact cfc_congr fun z hz => (mul_comm _ _).trans (j2_eig_cfc_complex hH s x z hz)

/-! ## The expansion -/

/-- Every operator is the double sum of its eigenprojection blocks. -/
theorem j2_block_sum {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (X : E →L[ℂ] E) :
    X = ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
      eigProj H x * X * eigProj H y := by
  calc X = (∑ x ∈ (finite_real_spectrum H).toFinset, eigProj H x) * X *
        (∑ y ∈ (finite_real_spectrum H).toFinset, eigProj H y) := by
        rw [j2_sum_eig hH, one_mul, mul_one]
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]

/-- The Heisenberg evolution as a finite sum over the spectrum:
`S(t) = Σ_{x,y} e^{itx} e^{-ity} P_x S P_y`. -/
theorem j2_heis_expand {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (X : E →L[ℂ] E) (t : ℝ) :
    heis H X t = ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
      (Complex.exp (t * Complex.I * x) * Complex.exp (-(t * Complex.I) * y)) •
        (eigProj H x * X * eigProj H y) := by
  unfold heis
  conv_lhs => rw [j2_block_sum hH X]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc NormedSpace.exp ((t * Complex.I) • H) * (eigProj H x * X * eigProj H y) *
        NormedSpace.exp ((-(t * Complex.I)) • H)
      = (NormedSpace.exp ((t * Complex.I) • H) * eigProj H x) * X *
          (eigProj H y * NormedSpace.exp ((-(t * Complex.I)) • H)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [j2_exp_mul_eig hH, j2_eig_mul_exp hH]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring

/-- The phase of one block: `e^{itx} e^{-ity} = e^{i(x - y)t}`. -/
theorem j2_phase (t x y : ℝ) :
    Complex.exp (t * Complex.I * x) * Complex.exp (-(t * Complex.I) * y) =
      Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A double finite sum of eigenblocks equals the double sum over the spectrum. -/
theorem j2_finsum_block (H K : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) :
    ∑ᶠ (x : ℝ) (y : ℝ), c x y • (eigProj H x * K * eigProj H y) =
      ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
        c x y • (eigProj H x * K * eigProj H y) := by
  have hin : ∀ x, ∑ᶠ y : ℝ, c x y • (eigProj H x * K * eigProj H y) =
      ∑ y ∈ (finite_real_spectrum H).toFinset, c x y • (eigProj H x * K * eigProj H y) :=
    fun x => finsum_eq_sum_of_support_subset _ fun y hy => j2_support_eigProj H
      (Function.mem_support.2 fun h0 => Function.mem_support.1 hy (by simp [h0]))
  simp only [hin]
  exact finsum_eq_sum_of_support_subset _ fun x hx => j2_support_eigProj H
    (Function.mem_support.2 fun h0 => Function.mem_support.1 hx (by simp [h0]))

/-- Spectral expansion of the Heisenberg evolution: the eigenprojections of a self-adjoint `H` have
finite support, and `e^{itH} K e^{-itH} = Σ_{x, y} e^{i(x - y)t} 1{H = x} K 1{H = y}`. -/
theorem d56_heis_expand_pf (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    (Function.support (eigProj H)).Finite ∧
      ∀ (K : E →L[ℂ] E) (t : ℝ), heis H K t = ∑ᶠ (x : ℝ) (y : ℝ),
        Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) • (eigProj H x * K * eigProj H y) := by
  refine ⟨(Finset.finite_toSet _).subset (j2_support_eigProj H), fun K t => ?_⟩
  rw [j2_finsum_block, j2_heis_expand hH]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [j2_phase]

end PassiveMemory
