-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.SamplerChannel.Banach
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.AmpliationChannels
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The closed cone of completely positive maps

The completely positive maps on a finite-dimensional operator algebra form a closed convex cone that
is stable under composition and integrals. So the exponentials of `Banach.lean` apply to it.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace ComplexOrder
open MeasureTheory Filter

/-- The Banach algebra of continuous superoperators on `E`. -/
abbrev ECOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Type _ :=
  (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The matrix element `⟨v, (T ⊗ id_R)(X) v⟩` as a continuous linear functional of the
superoperator `T`. -/
noncomputable def ec_quad (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (v : E ⊗[ℂ] R) : ECOp E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => ⟪v, ampl (T : SuperOp E E) R X v⟫_ℂ
      map_add' := fun S T => by
        rw [ContinuousLinearMap.toLinearMap_add, ampl_add_left, _root_.add_apply, inner_add_right]
      map_smul' := fun c T => by
        rw [ContinuousLinearMap.toLinearMap_smul, ampl_smul_left, _root_.smul_apply,
          inner_smul_right, RingHom.id_apply, smul_eq_mul] }

/-- The value of `ec_quad`. -/
theorem ec_quad_apply (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (v : E ⊗[ℂ] R) (T : ECOp E) :
    ec_quad R X v T = ⟪v, ampl (T : SuperOp E E) R X v⟫_ℂ := rfl

/-- An operator is positive if all its diagonal matrix elements are nonnegative. -/
theorem ec_isPositive_of_quad {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {T : G →L[ℂ] G} (h : ∀ v, 0 ≤ ⟪v, T v⟫_ℂ) : T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro v
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (h v)
  have h3 : ⟪v, T v⟫_ℂ = ((⟪v, T v⟫_ℂ).re : ℂ) := Complex.ext rfl h2.symm
  have h4 : ⟪T v, v⟫_ℂ = ((⟪v, T v⟫_ℂ).re : ℂ) := by
    rw [← inner_conj_symm, h3, Complex.conj_ofReal, Complex.ofReal_re]
  rw [h4]
  exact ⟨rfl, h1⟩

/-- A superoperator is completely positive if and only if all the functionals `ec_quad` at positive
operators are nonnegative on it. -/
theorem ec_isCP_iff_quad {T : ECOp E} : IsCP (T : SuperOp E E) ↔
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), X.IsPositive → ∀ v, 0 ≤ ec_quad R X v T :=
  ⟨fun h R _ _ _ X hX v => (h R X hX).inner_nonneg_right v,
    fun h R _ _ _ X hX => ec_isPositive_of_quad fun v => h R X hX v⟩

/-- A nonnegative multiple of a completely positive map is completely positive. -/
theorem ec_isCP_smul {Φ : SuperOp E E} (hΦ : IsCP Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCP ((c : ℂ) • Φ) := by
  intro R _ _ _ X hX
  rw [ampl_smul_left]
  exact (hΦ R X hX).smul_of_nonneg (Complex.zero_le_real.2 hc)

/-- A limit of completely positive maps is completely positive. -/
theorem ec_isCP_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f : α → ECOp E} {T : ECOp E}
    (hf : Tendsto f l (nhds T)) (h : ∀ x, IsCP (f x : SuperOp E E)) : IsCP (T : SuperOp E E) := by
  refine ec_isCP_iff_quad.2 fun R _ _ _ X hX v => ?_
  exact ge_of_tendsto' (((ec_quad R X v).continuous.tendsto T).comp hf)
    fun x => ec_isCP_iff_quad.1 (h x) R X hX v

/-- An integral of completely positive maps is completely positive. -/
theorem ec_isCP_integral {f : ℝ → ECOp E} (hf : Integrable f)
    (h : ∀ ω, IsCP (f ω : SuperOp E E)) : IsCP ((∫ ω, f ω : ECOp E) : SuperOp E E) := by
  refine ec_isCP_iff_quad.2 fun R _ _ _ X hX v => ?_
  have h1 : ∫ ω, ec_quad R X v (f ω) = ec_quad R X v (∫ ω, f ω) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := ECOp E) (Fₗ := ℂ) (ec_quad R X v) hf
  rw [← h1]
  exact integral_nonneg fun ω => ec_isCP_iff_quad.1 (h ω) R X hX v

/-- The completely positive maps form a closed convex cone that contains the identity and is stable
under composition. -/
theorem ec_cone_isCP : ECCone {T : ECOp E | IsCP (T : SuperOp E E)} where
  one := isCP_id
  mul _ hx _ hy := IsCP.comp hx hy
  add _ hx _ hy := IsCP.add hx hy
  smul _ hc _ hx := ec_isCP_smul hx hc
  closed := IsSeqClosed.isClosed fun _ _ hf hlim => ec_isCP_of_tendsto hlim hf

end PassiveMemory
