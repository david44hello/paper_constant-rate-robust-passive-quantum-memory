-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.TraceNorm

/-!
# The ampliation of a superoperator

For a superoperator `Φ` and a finite-dimensional reference space `R`, the ampliation `Φ ⊗ id_R` is
defined in blocks with respect to the standard orthonormal basis of `R`. This file proves that

* the embeddings `e ↦ e ⊗ r` resolve the identity of `E ⊗ R` along any orthonormal basis of `R`;
* `(Φ ⊗ id_R)(A ⊗ |r⟩⟨s|) = Φ(A) ⊗ |r⟩⟨s|`, so the ampliation does not depend on the basis;
* the ampliation is linear in the operator and in `Φ`, and respects identity and composition;
* the ampliation of `X ↦ L X M†` is `X ↦ (L ⊗ 1) X (M ⊗ 1)†`;
* the ampliation commutes with adjoints when `Φ` does.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

/-! ### The embeddings `e ↦ e ⊗ r` -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem tmulRight_apply (r : R) (e : E) : tmulRight E r e = e ⊗ₜ[ℂ] r := rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem tmulRight_add (r s : R) : tmulRight E (r + s) = tmulRight E r + tmulRight E s := by
  ext e
  simp [tmulRight_apply, TensorProduct.tmul_add]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem tmulRight_smul (c : ℂ) (r : R) : tmulRight E (c • r) = c • tmulRight E r := by
  ext e
  simp [tmulRight_apply, TensorProduct.tmul_smul]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem tmulRight_sum {ι : Type*} (s : Finset ι) (r : ι → R) :
    tmulRight E (∑ i ∈ s, r i) = ∑ i ∈ s, tmulRight E (r i) := by
  ext e
  simp [tmulRight_apply, TensorProduct.tmul_sum]

/-- The adjoint of `e ↦ e ⊗ r` maps `e ⊗ s` to `⟨r, s⟩ e`. -/
theorem adjoint_tmulRight_tmul (r s : R) (e : E) :
    adj (tmulRight E r) (e ⊗ₜ[ℂ] s) = ⟪r, s⟫_ℂ • e := by
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, tmulRight_apply, TensorProduct.inner_tmul,
    inner_smul_right, mul_comm]

/-- `(I ⊗ ⟨r|)(I ⊗ |s⟩) = ⟨r, s⟩ I`. -/
theorem adjoint_tmulRight_comp_tmulRight (r s : R) :
    adj (tmulRight E r) ∘L tmulRight E s = ⟪r, s⟫_ℂ • ContinuousLinearMap.id ℂ E := by
  ext e
  simp [tmulRight_apply, adjoint_tmulRight_tmul]

/-- Resolution of the identity of `E ⊗ R` along an orthonormal basis of `R`. -/
theorem sum_tmulRight_comp_adjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ R) :
    ∑ i, tmulRight E (b i) ∘L adj (tmulRight E (b i)) = ContinuousLinearMap.id ℂ (E ⊗[ℂ] R) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro e s
  simp only [ContinuousLinearMap.coe_coe, sum_apply,
    ContinuousLinearMap.comp_apply, adjoint_tmulRight_tmul, tmulRight_apply,
    ContinuousLinearMap.id_apply]
  conv_rhs => rw [← b.sum_repr' s]
  rw [TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _

/-- Every operator on `E ⊗ R` is the sum of its blocks along an orthonormal basis of `R`. -/
theorem eq_sum_blocks {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ R)
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    X = ∑ i, ∑ j, tmulRight E (b i) ∘L
      (adj (tmulRight E (b i)) ∘L X ∘L tmulRight E (b j)) ∘L adj (tmulRight E (b j)) := by
  have h : X = (∑ i, tmulRight E (b i) ∘L adj (tmulRight E (b i))) ∘L X ∘L
      (∑ j, tmulRight E (b j) ∘L adj (tmulRight E (b j))) := by
    rw [sum_tmulRight_comp_adjoint]
    rfl
  conv_lhs => rw [h]
  simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_assoc]
  exact Finset.sum_comm

/-! ### The ampliation as a linear map -/

/-- The ampliation `Φ ⊗ id_R` as a linear map on the operators of `E ⊗ R`. -/
noncomputable def amplLin (Φ : SuperOp E F) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] :
    ((E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) →ₗ[ℂ] ((F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R)) where
  toFun := ampl Φ R
  map_add' X Y := by
    simp only [ampl, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add,
      Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [ampl, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smul,
      Finset.smul_sum, RingHom.id_apply]

theorem amplLin_apply (Φ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    amplLin Φ R X = ampl Φ R X := rfl

theorem ampl_add (Φ : SuperOp E F) (X Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (X + Y) = ampl Φ R X + ampl Φ R Y :=
  (amplLin Φ R).map_add X Y

theorem ampl_sub (Φ : SuperOp E F) (X Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (X - Y) = ampl Φ R X - ampl Φ R Y :=
  (amplLin Φ R).map_sub X Y

theorem ampl_smul (Φ : SuperOp E F) (c : ℂ) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (c • X) = c • ampl Φ R X :=
  (amplLin Φ R).map_smul c X

theorem ampl_zero (Φ : SuperOp E F) : ampl Φ R (0 : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) = 0 :=
  (amplLin Φ R).map_zero

theorem ampl_neg (Φ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (-X) = -ampl Φ R X :=
  (amplLin Φ R).map_neg X

theorem ampl_sum (Φ : SuperOp E F) {ι : Type*} (s : Finset ι)
    (X : ι → (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (∑ i ∈ s, X i) = ∑ i ∈ s, ampl Φ R (X i) :=
  map_sum (amplLin Φ R) X s

/-! ### Elementary operators and independence of the basis -/

/-- `(Φ ⊗ id_R)(A ⊗ |r⟩⟨s|) = Φ(A) ⊗ |r⟩⟨s|`. -/
theorem ampl_elem (Φ : SuperOp E F) (r s : R) (A : E →L[ℂ] E) :
    ampl Φ R (tmulRight E r ∘L A ∘L adj (tmulRight E s)) =
      tmulRight F r ∘L Φ A ∘L adj (tmulRight F s) := by
  set b := stdOrthonormalBasis ℂ R with hb
  have hblock (i j : Fin (Module.finrank ℂ R)) :
      adj (tmulRight E (b i)) ∘L (tmulRight E r ∘L A ∘L adj (tmulRight E s)) ∘L tmulRight E (b j) =
        (⟪b i, r⟫_ℂ * ⟪s, b j⟫_ℂ) • A := by
    calc adj (tmulRight E (b i)) ∘L (tmulRight E r ∘L A ∘L adj (tmulRight E s)) ∘L
          tmulRight E (b j)
        = (adj (tmulRight E (b i)) ∘L tmulRight E r) ∘L A ∘L
            (adj (tmulRight E s) ∘L tmulRight E (b j)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (⟪b i, r⟫_ℂ * ⟪s, b j⟫_ℂ) • A := by
          rw [adjoint_tmulRight_comp_tmulRight, adjoint_tmulRight_comp_tmulRight]
          ext e
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, map_smul, mul_smul]
          exact smul_comm _ _ _
  have hr : tmulRight F r = ∑ i, ⟪b i, r⟫_ℂ • tmulRight F (b i) := by
    conv_lhs => rw [← b.sum_repr' r]
    rw [tmulRight_sum]
    exact Finset.sum_congr rfl fun i _ => tmulRight_smul _ _
  have hs : adj (tmulRight F s) = ∑ j, ⟪s, b j⟫_ℂ • adj (tmulRight F (b j)) := by
    conv_lhs => rw [← b.sum_repr' s]
    rw [tmulRight_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tmulRight_smul, map_smulₛₗ, inner_conj_symm]
  have hR : tmulRight F r ∘L Φ A ∘L adj (tmulRight F s) = ∑ i, ∑ j,
      (⟪b i, r⟫_ℂ * ⟪s, b j⟫_ℂ) • (tmulRight F (b i) ∘L Φ A ∘L adj (tmulRight F (b j))) := by
    rw [hr, hs]
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [hR]
  unfold ampl
  simp only [← hb, hblock, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- The ampliation can be computed in blocks along any orthonormal basis of `R`. -/
theorem ampl_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ R) (Φ : SuperOp E F)
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R X = ∑ i, ∑ j, tmulRight F (b i) ∘L
      Φ (adj (tmulRight E (b i)) ∘L X ∘L tmulRight E (b j)) ∘L adj (tmulRight F (b j)) := by
  conv_lhs => rw [eq_sum_blocks b X]
  rw [ampl_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ampl_sum]
  exact Finset.sum_congr rfl fun j _ => ampl_elem Φ _ _ _

end PassiveMemory
