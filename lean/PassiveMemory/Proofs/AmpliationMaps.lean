-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Ampliation

/-!
# Algebra of ampliations, the partial trace and trace duality

The ampliation `Φ ⊗ id_R` is linear in `Φ` and respects the identity and composition. The ampliation
of `X ↦ L X M†` is `Y ↦ (L ⊗ 1) Y (M ⊗ 1)†`. The partial trace over the reference space gives the
marginal of an operator on `E ⊗ R`, and it commutes with ampliations. Trace duality of two
superoperators passes to their ampliations. Finally, completely positive and trace-preserving
superoperators are closed under the usual operations.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

/-! ### Auxiliary facts on traces and sandwiches -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The trace of a finite sum is the sum of the traces. -/
theorem am_tr_sum {ι : Type*} (s : Finset ι) (X : ι → E →L[ℂ] E) :
    tr (∑ i ∈ s, X i) = ∑ i ∈ s, tr (X i) := by
  classical
  refine Finset.induction_on s (by simp [tr]) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi, cf_tr_add, ih]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- The superoperator `sandwich L M` maps `X` to `L X M†`. -/
theorem am_sandwich_apply (L M : E →L[ℂ] F) (X : E →L[ℂ] E) :
    sandwich L M X = L ∘L X ∘L adj M := rfl

/-! ### Linearity in the superoperator -/

theorem ampl_add_left (Φ Ψ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (Φ + Ψ) R X = ampl Φ R X + ampl Ψ R X := by
  simp only [ampl, LinearMap.add_apply, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, Finset.sum_add_distrib]

theorem ampl_sub_left (Φ Ψ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (Φ - Ψ) R X = ampl Φ R X - ampl Ψ R X := by
  simp only [ampl, LinearMap.sub_apply, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, Finset.sum_sub_distrib]

theorem ampl_smul_left (c : ℂ) (Φ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (c • Φ) R X = c • ampl Φ R X := by
  rw [← ampl_smul]
  simp only [ampl, LinearMap.smul_apply, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, map_smul]

theorem ampl_zero_left (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : ampl (0 : SuperOp E F) R X = 0 := by
  simp only [ampl, LinearMap.zero_apply, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, Finset.sum_const_zero]

theorem ampl_sum_left {ι : Type*} (s : Finset ι) (Φ : ι → SuperOp E F)
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (∑ i ∈ s, Φ i) R X = ∑ i ∈ s, ampl (Φ i) R X := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, ampl_zero_left]) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi, ampl_add_left, ih]

/-! ### Identity and composition -/

/-- The ampliation of the identity superoperator is the identity. -/
theorem ampl_id (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : ampl (LinearMap.id : SuperOp E E) R X = X := by
  rw [ampl_eq_sum (stdOrthonormalBasis ℂ R)]
  exact (eq_sum_blocks (stdOrthonormalBasis ℂ R) X).symm

/-- The ampliation of a composition is the composition of the ampliations. -/
theorem ampl_comp (Ψ : SuperOp F G) (Φ : SuperOp E F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (Ψ ∘ₗ Φ) R X = ampl Ψ R (ampl Φ R X) := by
  rw [ampl_eq_sum (stdOrthonormalBasis ℂ R) Φ X, ampl_sum,
    ampl_eq_sum (stdOrthonormalBasis ℂ R) (Ψ ∘ₗ Φ) X]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ampl_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ampl_elem]
  rfl

/-! ### Sandwiches -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ R] in
/-- `(L ⊗ 1)(e ⊗ r) = (L e) ⊗ r`, as an identity of operators. -/
theorem rTensor_comp_tmulRight (L : E →L[ℂ] F) (r : R) :
    L.rTensor R ∘L tmulRight E r = tmulRight F r ∘L L := by
  ext e
  simp only [ContinuousLinearMap.comp_apply, tmulRight_apply, ContinuousLinearMap.rTensor_tmul]

/-- `(I ⊗ ⟨r|)(X ⊗ 1) = X (I ⊗ ⟨r|)`. -/
theorem am_adjoint_tmulRight_comp_rTensor (X : E →L[ℂ] F) (r : R) :
    adj (tmulRight F r) ∘L X.rTensor R = X ∘L adj (tmulRight E r) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have h := congrArg adj (rTensor_comp_tmulRight (adj X) r)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_rTensor, ContinuousLinearMap.adjoint_adjoint] at h

/-- The ampliation of `X ↦ L X M†` is `Y ↦ (L ⊗ 1) Y (M ⊗ 1)†`. -/
theorem ampl_sandwich (L M : E →L[ℂ] F) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (sandwich L M) R Y = L.rTensor R ∘L Y ∘L adj (M.rTensor R) := by
  set b := stdOrthonormalBasis ℂ R
  have hM (c) : adj M ∘L adj (tmulRight F (b c)) =
      adj (tmulRight E (b c)) ∘L adj (M.rTensor R) := by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      rTensor_comp_tmulRight]
  calc ampl (sandwich L M) R Y
      = L.rTensor R ∘L (∑ a, tmulRight E (b a) ∘L adj (tmulRight E (b a))) ∘L Y ∘L
          (∑ c, tmulRight E (b c) ∘L adj (tmulRight E (b c))) ∘L adj (M.rTensor R) := by
        rw [ampl_eq_sum b]
        simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        simp only [am_sandwich_apply, ContinuousLinearMap.comp_assoc]
        rw [hM c, ← ContinuousLinearMap.comp_assoc (tmulRight F (b a)) L,
          ← rTensor_comp_tmulRight L (b a)]
        simp only [ContinuousLinearMap.comp_assoc]
    _ = L.rTensor R ∘L Y ∘L adj (M.rTensor R) := by
        simp only [sum_tmulRight_comp_adjoint, ContinuousLinearMap.id_comp]

/-! ### The partial trace over the reference space -/

/-- The partial trace over the reference space: `Tr_R Y = Σ_a (I ⊗ ⟨a|) Y (I ⊗ |a⟩)`. -/
noncomputable def ptr (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : E →L[ℂ] E :=
  ∑ a, adj (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L Y ∘L
    tmulRight E (stdOrthonormalBasis ℂ R a)

/-- The trace on `E ⊗ R` is the sum of the traces of the diagonal blocks. -/
theorem am_tr_eq_sum (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr Z = ∑ a, tr (adj (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L Z ∘L
      tmulRight E (stdOrthonormalBasis ℂ R a)) := by
  conv_lhs => rw [← ContinuousLinearMap.comp_id Z,
    ← sum_tmulRight_comp_adjoint (E := E) (stdOrthonormalBasis ℂ R)]
  rw [ContinuousLinearMap.comp_finsetSum, am_tr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ContinuousLinearMap.comp_assoc, tr_comp_comm]

/-- The partial trace is the marginal: `Tr((X ⊗ 1) Y) = Tr(X Tr_R Y)`. -/
theorem tr_rTensor_mul (X : E →L[ℂ] E) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr (X.rTensor R * Y) = tr (X * ptr Y) := by
  rw [am_tr_eq_sum (X.rTensor R * Y), ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ptr,
    ContinuousLinearMap.comp_finsetSum, am_tr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (adj _) (X.rTensor R), am_adjoint_tmulRight_comp_rTensor,
    ContinuousLinearMap.comp_assoc]

theorem tr_ptr (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : tr (ptr Y) = tr Y := by
  rw [am_tr_eq_sum Y, ptr, am_tr_sum]

/-- The partial trace is additive over finite sums. -/
theorem am_ptr_sum {ι : Type*} (s : Finset ι) (Y : ι → (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ptr (∑ i ∈ s, Y i) = ∑ i ∈ s, ptr (Y i) := by
  simp only [ptr, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  exact Finset.sum_comm

/-- The partial trace of `W ⊗ |r⟩⟨s|` is `⟨s, r⟩ W`. -/
theorem am_ptr_elem (r s : R) (W : E →L[ℂ] E) :
    ptr (tmulRight E r ∘L W ∘L adj (tmulRight E s)) = ⟪s, r⟫_ℂ • W := by
  rw [ptr]
  set b := stdOrthonormalBasis ℂ R
  have h (c : Fin (Module.finrank ℂ R)) :
      adj (tmulRight E (b c)) ∘L (tmulRight E r ∘L W ∘L adj (tmulRight E s)) ∘L
        tmulRight E (b c) = (⟪s, b c⟫_ℂ * ⟪b c, r⟫_ℂ) • W := by
    calc _ = (adj (tmulRight E (b c)) ∘L tmulRight E r) ∘L W ∘L
          (adj (tmulRight E s) ∘L tmulRight E (b c)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by
          rw [adjoint_tmulRight_comp_tmulRight, adjoint_tmulRight_comp_tmulRight]
          ext e
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, map_smul, mul_smul]
  simp only [h, ← Finset.sum_smul, OrthonormalBasis.sum_inner_mul_inner]

/-- The partial trace commutes with ampliations: `Tr_R ((Φ ⊗ id)(Y)) = Φ(Tr_R Y)`. -/
theorem ptr_ampl (Φ : SuperOp E F) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ptr (ampl Φ R Y) = Φ (ptr Y) := by
  rw [ampl_eq_sum (stdOrthonormalBasis ℂ R)]
  conv_rhs => rw [eq_sum_blocks (stdOrthonormalBasis ℂ R) Y]
  simp only [am_ptr_sum, am_ptr_elem, map_sum, map_smul]

/-- The marginal of `(Φ ⊗ id)(Y)` is `Φ` of the marginal of `Y`. -/
theorem tr_rTensor_mul_ampl (Φ : SuperOp E F) (X : F →L[ℂ] F)
    (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr (X.rTensor R * ampl Φ R Y) = tr (X * Φ (ptr Y)) := by
  rw [tr_rTensor_mul, ptr_ampl]

/-- The partial trace of a positive operator is positive. -/
theorem ptr_isPositive {Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)} (hY : Y.IsPositive) :
    (ptr Y).IsPositive := by
  rw [ptr]
  exact ContinuousLinearMap.isPositive_sum _ fun a _ => hY.adjoint_conj _

/-! ### Trace duality -/

/-- Cyclicity: `Tr(Z (A ⊗ |r⟩⟨s|)) = Tr((I ⊗ ⟨s|) Z (I ⊗ |r⟩) A)`. -/
theorem am_tr_comp_elem (Z : (F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R)) (r s : R) (A : F →L[ℂ] F) :
    tr (Z ∘L tmulRight F r ∘L A ∘L adj (tmulRight F s)) =
      tr ((adj (tmulRight F s) ∘L Z ∘L tmulRight F r) * A) := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    tr_comp_comm (Z ∘L tmulRight F r ∘L A) (adj (tmulRight F s))

/-- Cyclicity: `Tr((B ⊗ |r⟩⟨s|) Y) = Tr(B (I ⊗ ⟨s|) Y (I ⊗ |r⟩))`. -/
theorem am_tr_elem_comp (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (r s : R) (B : E →L[ℂ] E) :
    tr ((tmulRight E r ∘L B ∘L adj (tmulRight E s)) ∘L Y) =
      tr (B * (adj (tmulRight E s) ∘L Y ∘L tmulRight E r)) := by
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
    tr_comp_comm (tmulRight E r) (B ∘L adj (tmulRight E s) ∘L Y)

/-- Trace duality passes to ampliations: `Tr(Z (Φ ⊗ id)(Y)) = Tr((Ψ ⊗ id)(Z) Y)`. -/
theorem tr_mul_ampl_of_isTraceDual {Φ : SuperOp E F} {Ψ : SuperOp F E} (h : IsTraceDual Φ Ψ)
    (Z : (F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R)) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr (Z * ampl Φ R Y) = tr (ampl Ψ R Z * Y) := by
  rw [ampl_eq_sum (stdOrthonormalBasis ℂ R) Φ, ampl_eq_sum (stdOrthonormalBasis ℂ R) Ψ]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.finsetSum_comp, am_tr_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [am_tr_comp_elem, h, am_tr_elem_comp]

/-- `X ↦ M† X L` is the trace dual of `X ↦ L X M†`. -/
theorem isTraceDual_sandwich (L M : E →L[ℂ] F) :
    IsTraceDual (sandwich L M) (sandwich (adj M) (adj L)) := by
  intro A B
  simp only [am_sandwich_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_adjoint]
  simpa only [ContinuousLinearMap.comp_assoc] using tr_comp_comm (B ∘L L ∘L A) (adj M)

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem IsTraceDual.add {Φ₁ Φ₂ : SuperOp E F} {Ψ₁ Ψ₂ : SuperOp F E} (h₁ : IsTraceDual Φ₁ Ψ₁)
    (h₂ : IsTraceDual Φ₂ Ψ₂) : IsTraceDual (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) := by
  intro A B
  rw [LinearMap.add_apply, LinearMap.add_apply, mul_add, add_mul, cf_tr_add, cf_tr_add, h₁, h₂]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem IsTraceDual.sub {Φ₁ Φ₂ : SuperOp E F} {Ψ₁ Ψ₂ : SuperOp F E} (h₁ : IsTraceDual Φ₁ Ψ₁)
    (h₂ : IsTraceDual Φ₂ Ψ₂) : IsTraceDual (Φ₁ - Φ₂) (Ψ₁ - Ψ₂) := by
  intro A B
  rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_sub, sub_mul, cf_tr_sub, cf_tr_sub, h₁, h₂]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem IsTraceDual.smul {Φ : SuperOp E F} {Ψ : SuperOp F E} (h : IsTraceDual Φ Ψ) (c : ℂ) :
    IsTraceDual (c • Φ) (c • Ψ) := by
  intro A B
  rw [LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, cf_tr_smul,
    cf_tr_smul, h]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ G] [CompleteSpace G] in
theorem IsTraceDual.comp {Φ₁ : SuperOp E F} {Ψ₁ : SuperOp F E} {Φ₂ : SuperOp F G}
    {Ψ₂ : SuperOp G F} (h₁ : IsTraceDual Φ₁ Ψ₁) (h₂ : IsTraceDual Φ₂ Ψ₂) :
    IsTraceDual (Φ₂ ∘ₗ Φ₁) (Ψ₁ ∘ₗ Ψ₂) := by
  intro A B
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, h₁]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem isTraceDual_id : IsTraceDual (LinearMap.id : SuperOp E E) LinearMap.id := by
  intro A B
  rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem isTraceDual_sum {ι : Type*} (s : Finset ι) {Φ : ι → SuperOp E F} {Ψ : ι → SuperOp F E}
    (h : ∀ i ∈ s, IsTraceDual (Φ i) (Ψ i)) : IsTraceDual (∑ i ∈ s, Φ i) (∑ i ∈ s, Ψ i) := by
  intro A B
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul, am_tr_sum,
    am_tr_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi A B

/-! ### Closure properties of completely positive and trace-preserving maps -/

theorem isCP_id : IsCP (LinearMap.id : SuperOp E E) := by
  intro R _ _ _ X hX
  rwa [ampl_id]

theorem IsCP.comp {Ψ : SuperOp F G} {Φ : SuperOp E F} (hΨ : IsCP Ψ) (hΦ : IsCP Φ) :
    IsCP (Ψ ∘ₗ Φ) := by
  intro R _ _ _ X hX
  rw [ampl_comp]
  exact hΨ R _ (hΦ R X hX)

theorem IsCP.add {Φ Ψ : SuperOp E F} (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (Φ + Ψ) := by
  intro R _ _ _ X hX
  rw [ampl_add_left]
  exact (hΦ R X hX).add (hΨ R X hX)

theorem isCP_sum {ι : Type*} (s : Finset ι) {Φ : ι → SuperOp E F} (h : ∀ i ∈ s, IsCP (Φ i)) :
    IsCP (∑ i ∈ s, Φ i) := by
  intro R _ _ _ X hX
  rw [ampl_sum_left]
  exact ContinuousLinearMap.isPositive_sum _ fun i hi => h i hi R X hX

/-- `X ↦ L X L†` is completely positive. -/
theorem isCP_sandwich (L : E →L[ℂ] F) : IsCP (sandwich L L) := by
  intro R _ _ _ X hX
  rw [ampl_sandwich]
  exact hX.conj_adjoint _

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem isTP_id : IsTP (LinearMap.id : SuperOp E E) := fun _ => rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ G] [CompleteSpace G] in
theorem IsTP.comp {Ψ : SuperOp F G} {Φ : SuperOp E F} (hΨ : IsTP Ψ) (hΦ : IsTP Φ) :
    IsTP (Ψ ∘ₗ Φ) := fun X => (hΨ (Φ X)).trans (hΦ X)

/-- A Kraus family with `Σ K_i† K_i = 1` gives a trace-preserving map. -/
theorem isTP_sum_sandwich {ι : Type*} (s : Finset ι) (K : ι → E →L[ℂ] F)
    (h : ∑ i ∈ s, adj (K i) ∘L K i = ContinuousLinearMap.id ℂ E) :
    IsTP (∑ i ∈ s, sandwich (K i) (K i)) := by
  intro X
  have hterm (i : ι) : tr (sandwich (K i) (K i) X) = tr ((adj (K i) ∘L K i) ∘L X) := by
    rw [am_sandwich_apply]
    simpa only [ContinuousLinearMap.comp_assoc] using tr_comp_comm (K i ∘L X) (adj (K i))
  rw [LinearMap.sum_apply, am_tr_sum]
  simp only [hterm]
  rw [← am_tr_sum, ← ContinuousLinearMap.finsetSum_comp, h, ContinuousLinearMap.id_comp]

theorem isChannel_id : IsChannel (LinearMap.id : SuperOp E E) :=
  ⟨isCP_id, isTP_id⟩

theorem IsChannel.comp {Ψ : SuperOp F G} {Φ : SuperOp E F} (hΨ : IsChannel Ψ)
    (hΦ : IsChannel Φ) : IsChannel (Ψ ∘ₗ Φ) :=
  ⟨hΨ.1.comp hΦ.1, hΨ.2.comp hΦ.2⟩

/-- A Kraus family with `Σ K_i† K_i = 1` gives a channel. -/
theorem isChannel_sum_sandwich {ι : Type*} (s : Finset ι) (K : ι → E →L[ℂ] F)
    (h : ∑ i ∈ s, adj (K i) ∘L K i = ContinuousLinearMap.id ℂ E) :
    IsChannel (∑ i ∈ s, sandwich (K i) (K i)) :=
  ⟨isCP_sum s fun i _ => isCP_sandwich (K i), isTP_sum_sandwich s K h⟩

end PassiveMemory
