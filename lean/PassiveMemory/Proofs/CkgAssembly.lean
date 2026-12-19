-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.MainSampler
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.TraceNorm
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Proofs.QubitBand
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The storage theorem for the constructed sampler generator -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]


/-! ### The trace dual of a superoperator -/

section TraceDual

/-- The matrix unit `|b_a⟩⟨b_c|` of the standard orthonormal basis. -/
noncomputable def ca_unit (a c : Fin (Module.finrank ℂ E)) : E →L[ℂ] E :=
  InnerProductSpace.rankOne ℂ (stdOrthonormalBasis ℂ E a) (stdOrthonormalBasis ℂ E c)

omit [CompleteSpace E] in
/-- The trace is cyclic on products. -/
theorem ca_tr_mul_comm (X Y : E →L[ℂ] E) : tr (X * Y) = tr (Y * X) :=
  tr_comp_comm X Y

omit [CompleteSpace E] in
/-- `Tr(|x⟩⟨y| X) = ⟨y, X x⟩`. -/
theorem ca_tr_rankOne_mul (x y : E) (X : E →L[ℂ] E) :
    tr (InnerProductSpace.rankOne ℂ x y * X) = ⟪y, X x⟫_ℂ := by
  rw [ca_tr_mul_comm, ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne]
  exact InnerProductSpace.trace_rankOne (X x) y

omit [CompleteSpace E] in
/-- Every operator is the sum of its matrix entries times the matrix units. -/
theorem ca_expand (X : E →L[ℂ] E) :
    X = ∑ a, ∑ c, ⟪stdOrthonormalBasis ℂ E a, X (stdOrthonormalBasis ℂ E c)⟫_ℂ • ca_unit a c := by
  set b := stdOrthonormalBasis ℂ E
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← b.sum_repr' (X v)]
  simp only [_root_.sum_apply, _root_.smul_apply, ca_unit,
    InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [CompleteSpace E] in
/-- The trace pairing is nondegenerate. -/
theorem ca_eq_of_tr {X Y : E →L[ℂ] E} (h : ∀ A : E →L[ℂ] E, tr (X * A) = tr (Y * A)) :
    X = Y := by
  have hc : ∀ a c, ⟪stdOrthonormalBasis ℂ E a, X (stdOrthonormalBasis ℂ E c)⟫_ℂ =
      ⟪stdOrthonormalBasis ℂ E a, Y (stdOrthonormalBasis ℂ E c)⟫_ℂ := fun a c => by
    rw [← ca_tr_rankOne_mul, ← ca_tr_rankOne_mul, ca_tr_mul_comm, h, ca_tr_mul_comm]
  calc X = _ := ca_expand X
    _ = _ := by simp only [hc]
    _ = Y := (ca_expand Y).symm

omit [CompleteSpace E] in
/-- A superoperator has at most one trace dual. -/
theorem ca_isTraceDual_unique {Φ Ψ₁ Ψ₂ : SuperOp E E} (h₁ : IsTraceDual Φ Ψ₁)
    (h₂ : IsTraceDual Φ Ψ₂) : Ψ₁ = Ψ₂ :=
  LinearMap.ext fun B => ca_eq_of_tr fun A => by rw [← h₁, ← h₂]

omit [CompleteSpace E] in
/-- Trace duality is symmetric. -/
theorem ca_isTraceDual_symm {Φ Ψ : SuperOp E E} (h : IsTraceDual Φ Ψ) : IsTraceDual Ψ Φ :=
  fun A B => by rw [ca_tr_mul_comm, ← h, ca_tr_mul_comm]

/-- The trace dual `B ↦ Σ_{a,c} Tr(B Φ(|b_a⟩⟨b_c|)) |b_c⟩⟨b_a|` of a superoperator `Φ`. -/
noncomputable def ca_dualOp (Φ : SuperOp E E) : SuperOp E E where
  toFun B := ∑ a, ∑ c, tr (B * Φ (ca_unit a c)) • ca_unit c a
  map_add' B B' := by
    simp only [add_mul, cf_tr_add, add_smul, Finset.sum_add_distrib]
  map_smul' z B := by
    simp only [smul_mul_assoc, cf_tr_smul, smul_smul, Finset.smul_sum, RingHom.id_apply]

omit [CompleteSpace E] in
/-- `ca_dualOp Φ` is the trace dual of `Φ`. -/
theorem ca_isTraceDual_dualOp (Φ : SuperOp E E) : IsTraceDual Φ (ca_dualOp Φ) := by
  intro A B
  change tr (B * Φ A) = tr ((∑ a, ∑ c, tr (B * Φ (ca_unit a c)) • ca_unit c a) * A)
  conv_lhs => rw [ca_expand A]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, am_tr_sum, mul_smul_comm,
    smul_mul_assoc, cf_tr_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  unfold ca_unit
  rw [ca_tr_rankOne_mul, mul_comm]

omit [CompleteSpace E] in
theorem ca_dualOp_eq {Φ Ψ : SuperOp E E} (h : IsTraceDual Φ Ψ) : ca_dualOp Φ = Ψ :=
  ca_isTraceDual_unique (ca_isTraceDual_dualOp Φ) h

omit [CompleteSpace E] in
theorem ca_dualOp_add (Φ Ψ : SuperOp E E) : ca_dualOp (Φ + Ψ) = ca_dualOp Φ + ca_dualOp Ψ :=
  ca_dualOp_eq ((ca_isTraceDual_dualOp Φ).add (ca_isTraceDual_dualOp Ψ))

omit [CompleteSpace E] in
theorem ca_dualOp_smul (z : ℂ) (Φ : SuperOp E E) : ca_dualOp (z • Φ) = z • ca_dualOp Φ :=
  ca_dualOp_eq ((ca_isTraceDual_dualOp Φ).smul z)

omit [CompleteSpace E] in
theorem ca_dualOp_dualOp (Φ : SuperOp E E) : ca_dualOp (ca_dualOp Φ) = Φ :=
  ca_dualOp_eq (ca_isTraceDual_symm (ca_isTraceDual_dualOp Φ))

/-- The trace dual as a linear map of the space of continuous superoperators. -/
noncomputable def ca_dualS :
    ((E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) →ₗ[ℂ] ((E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) where
  toFun T := LinearMap.toContinuousLinearMap (ca_dualOp (T : SuperOp E E))
  map_add' T T' := by
    rw [ContinuousLinearMap.toLinearMap_add, ca_dualOp_add, map_add]
  map_smul' z T := by
    rw [ContinuousLinearMap.toLinearMap_smul, ca_dualOp_smul, map_smul, RingHom.id_apply]

theorem ca_coe_dualS (T : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) :
    ((ca_dualS T : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E) = ca_dualOp (T : SuperOp E E) :=
  LinearMap.coe_toContinuousLinearMap _

theorem ca_dualS_invol (T : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : ca_dualS (ca_dualS T) = T :=
  ContinuousLinearMap.coe_injective (by rw [ca_coe_dualS, ca_coe_dualS, ca_dualOp_dualOp])

/-- The trace dual as a continuous linear involution of the space of superoperators. -/
noncomputable def ca_dualE :
    ((E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) ≃L[ℂ] ((E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) :=
  (LinearEquiv.ofInvolutive ca_dualS ca_dualS_invol).toContinuousLinearEquiv

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Left multiplication by `X` is trace dual to right multiplication by `X`. -/
theorem ca_isTraceDual_mulLeft (X : E →L[ℂ] E) :
    IsTraceDual (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X) := fun A B => by
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

omit [CompleteSpace E] in
/-- The anticommutator with `X` is its own trace dual. -/
theorem ca_isTraceDual_anticomm (X : E →L[ℂ] E) :
    IsTraceDual (LinearMap.mulLeft ℂ X + LinearMap.mulRight ℂ X)
      (LinearMap.mulLeft ℂ X + LinearMap.mulRight ℂ X) := by
  have h := (ca_isTraceDual_mulLeft X).add (ca_isTraceDual_symm (ca_isTraceDual_mulLeft X))
  rwa [add_comm (LinearMap.mulRight ℂ X)] at h

/-- The Lindblad term of `J` is trace dual to its Heisenberg-picture form. -/
theorem ca_isTraceDual_lindbladTerm (J : E →L[ℂ] E) :
    IsTraceDual (lindbladTerm J) (lindbladTermDual J) :=
  (isTraceDual_sandwich J J).sub ((ca_isTraceDual_anticomm _).smul _)

/-- The dissipator is trace dual to its Heisenberg-picture form. -/
theorem ca_isTraceDual_dissipator {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : IsTraceDual (ckgDissipator β γ H A) (ckgDissipatorDual β γ H A) := by
  refine isTraceDual_sum Finset.univ fun a _ => ?_
  have hpt : ∀ ω : ℝ, (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H (A a) ω)) =
      ca_dualE ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H (A a) ω))) := by
    intro ω
    rw [map_smul]
    congr 1
    refine ContinuousLinearMap.coe_injective ?_
    change _ = ((ca_dualS _ : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)
    rw [ca_coe_dualS, LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
      ca_dualOp_eq (ca_isTraceDual_lindbladTerm _)]
  simp only [hpt, ContinuousLinearEquiv.integral_comp_comm]
  change IsTraceDual _ ((ca_dualS _ : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)
  rw [ca_coe_dualS]
  exact ca_isTraceDual_dualOp _

omit [CompleteSpace E] in
/-- The coherent part `-i[B, ·]` is trace dual to `i[B, ·]`. -/
theorem ca_isTraceDual_coherent (B : E →L[ℂ] E) :
    IsTraceDual ((-Complex.I) • (LinearMap.mulLeft ℂ B - LinearMap.mulRight ℂ B))
      (Complex.I • (LinearMap.mulLeft ℂ B - LinearMap.mulRight ℂ B)) := by
  have h := ((ca_isTraceDual_mulLeft B).sub (ca_isTraceDual_symm (ca_isTraceDual_mulLeft B))).smul
    (-Complex.I)
  rwa [← neg_sub (LinearMap.mulLeft ℂ B), smul_neg, neg_smul, neg_neg] at h

/-- The CKG generator is trace dual to its Heisenberg-picture form. -/
theorem ca_isTraceDual_ckgGen {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : IsTraceDual (ckgGen β γ H A) (ckgGenDual β γ H A) :=
  (ca_isTraceDual_coherent _).add (ca_isTraceDual_dissipator β γ H A)

end TraceDual


/-! ### The norm of the check Hamiltonian and the transition weights -/

/-- The check Hamiltonian of a code with incidence at most `Δ` has norm at most `Δ n`. -/
theorem ca_norm_checkHam_le {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ)
    (hinc : C.IncidenceLe Δ) : ‖checkHam C‖ ≤ (Δ : ℝ) * n := by
  have hsa := qb_checkHam_selfAdjoint C
  have h0 : 0 ≤ checkHam C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    exact ⟨hsa, fun x => (h13_css_bounds C Δ hinc x).1⟩
  refine (CStarAlgebra.norm_le_iff_le_algebraMap (checkHam C) (by positivity) h0).2 ?_
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _)).sub hsa, fun x => ?_⟩
  have hb := (h13_css_bounds C Δ hinc x).2
  have hx : RCLike.re ⟪(algebraMap ℝ (Qubits n →L[ℂ] Qubits n) ((Δ : ℝ) * n)) x, x⟫_ℂ =
      (Δ : ℝ) * n * ‖x‖ ^ 2 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Qubits n →L[ℂ] Qubits n),
      Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self,
      inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply, inner_sub_left,
    map_sub, hx]
  linarith

/-- The Gaussian and the shifted-Metropolis weights are measurable with values in `[0, 1]`. -/
theorem ca_gamma_props {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Measurable γ ∧ ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1 := by
  rcases hγ with rfl | rfl
  · refine ⟨Continuous.measurable (by unfold gammaG; fun_prop),
      fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩⟩
    have := sq_nonneg (β * ω + 1)
    linarith
  · exact ⟨Continuous.measurable (by unfold gammaM; fun_prop), fun ω => ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ.le (le_max_right _ _)))⟩⟩

/-- The norm bound of the Hamiltonian `checkHam C + Σ_j v_j` used for the coherent term. -/
theorem ca_norm_ham_le {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (ε lam : ℝ)
    (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ lam) :
    ‖checkHam C + ∑ j, v j‖ ≤ ((Δ : ℝ) + lam) * n := by
  have h1 := ca_norm_checkHam_le C Δ hinc
  have h2 : ε * n ≤ lam * n := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
  calc ‖checkHam C + ∑ j, v j‖ ≤ ‖checkHam C‖ + ‖∑ j, v j‖ := norm_add_le _ _
    _ ≤ (Δ : ℝ) * n + lam * n := by linarith
    _ = ((Δ : ℝ) + lam) * n := by ring

/-- The storage theorem for the constructed sampler generator, from the dissipative-part and
coherent-part bounds (the two hypotheses `h55`, `h56`) and the cited fixed-point property. -/
theorem thm_1_2_b_ckg_of_props
    (h55 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β →
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
            (ampl (C.decChanDual E) R Ao)‖ ≤ 2 ∧
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
              (ampl (C.decChanDual E) R Ao) *
            (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
          C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
            Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2))
    (h56 : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β → ∃ Cβ : ℝ, 0 ≤ Cβ ∧
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, Measurable γ → (∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) →
      ‖ckgCoherent β γ (checkHam C + ∑ j, v j) A‖ ≤
          Cc * Real.log (2 + β * ‖checkHam C + ∑ j, v j‖) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
          ‖(ampl (C.decChanDual E) R Ao *
                (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R -
              (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R *
                ampl (C.decChanDual E) R Ao) *
              (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
            Cβ * (n : ℝ) ^ 3 *
              Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n))
    (Δ r rA : ℕ) (s d₀ β c₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
      ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
        (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
      ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
      ∀ κc : ℝ, 0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        ckgGen β γ (checkHam C + ∑ j, v j) A (gibbsState β (checkHam C + ∑ j, v j)) = 0 →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable
            (fun u => ((κc : ℂ) • ckgGen β γ (checkHam C + ∑ j, v j) A) (Φ u X))
            MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, ((κc : ℂ) • ckgGen β γ (checkHam C + ∑ j, v j) A) (Φ u X)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (cRate s d₀ (max r rA) Δ * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = C.codeProj →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              C.decChan E ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * 𝓕 τ *
            specProj (checkHam C) (s * d₀ / 80 / 2 * n) = 𝓕 τ) →
          DiamondLe (C.decChan E ∘ₗ Φ t ∘ₗ 𝓕 - C.decChan E ∘ₗ 𝓕)
            (Real.exp (-(cRate s d₀ (max r rA) Δ) * n)) := by
  obtain ⟨C₁, hC₁, h55'⟩ := h55
  obtain ⟨Cc, hCc, h56'⟩ := h56
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hβpos : 0 < β :=
    lt_of_lt_of_le (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hlam) hβ
  obtain ⟨Cβ, hCβ, h56''⟩ := h56' Δ r rA s d₀ β hs hd₀ hβpos
  obtain ⟨n₂', hn₂'⟩ := thm_1_2_b_proof Δ r rA s d₀ β c₀ Cc C₁ Cβ hs hd₀ hβ hCc hC₁ hCβ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (((max r rA : ℕ) : ℝ) * Δ) / (s * d₀ / 80))
  refine ⟨max n₂' (max N₁ N₂), ?_⟩
  intro n hn mX mZ C E hinc hsound hdist κ _ v Sv hv hV ε hVn hε ι _ A hA hAsupp γ hγ κc hκc hκcn
    hstat Φ hΦ hint hgen t ht₀ ht
  have hN₁n : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hN₂n : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hS1 : 10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n := hN₁.trans_le hN₁n
  have hS2 : max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n := by
    rw [div_lt_iff₀ hlam] at hN₂
    calc max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ N₂ * (s * d₀ / 80) := hN₂.le
      _ ≤ n * (s * d₀ / 80) := mul_le_mul_of_nonneg_right hN₂n hlam.le
      _ = s * d₀ / 80 * n := mul_comm _ _
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβpos hγ
  obtain ⟨hBnorm, hcomm⟩ := h56'' n mX mZ C E hinc hsound hdist hS1 hS2 κ v Sv hv hV ε hVn hε ι A
    hA hAsupp γ hγm hγb
  have hP := h55' Δ r rA s d₀ β hs hd₀ hβpos n mX mZ C E hinc hsound hdist hS1 hS2 κ v Sv hv hV ε
    hVn hε ι A hA hAsupp γ hγ
  have hH := ca_norm_ham_le C Δ hinc v ε (s * d₀ / 80 / 4) hVn hε
  have hBγ : ‖ckgCoherent β γ (checkHam C + ∑ j, v j) A‖ ≤
      Cc * Real.log (2 + β * ((Δ : ℝ) + s * d₀ / 80 / 4) * n) := by
    refine hBnorm.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (add_pos_of_pos_of_nonneg two_pos (mul_nonneg hβpos.le (norm_nonneg _))) ?_) hCc)
    have := mul_le_mul_of_nonneg_left hH hβpos.le
    linarith
  refine hn₂' n ((le_max_left _ _).trans hn) mX mZ C E hinc hsound hdist κ v Sv hv hV ε hVn hε
    ((κc : ℂ) • ckgGen β γ (checkHam C + ∑ j, v j) A)
    ((κc : ℂ) • ckgGenDual β γ (checkHam C + ∑ j, v j) A)
    (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) (ckgCoherent β γ (checkHam C + ∑ j, v j) A)
    κc hκc hκcn ((ca_isTraceDual_ckgGen β γ _ A).smul _) (fun X => rfl)
    (by rw [LinearMap.smul_apply, hstat, smul_zero]) hBγ ?_ Φ hΦ hint hgen t ht₀ ht
  intro R _ _ _ Ao hAo
  exact ⟨(hP R Ao hAo).1, (hP R Ao hAo).2, hcomm R Ao hAo⟩

end PassiveMemory
