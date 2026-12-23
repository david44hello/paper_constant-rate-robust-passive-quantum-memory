-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.CkgAssembly
public import PassiveMemory.Proofs.CkgCoherent
public import PassiveMemory.Proofs.CkgCoh_heis_expand
public import PassiveMemory.Proofs.CkgDissipative
public import PassiveMemory.Proofs.CkgIntegrable
public import PassiveMemory.Proofs.CkgTail
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.KmsGap

/-!
# KMS detailed balance of the quantum Gibbs samplers

[CKG25, Theorem I.1] for the Gaussian and the shifted-Metropolis weight, with the coherent term in the
energy-basis form of the paper. With `S = e^{-βH/2}` the claim is `ℒ(S X S) = S ℒ†(X) S`.

* `kb_shift`: `Â(ω) S = e^{βω/2 + 1/4} S Â(ω + 1/β)`, from the Gaussian blocks of the transform.
* `kb_star`: `Â(ω)† = (A†)^(-ω)`.
* `kb_weight`: `γ(ω - 1/β) e^{βω - 1/2} = γ(-ω)` for both weights.
* `kb_transition`: these three give the claim for the transition part.
* `kb_generator`: the remaining part `G X + X G†`, `G = -iB - K/2`, satisfies `G S = S G†`, because
  `(1 - tanh a) e^a = (1 + tanh a) e^{-a}`.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### The square root of the Gibbs weight -/

/-- `S = e^{-βH/2}`. -/
noncomputable def kbHalf (β : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => Real.exp (-(β / 2) * x)) H

omit [FiniteDimensional ℂ E] in
theorem kbHalf_star (β : ℝ) (H : E →L[ℂ] E) : star (kbHalf β H) = kbHalf β H :=
  (cfc_predicate _ _ : IsSelfAdjoint (kbHalf β H)).star_eq

/-- The square root of the Gibbs state is a multiple of `e^{-βH/2}`. -/
theorem kb_sqrt [Nontrivial E] (β : ℝ) (hβ : 0 ≤ β) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    ∃ w : ℝ, sqrtOp (gibbsState β H) = (w : ℂ) • kbHalf β H := by
  have hfin := (finite_real_spectrum H)
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨a, ha⟩ := hfin.bddBelow
  obtain ⟨r, hr, hpos, -⟩ := h12_tr_gibbs_bounds H hH hβ (fun t ht => ha ht) (fun t ht => hb ht)
  refine ⟨Real.sqrt r⁻¹, ?_⟩
  have h1 : gibbsState β H = cfc (fun x : ℝ => r⁻¹ * Real.exp (-β * x)) H := by
    unfold gibbsState gibbsWeight at *
    rw [hr, ← Complex.ofReal_inv, Complex.coe_smul, ← cfc_const_mul _ _ H (continuousOn_spectrum _ _)]
  rw [h1, sqrtOp, ← cfc_comp' Real.sqrt _ H (Real.continuous_sqrt.continuousOn)
    (continuousOn_spectrum _ _), kbHalf, Complex.coe_smul,
    ← cfc_const_mul _ _ H (continuousOn_spectrum _ _)]
  refine cfc_congr fun x _ => ?_
  change Real.sqrt (r⁻¹ * Real.exp (-β * x)) = Real.sqrt r⁻¹ * Real.exp (-(β / 2) * x)
  rw [Real.sqrt_mul (inv_nonneg.2 hpos.le), ← Real.exp_half]
  congr 2
  ring

/-! ### Block sums -/

/-- The double sum `Σ_{x,y} c(x, y) P_x A P_y` over the spectrum of `H`. -/
noncomputable def kbSum (H A : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) : E →L[ℂ] E :=
  ∑ x ∈ (finite_real_spectrum H).toFinset, ∑ y ∈ (finite_real_spectrum H).toFinset,
    c x y • (eigProj H x * A * eigProj H y)

theorem kbSum_smul (H A : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) (z : ℂ) :
    z • kbSum H A c = kbSum H A fun x y => z * c x y := by
  simp only [kbSum, Finset.smul_sum, smul_smul]

theorem kbSum_add (H A : E →L[ℂ] E) (c d : ℝ → ℝ → ℂ) :
    kbSum H A c + kbSum H A d = kbSum H A fun x y => c x y + d x y := by
  simp only [kbSum, ← Finset.sum_add_distrib, add_smul]

theorem kbSum_mul_half (β : ℝ) (H A : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) :
    kbSum H A c * kbHalf β H = kbSum H A fun x y => c x y * (Real.exp (-(β / 2) * y) : ℝ) := by
  unfold kbSum kbHalf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_assoc, mul_assoc (eigProj H x * A), ct_eig_mul_cfc, mul_smul_comm, smul_smul]

theorem half_mul_kbSum (β : ℝ) (H A : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) :
    kbHalf β H * kbSum H A c = kbSum H A fun x y => (Real.exp (-(β / 2) * x) : ℝ) * c x y := by
  unfold kbSum kbHalf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_smul_comm, mul_assoc (eigProj H x) A, ← mul_assoc _ (eigProj H x), ct_cfc_mul_eig,
    smul_mul_assoc, smul_smul, mul_comm]

omit [FiniteDimensional ℂ E] in
theorem kb_eigProj_star (H : E →L[ℂ] E) (x : ℝ) : star (eigProj H x) = eigProj H x :=
  (cfc_predicate _ _ : IsSelfAdjoint (eigProj H x)).star_eq

theorem kbSum_star (H A : E →L[ℂ] E) (c : ℝ → ℝ → ℂ) :
    star (kbSum H A c) = kbSum H (star A) fun x y => star (c y x) := by
  unfold kbSum
  simp only [star_sum, star_smul, star_mul, kb_eigProj_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc]

theorem kbSum_congr (H A : E →L[ℂ] E) {c d : ℝ → ℝ → ℂ} (h : ∀ x y, c x y = d x y) :
    kbSum H A c = kbSum H A d := by
  rw [show c = d from funext fun x => funext fun y => h x y]

/-! ### The operator Fourier transform -/

/-- The block coefficient of the transform. -/
noncomputable def kbCoef (β ω x y : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (2 * Real.pi) * β) * Real.exp (-(β ^ 2 * (ω - (x - y)) ^ 2) / 4)

theorem kb_oft {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β) (A : E →L[ℂ] E) (ω : ℝ) :
    oft β H A ω = kbSum H A fun x y => (((Real.sqrt (2 * Real.pi))⁻¹ * kbCoef β ω x y : ℝ) : ℂ) := by
  rw [ct_oft_expand hH hβ]
  change _ • kbSum H A (fun x y => ((kbCoef β ω x y : ℝ) : ℂ)) = _
  rw [kbSum_smul]
  exact kbSum_congr H A fun x y => by push_cast; rfl

/-- **Shift identity**: `Â(ω) S = e^{βω/2 + 1/4} S Â(ω + 1/β)`. -/
theorem kb_shift {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β) (A : E →L[ℂ] E) (ω : ℝ) :
    oft β H A ω * kbHalf β H =
      ((Real.exp (β * ω / 2 + 1 / 4) : ℝ) : ℂ) • (kbHalf β H * oft β H A (ω + 1 / β)) := by
  rw [kb_oft hH hβ, kb_oft hH hβ, kbSum_mul_half, half_mul_kbSum, kbSum_smul]
  refine kbSum_congr H A fun x y => ?_
  have h : Real.exp (-(β ^ 2 * (ω - (x - y)) ^ 2) / 4) * Real.exp (-(β / 2) * y) =
      Real.exp (β * ω / 2 + 1 / 4) * (Real.exp (-(β / 2) * x) *
        Real.exp (-(β ^ 2 * (ω + 1 / β - (x - y)) ^ 2) / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h' : (Real.sqrt (2 * Real.pi))⁻¹ * kbCoef β ω x y * Real.exp (-(β / 2) * y) =
      Real.exp (β * ω / 2 + 1 / 4) * (Real.exp (-(β / 2) * x) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * kbCoef β (ω + 1 / β) x y)) := by
    unfold kbCoef
    linear_combination ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.sqrt (2 * Real.pi) * β)) * h
  exact_mod_cast h'

/-- **Adjoint**: `Â(ω)† = (A†)^(-ω)`. -/
theorem kb_star {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 < β) (A : E →L[ℂ] E) (ω : ℝ) :
    star (oft β H A ω) = oft β H (star A) (-ω) := by
  rw [kb_oft hH hβ, kb_oft hH hβ, kbSum_star]
  refine kbSum_congr H _ fun x y => ?_
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 2
  unfold kbCoef
  congr 3
  ring

/-- **Weights**: `γ(ω) e^{βω + 1/2} = γ(-(ω + 1/β))`. -/
theorem kb_weight {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγ : γ = gammaG β ∨ γ = gammaM β) (ω : ℝ) :
    γ ω * Real.exp (β * ω / 2 + 1 / 4) ^ 2 = γ (-(ω + 1 / β)) := by
  have h2 : Real.exp (β * ω / 2 + 1 / 4) ^ 2 = Real.exp (β * ω + 1 / 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  rcases hγ with rfl | rfl
  · unfold gammaG
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  · unfold gammaM
    rw [← Real.exp_add]
    congr 1
    have h3 : β * max (ω + 1 / (2 * β)) 0 = max (β * ω + 1 / 2) 0 := by
      rw [mul_max_of_nonneg _ _ hβ.le, mul_zero]
      congr 1
      field_simp
    have h4 : β * max (-(ω + 1 / β) + 1 / (2 * β)) 0 = max (-(β * ω + 1 / 2)) 0 := by
      rw [mul_max_of_nonneg _ _ hβ.le, mul_zero]
      congr 1
      field_simp
      ring
    rw [h3, h4]
    rcases le_total 0 (β * ω + 1 / 2) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring

/-! ### The generator without superoperator integrals -/

/-- The value of the integrated Lindblad term. -/
theorem kb_term_integral {γ : ℝ → ℝ} {L J : ℝ → E →L[ℂ] E}
    (h1 : Integrable fun ω => (γ ω : ℂ) • (star (J ω) * J ω))
    (h2 : Integrable fun ω => (γ ω : ℂ) • LinearMap.toContinuousLinearMap (sandwich (L ω) (L ω) -
      (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star (J ω) * J ω) + LinearMap.mulRight ℂ (star (J ω) * J ω))))
    (X : E →L[ℂ] E) :
    Integrable (fun ω => (γ ω : ℂ) • (L ω * X * star (L ω))) ∧
      (∫ ω, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (sandwich (L ω) (L ω) -
        (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star (J ω) * J ω) +
          LinearMap.mulRight ℂ (star (J ω) * J ω)))) X =
        (∫ ω, (γ ω : ℂ) • (L ω * X * star (L ω))) -
          (1 / 2 : ℂ) • ((∫ ω, (γ ω : ℂ) • (star (J ω) * J ω)) * X +
            X * ∫ ω, (γ ω : ℂ) • (star (J ω) * J ω)) := by
  have hl := h1.mul_const X
  have hr := h1.const_mul X
  have hs : Integrable fun ω => (1 / 2 : ℂ) •
      (((γ ω : ℂ) • (star (J ω) * J ω)) * X + X * ((γ ω : ℂ) • (star (J ω) * J ω))) :=
    (hl.add hr).smul (1 / 2 : ℂ)
  have ha := h2.apply_continuousLinearMap X
  have hpt : ∀ ω, ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (sandwich (L ω) (L ω) -
      (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star (J ω) * J ω) +
        LinearMap.mulRight ℂ (star (J ω) * J ω)))) X =
      (γ ω : ℂ) • (L ω * X * star (L ω)) - (1 / 2 : ℂ) •
        (((γ ω : ℂ) • (star (J ω) * J ω)) * X + X * ((γ ω : ℂ) • (star (J ω) * J ω))) := fun ω => by
    rw [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', ci_term_apply, smul_sub,
      smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm (γ ω : ℂ) (1 / 2 : ℂ)]
  have hI : Integrable (fun ω => (γ ω : ℂ) • (L ω * X * star (L ω))) := by
    refine (ha.add hs).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    rw [hpt ω, sub_add_cancel]
  refine ⟨hI, ?_⟩
  rw [ContinuousLinearMap.integral_apply h2 X]
  simp only [hpt]
  rw [integral_sub hI hs, integral_smul, integral_add hl hr, integral_mul_const_of_integrable h1,
    integral_const_mul_of_integrable h1]

section Generator

variable {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E) (A : ι → E →L[ℂ] E)

/-- `G = -iB - K/2`. -/
noncomputable def kbG : E →L[ℂ] E :=
  (-Complex.I) • ckgCoherent β γ H A - (1 / 2 : ℂ) • ckgK β γ H A

/-- `G† = iB - K/2`. -/
noncomputable def kbGd : E →L[ℂ] E :=
  Complex.I • ckgCoherent β γ H A - (1 / 2 : ℂ) • ckgK β γ H A

variable {β γ H A}

/-- `ℒ(X) = G X + X G† + Σ_a ∫ γ(ω) Â(ω) X Â(ω)† dω`. -/
theorem kb_gen_apply (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (X : E →L[ℂ] E) :
    ckgGen β γ H A X = kbG β γ H A * X + X * kbGd β γ H A +
      ∑ a, ∫ ω, (γ ω : ℂ) • (oft β H (A a) ω * X * star (oft β H (A a) ω)) := by
  have h := fun a => (kb_term_integral (L := oft β H (A a)) (J := oft β H (A a))
    (ckg_integrable β hβ H (A a) hH γ hγm hγ).1 (ckg_integrable β hβ H (A a) hH γ hγm hγ).2.1 X).2
  have hD : ckgDissipator β γ H A X =
      (∑ a, ∫ ω, (γ ω : ℂ) • (oft β H (A a) ω * X * star (oft β H (A a) ω))) -
        (1 / 2 : ℂ) • (ckgK β γ H A * X + X * ckgK β γ H A) := by
    unfold ckgDissipator ckgK
    rw [LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => h a
  change (-Complex.I) • (ckgCoherent β γ H A * X - X * ckgCoherent β γ H A) +
    ckgDissipator β γ H A X = _
  rw [hD, kbG, kbGd, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  module

/-- `ℒ†(X) = G† X + X G + Σ_a ∫ γ(ω) Â(ω)† X Â(ω) dω`. -/
theorem kb_genDual_apply (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (X : E →L[ℂ] E) :
    ckgGenDual β γ H A X = kbGd β γ H A * X + X * kbG β γ H A +
      ∑ a, ∫ ω, (γ ω : ℂ) • (star (oft β H (A a) ω) * X * oft β H (A a) ω) := by
  have h := fun a => (kb_term_integral (L := fun ω => star (oft β H (A a) ω)) (J := oft β H (A a))
    (ckg_integrable β hβ H (A a) hH γ hγm hγ).1 (ckg_integrable β hβ H (A a) hH γ hγm hγ).2.2 X).2
  simp only [star_star] at h
  have hD : ckgDissipatorDual β γ H A X =
      (∑ a, ∫ ω, (γ ω : ℂ) • (star (oft β H (A a) ω) * X * oft β H (A a) ω)) -
        (1 / 2 : ℂ) • (ckgK β γ H A * X + X * ckgK β γ H A) := by
    unfold ckgDissipatorDual ckgK
    rw [LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => h a
  change Complex.I • (ckgCoherent β γ H A * X - X * ckgCoherent β γ H A) +
    ckgDissipatorDual β γ H A X = _
  rw [hD, kbG, kbGd, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  module

/-! ### The part `G X + X G†` -/

/-- `(1 - tanh a) e^a = (1 + tanh a) e^{-a}`. -/
theorem kb_tanh (a : ℝ) : (1 - Real.tanh a) * Real.exp a = (1 + Real.tanh a) * Real.exp (-a) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h := Real.exp_pos a
  field_simp
  ring

theorem kb_coherent_sum :
    ckgCoherent β γ H A = kbSum H (ckgK β γ H A) fun x y =>
      Complex.I / 2 * (Real.tanh (β * (x - y) / 4) : ℂ) := by
  unfold ckgCoherent
  rw [j2_finsum_block]
  exact kbSum_smul H _ _ _

theorem kb_K_sum (hH : IsSelfAdjoint H) (K : E →L[ℂ] E) : K = kbSum H K fun _ _ => 1 := by
  conv_lhs => rw [ct_block_sum hH K]
  simp only [kbSum, one_smul]

theorem kbG_sum (hH : IsSelfAdjoint H) : kbG β γ H A = kbSum H (ckgK β γ H A) fun x y =>
    (((Real.tanh (β * (x - y) / 4) - 1) / 2 : ℝ) : ℂ) := by
  have hK : (1 / 2 : ℂ) • ckgK β γ H A = kbSum H (ckgK β γ H A) fun _ _ => (1 / 2 : ℂ) * 1 := by
    rw [← kbSum_smul, ← kb_K_sum hH]
  rw [kbG, hK, kb_coherent_sum, kbSum_smul, sub_eq_add_neg, ← neg_one_smul ℂ (kbSum _ _ _), kbSum_smul,
    kbSum_add]
  refine kbSum_congr H _ fun x y => ?_
  push_cast
  linear_combination (-(Complex.tanh (β * (x - y) / 4)) / 2) * Complex.I_mul_I

theorem kbGd_sum (hH : IsSelfAdjoint H) : kbGd β γ H A = kbSum H (ckgK β γ H A) fun x y =>
    ((-(Real.tanh (β * (x - y) / 4) + 1) / 2 : ℝ) : ℂ) := by
  have hK : (1 / 2 : ℂ) • ckgK β γ H A = kbSum H (ckgK β γ H A) fun _ _ => (1 / 2 : ℂ) * 1 := by
    rw [← kbSum_smul, ← kb_K_sum hH]
  rw [kbGd, hK, kb_coherent_sum, kbSum_smul, sub_eq_add_neg, ← neg_one_smul ℂ (kbSum _ _ _), kbSum_smul,
    kbSum_add]
  refine kbSum_congr H _ fun x y => ?_
  push_cast
  linear_combination ((Complex.tanh (β * (x - y) / 4)) / 2) * Complex.I_mul_I

/-- **The remaining part**: `G S = S G†`. -/
theorem kb_generator (hH : IsSelfAdjoint H) :
    kbG β γ H A * kbHalf β H = kbHalf β H * kbGd β γ H A := by
  rw [kbG_sum hH, kbGd_sum hH, kbSum_mul_half, half_mul_kbSum]
  refine kbSum_congr H _ fun x y => ?_
  have hy : Real.exp (-(β / 2) * y) = Real.exp (-(β * (x + y) / 4)) * Real.exp (β * (x - y) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx : Real.exp (-(β / 2) * x) =
      Real.exp (-(β * (x + y) / 4)) * Real.exp (-(β * (x - y) / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h : (Real.tanh (β * (x - y) / 4) - 1) / 2 * Real.exp (-(β / 2) * y) =
      Real.exp (-(β / 2) * x) * (-(Real.tanh (β * (x - y) / 4) + 1) / 2) := by
    rw [hy, hx]
    linear_combination (-(Real.exp (-(β * (x + y) / 4))) / 2) * kb_tanh (β * (x - y) / 4)
  exact_mod_cast h

/-! ### The transition part -/

/-- For one jump operator `A` and its partner `A'= A†`:
`∫ γ(ω) Â(ω) S X S Â(ω)† dω = S (∫ γ(ω) Â'(ω)† X Â'(ω) dω) S`. -/
theorem kb_transition_one (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγ : γ = gammaG β ∨ γ = gammaM β)
    (A A' : E →L[ℂ] E) (hA : A' = star A) (X : E →L[ℂ] E) :
    ∫ ω, (γ ω : ℂ) • (oft β H A ω * (kbHalf β H * X * kbHalf β H) * star (oft β H A ω)) =
      kbHalf β H * (∫ ω, (γ ω : ℂ) • (star (oft β H A' ω) * X * oft β H A' ω)) * kbHalf β H := by
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβ hγ
  have hint : Integrable fun ω => (γ ω : ℂ) • (star (oft β H A' ω) * X * oft β H A' ω) := by
    have h := (kb_term_integral (L := fun ω => star (oft β H A' ω)) (J := oft β H A')
      (ckg_integrable β hβ H A' hH γ hγm hγb).1 (ckg_integrable β hβ H A' hH γ hγm hγb).2.2 X).1
    simpa only [star_star] using h
  set F : ℝ → E →L[ℂ] E := fun ω => kbHalf β H *
    ((γ ω : ℂ) • (star (oft β H A' ω) * X * oft β H A' ω)) * kbHalf β H with hF
  have hpt : ∀ ω, (γ ω : ℂ) •
      (oft β H A ω * (kbHalf β H * X * kbHalf β H) * star (oft β H A ω)) = F (-(ω + 1 / β)) := by
    intro ω
    have h1 := kb_shift hH hβ A ω
    have h2 : kbHalf β H * star (oft β H A ω) =
        ((Real.exp (β * ω / 2 + 1 / 4) : ℝ) : ℂ) • (star (oft β H A (ω + 1 / β)) * kbHalf β H) := by
      have h := congrArg star h1
      rwa [star_mul, star_smul, star_mul, kbHalf_star, Complex.star_def, Complex.conj_ofReal] at h
    have h3 : star (oft β H A' (-(ω + 1 / β))) = oft β H A (ω + 1 / β) := by
      rw [kb_star hH hβ, hA, star_star, neg_neg]
    have h4 : oft β H A' (-(ω + 1 / β)) = star (oft β H A (ω + 1 / β)) := by rw [← h3, star_star]
    have h5 : (γ ω : ℂ) * ((Real.exp (β * ω / 2 + 1 / 4) : ℝ) : ℂ) *
        ((Real.exp (β * ω / 2 + 1 / 4) : ℝ) : ℂ) = (γ (-(ω + 1 / β)) : ℂ) := by
      rw [← kb_weight hβ hγ ω]
      push_cast
      ring
    calc (γ ω : ℂ) • (oft β H A ω * (kbHalf β H * X * kbHalf β H) * star (oft β H A ω))
        = (γ ω : ℂ) • ((oft β H A ω * kbHalf β H) * X * (kbHalf β H * star (oft β H A ω))) := by
          simp only [mul_assoc]
      _ = (γ (-(ω + 1 / β)) : ℂ) • (kbHalf β H * oft β H A (ω + 1 / β) * X *
            (star (oft β H A (ω + 1 / β)) * kbHalf β H)) := by
          rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, h5]
      _ = F (-(ω + 1 / β)) := by
          change _ = kbHalf β H * ((γ (-(ω + 1 / β)) : ℂ) • (star (oft β H A' (-(ω + 1 / β))) * X *
            oft β H A' (-(ω + 1 / β)))) * kbHalf β H
          rw [h3, h4]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [hpt]
  rw [integral_add_right_eq_self (fun ω => F (-ω)) (1 / β), integral_neg_eq_self F volume, hF,
    integral_mul_const_of_integrable (hint.const_mul _), integral_const_mul_of_integrable hint]

/-- **The transition part**: `Ψ(S X S) = S Ψ†(X) S`. -/
theorem kb_transition (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγ : γ = gammaG β ∨ γ = gammaM β)
    (hA : ∃ σ : ι ≃ ι, ∀ a, A (σ a) = star (A a)) (X : E →L[ℂ] E) :
    ∑ a, ∫ ω, (γ ω : ℂ) •
        (oft β H (A a) ω * (kbHalf β H * X * kbHalf β H) * star (oft β H (A a) ω)) =
      kbHalf β H * (∑ a, ∫ ω, (γ ω : ℂ) • (star (oft β H (A a) ω) * X * oft β H (A a) ω)) *
        kbHalf β H := by
  obtain ⟨σ, hσ⟩ := hA
  rw [← Equiv.sum_comp σ (fun a => ∫ ω, (γ ω : ℂ) • (star (oft β H (A a) ω) * X * oft β H (A a) ω)),
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => kb_transition_one hβ hH hγ (A a) (A (σ a)) (hσ a) X

/-- `ℒ(S X S) = S ℒ†(X) S` for `S = e^{-βH/2}`. -/
theorem kb_conj (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγ : γ = gammaG β ∨ γ = gammaM β)
    (hA : ∃ σ : ι ≃ ι, ∀ a, A (σ a) = star (A a)) (X : E →L[ℂ] E) :
    ckgGen β γ H A (kbHalf β H * X * kbHalf β H) =
      kbHalf β H * ckgGenDual β γ H A X * kbHalf β H := by
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβ hγ
  have hG := kb_generator (β := β) (γ := γ) (A := A) hH
  rw [kb_gen_apply hβ hH hγm hγb, kb_genDual_apply hβ hH hγm hγb, kb_transition hβ hH hγ hA, mul_add,
    add_mul, mul_add, add_mul]
  congr 2
  · calc kbG β γ H A * (kbHalf β H * X * kbHalf β H)
        = (kbG β γ H A * kbHalf β H) * X * kbHalf β H := by simp only [mul_assoc]
      _ = _ := by rw [hG]; simp only [mul_assoc]
  · calc kbHalf β H * X * kbHalf β H * kbGd β γ H A
        = kbHalf β H * X * (kbHalf β H * kbGd β γ H A) := by simp only [mul_assoc]
      _ = _ := by rw [← hG]; simp only [mul_assoc]

/-! ### The adjoint operation -/

/-- The adjoint as a real-linear map. -/
noncomputable def kbStar : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r X => by simp } 1 fun X => by simp

omit [FiniteDimensional ℂ E] in
theorem kb_integral_star {f : ℝ → E →L[ℂ] E} (hf : Integrable f) :
    star (∫ ω, f ω) = ∫ ω, star (f ω) :=
  (kbStar.integral_comp_comm hf).symm

/-- `K = K†`. -/
theorem kb_K_star (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) : star (ckgK β γ H A) = ckgK β γ H A := by
  unfold ckgK
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kb_integral_star (ckg_integrable β hβ H (A a) hH γ hγm hγ).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [star_smul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]

/-- `G` and `G†` are adjoint to each other. -/
theorem kb_G_star (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) : star (kbG β γ H A) = kbGd β γ H A := by
  rw [kbG_sum hH, kbGd_sum hH, kbSum_star, kb_K_star hβ hH hγm hγ]
  refine kbSum_congr H _ fun x y => ?_
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [show β * (y - x) / 4 = -(β * (x - y) / 4) by ring, Real.tanh_neg]
  ring

/-- `ℒ†(X)† = ℒ†(X†)`. -/
theorem kb_genDual_star (hβ : 0 < β) (hH : IsSelfAdjoint H) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (X : E →L[ℂ] E) :
    star (ckgGenDual β γ H A X) = ckgGenDual β γ H A (star X) := by
  have hG := kb_G_star (A := A) hβ hH hγm hγ
  have hG' : star (kbGd β γ H A) = kbG β γ H A := by rw [← hG, star_star]
  rw [kb_genDual_apply hβ hH hγm hγ, kb_genDual_apply hβ hH hγm hγ, star_add, star_add, star_mul,
    star_mul, hG, hG', star_sum, add_comm (star X * kbG β γ H A)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hint := (kb_term_integral (L := fun ω => star (oft β H (A a) ω)) (J := oft β H (A a))
    (ckg_integrable β hβ H (A a) hH γ hγm hγ).1 (ckg_integrable β hβ H (A a) hH γ hγm hγ).2.2 X).1
  simp only [star_star] at hint
  rw [kb_integral_star hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [star_smul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_assoc]

/-- **Detailed balance** on every finite-dimensional space. -/
theorem kb_detailed_balance [Nontrivial E] (hβ : 0 < β) (hH : IsSelfAdjoint H)
    (hγ : γ = gammaG β ∨ γ = gammaM β) (hA : ∃ σ : ι ≃ ι, ∀ a, A (σ a) = star (A a)) :
    IsKMSDetailedBalance (gibbsState β H) (ckgGen β γ H A) (ckgGenDual β γ H A) := by
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβ hγ
  have hdual := ca_isTraceDual_ckgGen β γ H A
  obtain ⟨w, hw⟩ := kb_sqrt β hβ.le H hH
  have h3 : ∀ X, ckgGen β γ H A (sqrtOp (gibbsState β H) * X * sqrtOp (gibbsState β H)) =
      sqrtOp (gibbsState β H) * ckgGenDual β γ H A X * sqrtOp (gibbsState β H) := fun X => by
    simp only [hw, smul_mul_assoc, mul_smul_comm, map_smul, kb_conj hβ hH hγ hA]
  refine ⟨hdual, fun X Y => ?_, h3⟩
  unfold kmsInner
  rw [kb_genDual_star hβ hH hγm hγb, ← h3, ca_tr_mul_comm _ Y, hdual, ca_tr_mul_comm]

end Generator

/-- **[CKG25, Theorem I.1]**: for `β > 0`, a self-adjoint `H` and jumps as in Theorem 1.2(b), both samplers satisfy
KMS detailed balance with respect to the Gibbs state. -/
theorem sampler_detailed_balance {n r : ℕ} {β : ℝ} {H : Qubits n →L[ℂ] Qubits n} {ι : Type} [Fintype ι] {γ : ℝ → ℝ}
    {A : ι → Qubits n →L[ℂ] Qubits n} (hβ : 0 < β) (hH : IsSelfAdjoint H) (hA : IsSamplerData r β γ A) :
    IsKMSDetailedBalance (gibbsState β H) (ckgGen β γ H A) (ckgGenDual β γ H A) := by
  have := h15_qubits_nontrivial n
  exact kb_detailed_balance hβ hH hA.1 hA.2.1.1

end PassiveMemory
