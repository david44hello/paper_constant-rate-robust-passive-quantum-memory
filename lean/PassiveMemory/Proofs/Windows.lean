-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided comparison of spectral windows

Test the Sylvester equation on a maximizing vector of the unknown map.
This gives the same bound for spectral blocks inside the original spaces,
without needing to choose coordinates on the ranges of projections.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

section Rectangular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [CompleteSpace F] in
theorem window_norm_attained (X : F →L[ℂ] E) (hX : 0 < ‖X‖) :
    ∃ y : F, ‖y‖ = 1 ∧ ‖X y‖ = ‖X‖ := by
  let := FiniteDimensional.proper ℂ F
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : F) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ X.continuous.norm.continuousOn
  have hle : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
  have hl : ‖X‖ ≤ ‖X y‖ := by
    refine opNorm_le_of_unit_norm (norm_nonneg _) fun z hz => hmax ?_
    simp [Metric.mem_closedBall, hz]
  have hge : 1 ≤ ‖y‖ := by
    apply le_of_mul_le_mul_left _ hX
    rw [mul_one]
    exact hl.trans (X.le_opNorm y)
  refine ⟨y, le_antisymm hle hge, le_antisymm ?_ hl⟩
  exact (X.le_opNorm y).trans (mul_le_of_le_one_right hX.le hle)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem window_adjoint_max (X : F →L[ℂ] E) (y : F) (hy : ‖y‖ = 1) (hm : ‖X y‖ = ‖X‖) :
    (X†) (X y) = (RCLike.ofReal (‖X‖ ^ 2) : ℂ) • y := by
  have hnorm : ‖(RCLike.ofReal (‖X‖ ^ 2) : ℂ) • y‖ = ‖X‖ ^ 2 := by
    rw [norm_smul, hy, mul_one, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
  · rw [hnorm, sq]
    simpa only [LinearIsometryEquiv.norm_map, hm] using (X†).le_opNorm (X y)
  · rw [hnorm, inner_smul_right, adjoint_inner_left, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq, hm, ← sq]

omit [FiniteDimensional ℂ E] in
/-- Sylvester estimate restricted to the high range on the left and the low range on the right. -/
theorem window_sylvester (A₁ : E →L[ℂ] E) (A₂ Q : F →L[ℂ] F) (X : F →L[ℂ] E)
    (u v : ℝ) (hQ : ‖Q‖ ≤ 1) (hQQ : Q * Q = Q) (hXQ : X ∘L Q = X)
    (hu : ∀ y : F, u * ‖X y‖ ^ 2 ≤ RCLike.re ⟪A₁ (X y), X y⟫_ℂ)
    (hv : ∀ y : F, Q y = y → RCLike.re ⟪A₂ y, y⟫_ℂ ≤ v * ‖y‖ ^ 2) :
    (u - v) * ‖X‖ ≤ ‖A₁ ∘L X - X ∘L A₂‖ := by
  rcases (norm_nonneg X).eq_or_lt with hn | hn
  · rw [← hn, mul_zero]
    exact norm_nonneg _
  obtain ⟨z, hz, hmax⟩ := window_norm_attained X hn
  let y := Q z
  have hfix : Q y = y := DFunLike.congr_fun hQQ z
  have hxy : ‖X y‖ = ‖X‖ := by
    change ‖(X ∘L Q) z‖ = _
    rw [hXQ, hmax]
  have hy : ‖y‖ = 1 := by
    refine le_antisymm ((Q.le_opNorm z).trans ?_) ?_
    · rwa [hz, mul_one]
    · apply le_of_mul_le_mul_left _ hn
      rw [mul_one]
      simpa only [hxy] using (X.le_opNorm y)
  let Y := A₁ ∘L X - X ∘L A₂
  have hbound : RCLike.re ⟪Y y, X y⟫_ℂ ≤ ‖Y‖ * ‖X‖ := by
    refine (re_inner_le_norm _ _).trans ?_
    rw [hxy]
    exact mul_le_mul_of_nonneg_right (by simpa [hy] using Y.le_opNorm y) hn.le
  change RCLike.re ⟪A₁ (X y) - X (A₂ y), X y⟫_ℂ ≤ ‖Y‖ * ‖X‖ at hbound
  rw [inner_sub_left, map_sub, ← adjoint_inner_right X, window_adjoint_max X y hy hxy,
    inner_smul_right, RCLike.re_ofReal_mul] at hbound
  have hlow := hv y hfix
  rw [hy, one_pow, mul_one] at hlow
  have hhigh := hu y
  rw [hxy] at hhigh
  apply le_of_mul_le_mul_right _ hn
  change (u - v) * ‖X‖ * ‖X‖ ≤ ‖Y‖ * ‖X‖
  linarith only [hbound, hhigh, mul_le_mul_of_nonneg_left hlow (sq_nonneg ‖X‖)]

theorem lemma_3_1_proof {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [CompleteSpace F]
    (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F) (_h₁ : IsSelfAdjoint A₁) (_h₂ : IsSelfAdjoint A₂) (u v : ℝ)
    (huv : v < u) (hu : ∀ x : E, u * ‖x‖ ^ 2 ≤ RCLike.re ⟪A₁ x, x⟫_ℂ)
    (hv : ∀ y : F, RCLike.re ⟪A₂ y, y⟫_ℂ ≤ v * ‖y‖ ^ 2) (Y : F →L[ℂ] E) :
    (∃! X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y) ∧
      ∀ X : F →L[ℂ] E, A₁ ∘L X - X ∘L A₂ = Y → ‖X‖ ≤ ‖Y‖ / (u - v) := by
  -- The quadratic bounds alone suffice, even without self-adjointness.
  let L : (F →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] E) := {
    toFun := fun X => A₁ ∘L X - X ∘L A₂
    map_add' := by
      intro X Z
      ext x
      simp [add_sub_add_comm]
    map_smul' := by
      intro c X
      ext x
      simp [smul_sub] }
  have hbound (X : F →L[ℂ] E) : ‖X‖ ≤ ‖L X‖ / (u - v) := by
    rw [le_div_iff₀ (sub_pos.mpr huv), mul_comm]
    exact window_sylvester A₁ A₂ 1 X u v
      (by apply opNorm_le_of_unit_norm zero_le_one; intro x hx; simp [hx])
      (one_mul _) (by ext x; simp)
      (fun y => hu (X y)) (fun y _ => hv y)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero L]
    intro X hX
    have hx := hbound X
    rw [hX, norm_zero, zero_div] at hx
    exact norm_le_zero_iff.mp hx
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.mp hinj Y
  refine ⟨⟨X, hX, fun Z hZ => hinj (hZ.trans hX.symm)⟩, fun Z hZ => ?_⟩
  rw [← hZ]
  exact hbound Z

end Rectangular

/-- A single estimate in the ambient Hilbert space handles either direction. -/
theorem window_step {A D : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hD : IsSelfAdjoint D) (u v : ℝ) :
    (u - v) * ‖(1 - specProj A u) * specProj D v‖ ≤
      ‖(1 - specProj A u) * (A - D) * specProj D v‖ := by
  let P := 1 - specProj A u
  let Q := specProj D v
  have hPP : P * P = P := by
    unfold P
    rw [sub_mul, one_mul, mul_sub, mul_one, specProj_idem, sub_self, sub_zero]
  have hAP : A * P = P * A :=
    ((Commute.one_right A).sub_right (specProj_commute hA u)).eq
  have hDQ : D * Q = Q * D := (specProj_commute hD v).eq
  have h := window_sylvester A D Q (P * Q) u v (norm_specProj_le _ _) (specProj_idem _ _)
    (by change P * Q * Q = P * Q; rw [mul_assoc, show Q * Q = Q from specProj_idem _ _])
    (fun y => specProj_ge_energy hA u _ (DFunLike.congr_fun
      (show P * (P * Q) = P * Q by rw [← mul_assoc, hPP]) y))
    (specProj_le_energy hD v)
  change (u - v) * ‖P * Q‖ ≤ ‖A * (P * Q) - P * Q * D‖ at h
  rw [← mul_assoc, hAP, mul_assoc P Q D, ← hDQ, ← mul_assoc P D Q, ← sub_mul, ← mul_sub] at h
  exact h

/-- Lower the unperturbed upper cut, using the band constraint on the left of the overlap. -/
theorem window_step_left {A V : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    {B : ℝ} (hband : HasBandwidth A V B) (u v : ℝ) :
    (u - v) * ‖(1 - specProj A u) * specProj (A + V) v‖ ≤
      ‖V‖ * ‖(1 - specProj A (u - B)) * specProj (A + V) v‖ := by
  let P := 1 - specProj A u
  let Q := specProj (A + V) v
  let R := specProj A (u - B)
  have hzero : P * V * R = 0 := by
    simpa only [sub_add_cancel] using hband (u - B)
  have hfac : P * V * Q = P * V * ((1 - R) * Q) := by
    rw [← mul_assoc, mul_sub, mul_one, hzero, sub_zero]
  have h := window_step hA (hA.add hV) u v
  rw [show A - (A + V) = -V by abel, mul_neg, neg_mul, norm_neg] at h
  refine h.trans ?_
  change ‖P * V * Q‖ ≤ ‖V‖ * ‖(1 - R) * Q‖
  rw [hfac]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg V)
      (norm_one_sub_specProj_le hA u))) (norm_nonneg _))

/-- Raise the unperturbed lower cut, using the same band constraint on the right. -/
theorem window_step_right {A V : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    {B : ℝ} (hband : HasBandwidth A V B) (u v : ℝ) :
    (u - v) * ‖(1 - specProj (A + V) u) * specProj A v‖ ≤
      ‖V‖ * ‖(1 - specProj (A + V) u) * specProj A (v + B)‖ := by
  let P := 1 - specProj (A + V) u
  let Q := specProj A v
  let R := specProj A (v + B)
  have hzero : (1 - R) * V * Q = 0 := hband v
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hzero
  have hfac : P * V * Q = P * R * (V * Q) := by
    rw [mul_assoc R V Q] at hzero
    rw [mul_assoc P V Q, mul_assoc P R, ← hzero]
  have h := window_step (hA.add hV) hA u v
  rw [add_sub_cancel_left] at h
  refine h.trans ?_
  change ‖P * V * Q‖ ≤ ‖V‖ * ‖P * R‖
  rw [hfac, mul_comm ‖V‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg V)
      (norm_specProj_le A v))) (norm_nonneg _))

/-- A shift by one bandwidth halves the overlap while the separation exceeds half the gap.
Taking a ceiling keeps this effective even when the gap is smaller than one bandwidth. -/
theorem window_iterate (f : ℝ → ℝ) (B lam r : ℝ) (n : ℕ) (hB : 0 < B)
    (hlam : 0 < lam) (hn : 1 ≤ n) (hr : r ≤ lam * n / 4)
    (hf : ∀ d, 0 ≤ f d) (hle : ∀ d, f d ≤ 1)
    (hstep : ∀ d, d * f d ≤ r * f (d - B)) (d : ℝ) (hd : lam * n ≤ d) :
    f d ≤ Real.exp (-(eta lam B) * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < lam * n := mul_pos hlam hn'
  have loop (m : ℕ) (s : ℝ) (hs : m * B < s - lam * n / 2 + B) :
      f s ≤ (1 / 2 : ℝ) ^ m := by
    induction m generalizing s with
    | zero => simpa using hle s
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hs
      have hs' : lam * n / 2 < s := by linarith [mul_nonneg (Nat.cast_nonneg m) hB.le]
      have hfac : f s ≤ (1 / 2) * f (s - B) := by
        apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
        rw [← mul_assoc]
        exact (hstep s).trans (mul_le_mul_of_nonneg_right (by linarith) (hf _))
      rw [pow_succ']
      exact hfac.trans (mul_le_mul_of_nonneg_left (ih (s - B) (by linarith)) (by norm_num))
  let m := ⌈lam * n / (2 * B)⌉₊
  have hceil : (m : ℝ) < lam * n / (2 * B) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (m : ℝ) * B < d - lam * n / 2 + B := by
    have h := mul_lt_mul_of_pos_right hceil hB
    rw [add_mul, one_mul, show lam * n / (2 * B) * B = lam * n / 2 by field_simp] at h
    linarith
  refine (loop m d hb).trans ?_
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div],
    ← Real.exp_nat_mul, Real.exp_le_exp]
  have hm : lam * n / (2 * B) ≤ (m : ℝ) := Nat.le_ceil _
  calc
    _ ≤ lam * n / (2 * B) * -Real.log 2 :=
      mul_le_mul_of_nonpos_right hm (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
    _ = _ := by unfold eta; ring

theorem window_overlap_le_one {A D : E →L[ℂ] E} (hA : IsSelfAdjoint A) (u v : ℝ) :
    ‖(1 - specProj A u) * specProj D v‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_specProj_le D v)).trans (norm_one_sub_specProj_le hA u))

theorem lemma_3_2_proof (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - specProj H₀ (b * n)) * specProj (H₀ + V) (a * n)‖ ≤ Real.exp (-(eta lam B) * n) ∧
      ‖(1 - specProj (H₀ + V) (b * n)) * specProj H₀ (a * n)‖ ≤ Real.exp (-(eta lam B) * n) := by
  have hr : ‖V‖ ≤ lam * n / 4 := by
    refine hVn.trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
  have hgap : lam * n ≤ b * n - a * n := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n)
  constructor
  · let f := fun d : ℝ => ‖(1 - specProj H₀ (d + a * n)) * specProj (H₀ + V) (a * n)‖
    have hs (d : ℝ) : d * f d ≤ ‖V‖ * f (d - B) := by
      unfold f
      have h := window_step_left hH₀ hV hband (d + a * n) (a * n)
      rwa [add_sub_cancel_right, show d + a * n - B = d - B + a * n by ring] at h
    have h := window_iterate f B lam ‖V‖ n hB hlam hn hr (fun _ => norm_nonneg _)
      (fun _ => window_overlap_le_one hH₀ _ _) hs _ hgap
    simpa only [f, sub_add_cancel] using h
  · let f := fun d : ℝ => ‖(1 - specProj (H₀ + V) (b * n)) * specProj H₀ (b * n - d)‖
    have hs (d : ℝ) : d * f d ≤ ‖V‖ * f (d - B) := by
      unfold f
      have h := window_step_right hH₀ hV hband (b * n) (b * n - d)
      rwa [sub_sub_cancel, show b * n - d + B = b * n - (d - B) by ring] at h
    have h := window_iterate f B lam ‖V‖ n hB hlam hn hr (fun _ => norm_nonneg _)
      (fun _ => window_overlap_le_one (hH₀.add hV) _ _) hs _ hgap
    simpa only [f, sub_sub_cancel] using h

end PassiveMemory
