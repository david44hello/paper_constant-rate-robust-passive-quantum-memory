-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The difference `K(t) - K(-t)` of the Heisenberg evolution

For a self-adjoint `H` and `K(t) = e^{itH} K e^{-itH}`, the difference `K(t) - K(-t)` has norm at
most `2‖K‖` (each term has norm `‖K‖`) and at most `4‖H‖‖K‖|t|` (each of `K(±t) - K` has norm at
most `‖[K, H]‖ |t| ≤ 2‖H‖‖K‖|t|`, by integrating the commutator along the unitary group).
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct
open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [FiniteDimensional ℂ E] in
/-- `e^{-itH} e^{itH} = 1`. -/
theorem j4_exp_neg_mul (H : E →L[ℂ] E) (t : ℝ) :
    exp ((-t) • (Complex.I • H)) * exp (t • (Complex.I • H)) = 1 := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]

omit [FiniteDimensional ℂ E] in
/-- Conjugating by a unitary `U` with left inverse `V` moves the difference to a commutator:
`‖U K V - K‖ = ‖K U - U K‖`. -/
theorem j4_conj_sub (K U V : E →L[ℂ] E) (hu : U ∈ unitary (E →L[ℂ] E)) (hVU : V * U = 1) :
    ‖U * K * V - K‖ = ‖K * U - U * K‖ := by
  rw [← CStarRing.norm_mul_mem_unitary (U * K * V - K) hu, sub_mul, mul_assoc (U * K) V U, hVU,
    mul_one]
  exact norm_sub_rev _ _

omit [FiniteDimensional ℂ E] in
/-- `‖[K, H]‖ ≤ 2‖H‖‖K‖`. -/
theorem j4_comm_norm (H K : E →L[ℂ] E) : ‖K * H - H * K‖ ≤ 2 * ‖H‖ * ‖K‖ := by
  calc ‖K * H - H * K‖ ≤ ‖K * H‖ + ‖H * K‖ := norm_sub_le _ _
    _ ≤ ‖K‖ * ‖H‖ + ‖H‖ * ‖K‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖H‖ * ‖K‖ := by ring

omit [FiniteDimensional ℂ E] in
/-- `‖K(t) - K‖ = ‖[K, e^{itH}]‖ ≤ ‖[K, H]‖ |t|`. -/
theorem j4_heis_sub_self {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (K : E →L[ℂ] E) (t : ℝ) :
    ‖heis H K t - K‖ ≤ ‖K * H - H * K‖ * |t| := by
  have hd := duhamel_on_cut hH (Commute.one_right H) K t
  simp only [mul_one] at hd
  rw [heis_eq, j4_conj_sub K _ _ (evolution_unitary hH t) (j4_exp_neg_mul H t)]
  exact hd

omit [FiniteDimensional ℂ E] in
/-- `‖K(t) - K‖ ≤ 2‖H‖‖K‖|t|`. -/
theorem j4_heis_sub_self_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (K : E →L[ℂ] E) (t : ℝ) :
    ‖heis H K t - K‖ ≤ 2 * ‖H‖ * ‖K‖ * |t| :=
  (j4_heis_sub_self hH K t).trans
    (mul_le_mul_of_nonneg_right (j4_comm_norm H K) (abs_nonneg t))

/-- For self-adjoint `H` and `K(t) = e^{itH} K e^{-itH}`:
`‖K(t) - K(-t)‖ ≤ 2‖K‖` and `‖K(t) - K(-t)‖ ≤ 4‖H‖‖K‖|t|`. -/
theorem d56_heis_diff_pf (H K : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖heis H K t - heis H K (-t)‖ ≤ 2 * ‖K‖ ∧
      ‖heis H K t - heis H K (-t)‖ ≤ 4 * ‖H‖ * ‖K‖ * |t| := by
  constructor
  · calc ‖heis H K t - heis H K (-t)‖ ≤ ‖heis H K t‖ + ‖heis H K (-t)‖ := norm_sub_le _ _
      _ = 2 * ‖K‖ := by rw [norm_heis_eq hH, norm_heis_eq hH]; ring
  · have h1 := j4_heis_sub_self_le hH K t
    have h2 := j4_heis_sub_self_le hH K (-t)
    rw [abs_neg] at h2
    calc ‖heis H K t - heis H K (-t)‖ = ‖(heis H K t - K) - (heis H K (-t) - K)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖heis H K t - K‖ + ‖heis H K (-t) - K‖ := norm_sub_le _ _
      _ ≤ 2 * ‖H‖ * ‖K‖ * |t| + 2 * ‖H‖ * ‖K‖ * |t| := add_le_add h1 h2
      _ = 4 * ‖H‖ * ‖K‖ * |t| := by ring

end PassiveMemory
