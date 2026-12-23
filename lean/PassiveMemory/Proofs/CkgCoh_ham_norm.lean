-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The norm of the perturbed check Hamiltonian

For a CSS code with combined qubit incidence at most `Δ`, the check Hamiltonian `H₀` satisfies
`0 ≤ ⟨x, H₀ x⟩ ≤ Δ n ‖x‖²`. Since `H₀` is self-adjoint, its norm is the supremum of
`|⟨x, H₀ x⟩| / ‖x‖²`, so `‖H₀‖ ≤ Δ n`. With `‖V‖ ≤ ε n` the triangle inequality gives
`‖H₀ + V‖ ≤ (Δ + ε) n`.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The Rayleigh quotient of the check Hamiltonian lies in `[0, Δ n]` in absolute value. -/
theorem j13_rayleigh_le {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (x : Qubits n) : |(checkHam C).rayleighQuotient x| ≤ (Δ : ℝ) * n := by
  have hb := (app_b_check_bounds_proof Δ).1 mX mZ C hinc x
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      abs_zero]
    positivity
  · have hpos : 0 < ‖x‖ ^ 2 := by positivity
    rw [abs_div, abs_of_nonneg hb.1, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hb.2

/-- `‖H₀‖ ≤ Δ n`: the norm of a self-adjoint operator is the supremum of the absolute value of its
Rayleigh quotient. -/
theorem j13_checkHam_norm_le {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ)
    (hinc : C.IncidenceLe Δ) : ‖checkHam C‖ ≤ (Δ : ℝ) * n := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (qb_checkHam_selfAdjoint C).isSymmetric]
  exact ciSup_le fun x => j13_rayleigh_le C Δ hinc x

/-- `‖H₀ + V‖ ≤ (Δ + ε) n` for the check Hamiltonian `H₀` of a CSS code with combined qubit
incidence at most `Δ` and a perturbation with `‖V‖ ≤ ε n`. -/
theorem d56_ham_norm_pf {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ) (hV : ‖V‖ ≤ ε * n) :
    ‖checkHam C + V‖ ≤ (Δ + ε) * n := by
  calc ‖checkHam C + V‖ ≤ ‖checkHam C‖ + ‖V‖ := norm_add_le _ _
    _ ≤ (Δ : ℝ) * n + ε * n := add_le_add (j13_checkHam_norm_le C Δ hinc) hV
    _ = (Δ + ε) * n := by ring

end PassiveMemory
