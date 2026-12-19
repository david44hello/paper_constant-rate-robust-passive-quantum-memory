-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Css

/-!
# Instantiation with a family of good quantum locally testable codes

A family of CSS codes with linear rate and distance, bounded row and column weights, linearly many
checks of each type and normalized soundness satisfies the standing assumptions (Q1)–(Q3) with
uniform constants.
-/

public section

namespace PassiveMemory

/-- From the properties of the cited code family to (Q1)–(Q3) with uniform constants. -/
theorem thm_1_3_i_proof (α δ ρ cm : ℝ) (Δc : ℕ) (_hα : 0 < α) (_hδ : 0 < δ) (hρ : 0 < ρ)
    (hcm : 0 < cm) (_hΔc : 1 ≤ Δc)
    (hCHLT : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      α * n ≤ C.k ∧ C.DistAtLeast (δ * n) ∧ C.RowWtLe Δc ∧
      (∀ i : Fin n, (Finset.univ.filter fun a => C.HX a i ≠ 0).card ≤ Δc ∧
        (Finset.univ.filter fun b => C.HZ b i ≠ 0).card ≤ Δc) ∧
      cm * n ≤ mX ∧ cm * n ≤ mZ ∧ NormSound C.HX ρ ∧ NormSound C.HZ ρ) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ),
      C.RowWtLe Δc ∧ C.IncidenceLe (2 * Δc) ∧ α * n ≤ C.k ∧ C.DistAtLeast (δ * n) ∧
      C.Sound (ρ * cm) := by
  intro N
  obtain ⟨n, hNn, mX, mZ, C, hk, hd, hrow, hcol, hmX, hmZ, hX, hZ⟩ := hCHLT (max N 1)
  have hn : 0 < n := lt_of_lt_of_le (by omega) hNn
  refine ⟨n, (le_max_left N 1).trans hNn, mX, mZ, C, hrow, ?_, hk, hd, ?_⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := hcol i
    omega
  · exact prop_2_1_sound_proof C ρ cm hρ hcm hn hmX hmZ hX hZ

end PassiveMemory
