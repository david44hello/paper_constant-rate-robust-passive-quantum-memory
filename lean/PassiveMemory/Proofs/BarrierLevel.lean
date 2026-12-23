-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The level condition for a linear Pauli energy barrier

Set `h = b / 2`, `λ = b / 32`, `B = max(1, r_* Δ)`, the level `E_* = ⌊3 b n / 4⌋` and the size
`n_loc^bar = 1 + ⌈max(4 (r_* Δ + 1) / b, B / λ)⌉`. For every `n ≥ n_loc^bar`:

* `n > 4 (r_* Δ + 1) / b` gives `3 b n / 4 - 1 > b n / 2 + r_* Δ`, and `E_* > 3 b n / 4 - 1`, so
  `h n + r_* Δ ≤ E_*`;
* `E_* ≤ 3 b n / 4 < b n ≤ E_bar`, so the Pauli energy barrier exceeds `E_*`;
* `n > B / λ` gives `B ≤ λ n`.
-/

public section

namespace PassiveMemory

/-- A natural number `n ≥ 1 + ⌈x⌉` is larger than `x`. -/
theorem e3_lt_of_one_add_ceil_le (x : ℝ) (n : ℕ) (hn : 1 + ⌈x⌉₊ ≤ n) : x < n := by
  have hc := Nat.le_ceil x
  have hn' : (1 : ℝ) + ⌈x⌉₊ ≤ n := by exact_mod_cast hn
  linarith

/-- If `4 (X + 1) / b < n` with `b > 0`, then `b n / 2 + X < ⌊3 b n / 4⌋`. -/
theorem e3_level_low (b X : ℝ) (hb : 0 < b) (n : ℕ) (h : 4 * (X + 1) / b < n) :
    b / 2 * n + X < ⌊3 * b * n / 4⌋₊ := by
  rw [div_lt_iff₀ hb] at h
  have hlo := Nat.sub_one_lt_floor (3 * b * n / 4)
  linarith

/-- If `B / (b / 32) < n` with `b > 0`, then `B ≤ b n / 32`. -/
theorem e3_band (b B : ℝ) (hb : 0 < b) (n : ℕ) (h : B / (b / 32) < n) : B ≤ b / 32 * n := by
  rw [div_lt_iff₀ (by positivity)] at h
  linarith

/-- For `b > 0` and `n ≥ 1`, the level `⌊3 b n / 4⌋` lies below `b n`. -/
theorem e3_level_lt (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    (⌊3 * b * n / 4⌋₊ : ℝ) < b * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbn : 0 < b * n := mul_pos hb (by linarith)
  have hhi := Nat.floor_le (show (0 : ℝ) ≤ 3 * b * n / 4 by positivity)
  linarith

/-- **Section 7**, the level condition (7.2): for a Pauli stabilizer code on `n` qubits with Pauli
energy barrier `E_bar ≥ b n` (`b > 0`), set `h = b / 2`, `λ = b / 32`, `B = max(1, r_* Δ)`,
`E_* = ⌊3 b n / 4⌋` and `n_loc^bar = 1 + ⌈max(4 (r_* Δ + 1) / b, B / λ)⌉`. For every
`n ≥ n_loc^bar`: `h n + r_* Δ ≤ E_*`, the barrier exceeds `E_*` (`E_* < E_bar`), and `B ≤ λ n`. -/
theorem sec_7_level_proof {n m : ℕ} (S : StabCode n m) (Δ rstar : ℕ) (b : ℝ) (hb : 0 < b)
    (hbar : S.BarrierAtLeast (b * n))
    (hn : 1 + ⌈max (4 * ((rstar : ℝ) * Δ + 1) / b) (max 1 ((rstar : ℝ) * Δ) / (b / 32))⌉₊ ≤ n) :
    b / 2 * n + (rstar : ℝ) * Δ ≤ ⌊3 * b * n / 4⌋₊ ∧ S.BarrierGt ⌊3 * b * n / 4⌋₊ ∧
      max 1 ((rstar : ℝ) * Δ) ≤ b / 32 * n := by
  have hlt := e3_lt_of_one_add_ceil_le _ n hn
  refine ⟨(e3_level_low b _ hb n ((le_max_left _ _).trans_lt hlt)).le,
    hbar _ (e3_level_lt b hb n ((Nat.le_add_right 1 _).trans hn)),
    e3_band b _ hb n ((le_max_right _ _).trans_lt hlt)⟩

end PassiveMemory
