-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt

/-!
# A polynomial threshold below an exponential

A real power of `n`, times the linear factor `1 + ε₀ n` and a positive constant, is eventually
below `exp (κ₀ n / 4)` for every `κ₀ > 0`. We bound `n ^ α₀` by the natural power
`n ^ ⌈|α₀|⌉₊` for `n ≥ 1`, absorb the linear factor into one more power of `n`, and use that
every natural power of `x` is little-o of `exp (b x)` for `b > 0`.
-/

@[expose] public section

namespace PassiveMemory

open Filter Asymptotics

/-- For `n ≥ 1`, the real power `n ^ α` is at most the natural power `n ^ ⌈|α|⌉₊`. -/
theorem nz_rpow_le_pow_ceil (α : ℝ) {x : ℝ} (hx : 1 ≤ x) : x ^ α ≤ x ^ ⌈|α|⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx ((le_abs_self α).trans (Nat.le_ceil _))

/-- For `n ≥ 1`, the linear factor `1 + ε n` is at most `(1 + ε) n`. -/
theorem nz_one_add_mul_le {ε x : ℝ} (hx : 1 ≤ x) : 1 + ε * x ≤ (1 + ε) * x := by
  nlinarith

/-- The pointwise bound: for `n ≥ 1`,
`(1 + √3)(2 K n^α (1 + ε n)) ≤ C n^(⌈|α|⌉₊ + 1)` with `C = (1 + √3)(2 K (1 + ε))`. -/
theorem nz_lhs_le (K α ε x : ℝ) (hK : 0 < K) (hε : 0 < ε) (hx : 1 ≤ x) :
    (1 + Real.sqrt 3) * (2 * K * x ^ α * (1 + ε * x)) ≤
      (1 + Real.sqrt 3) * (2 * K * (1 + ε)) * x ^ (⌈|α|⌉₊ + 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow := nz_rpow_le_pow_ceil α hx
  have hlin := nz_one_add_mul_le (ε := ε) hx
  have hrpow0 : 0 ≤ x ^ α := Real.rpow_nonneg hx0 α
  have hlin0 : 0 ≤ 1 + ε * x := by positivity
  have hmain : x ^ α * (1 + ε * x) ≤ x ^ ⌈|α|⌉₊ * ((1 + ε) * x) :=
    mul_le_mul hpow hlin hlin0 (pow_nonneg hx0 _)
  have hs : 0 ≤ 1 + Real.sqrt 3 := by positivity
  calc (1 + Real.sqrt 3) * (2 * K * x ^ α * (1 + ε * x))
      = (1 + Real.sqrt 3) * (2 * K) * (x ^ α * (1 + ε * x)) := by ring
    _ ≤ (1 + Real.sqrt 3) * (2 * K) * (x ^ ⌈|α|⌉₊ * ((1 + ε) * x)) := by
        gcongr
    _ = (1 + Real.sqrt 3) * (2 * K * (1 + ε)) * x ^ (⌈|α|⌉₊ + 1) := by ring

/-- Eventually along the naturals, `C n^k ≤ exp (κ n / 4)` for any constant `C > 0`. -/
theorem nz_eventually_const_mul_pow_le_exp (C κ : ℝ) (k : ℕ) (hC : 0 < C) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k ≤ Real.exp (κ * n / 4) := by
  have hlo : (fun x : ℝ => x ^ k) =o[atTop] (fun x => Real.exp (κ / 4 * x)) :=
    isLittleO_pow_exp_pos_mul_atTop k (by positivity)
  have hev := (hlo.comp_tendsto tendsto_natCast_atTop_atTop).def (inv_pos.mpr hC)
  filter_upwards [hev] with n hn
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast,
    abs_of_pos (Real.exp_pos _)] at hn
  have hexp : Real.exp (κ / 4 * n) = Real.exp (κ * n / 4) := by ring_nf
  rw [hexp] at hn
  calc C * (n : ℝ) ^ k ≤ C * (C⁻¹ * Real.exp (κ * n / 4)) := by gcongr
    _ = Real.exp (κ * n / 4) := by field_simp

theorem thm_1_1_n0_proof (K₀ α₀ κ₀ ε₀ : ℝ) (hK₀ : 0 < K₀) (hκ₀ : 0 < κ₀) (hε₀ : 0 < ε₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + ε₀ * n)) ≤ Real.exp (κ₀ * n / 4) := by
  have hC : 0 < (1 + Real.sqrt 3) * (2 * K₀ * (1 + ε₀)) := by positivity
  have hev := (nz_eventually_const_mul_pow_le_exp _ κ₀ (⌈|α₀|⌉₊ + 1) hC hκ₀).and
    (eventually_ge_atTop 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hbound, hn1⟩ := hn₀ n hn
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact (nz_lhs_le K₀ α₀ ε₀ n hK₀ hε₀ hx).trans hbound

end PassiveMemory
