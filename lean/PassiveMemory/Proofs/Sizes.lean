-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Threshold

/-!
# Size conditions hold for all large `n`

The main theorems need, for the system size `n`, three linear conditions
(`1 ≤ n`, `n` above a fixed multiple of the locality constants, `max 1 (r Δ) ≤ λ n`) and one
condition of the form "a polynomial in `n` (with a real power `n ^ α`) is at most
`exp (κ₀ n / 4)`". Each linear condition holds eventually along the naturals. For the
exponential condition we bound the left side, for `n ≥ 1`, by a constant times a natural power of
`n`, and use that such a power is eventually below `exp (κ n / 4)` for every `κ > 0`. The
logarithmic term is handled by `log x ≤ x - 1`.
-/

@[expose] public section

namespace PassiveMemory

open Filter

/-- The confinement exponent is positive for positive `λ` and `B`. -/
theorem h6_kappa0_pos (lam B : ℝ) (hlam : 0 < lam) (hB : 0 < B) : 0 < kappa0 lam B := by
  unfold kappa0 eta
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact lt_min (by positivity) hlog

/-- The exponent used by the size conditions is positive. -/
theorem h6_kappa_sizes_pos (Δ rstar : ℕ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) :
    0 < kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) :=
  h6_kappa0_pos _ _ (by positivity) (lt_max_of_lt_left one_pos)

/-- The three linear size conditions hold eventually along the naturals. -/
theorem h6_eventually_linear (Δ rstar : ℕ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n ∧
      max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n := by
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hgt := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (10 * ((rstar : ℝ) * Δ / s + rstar) / d₀)
  have hge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max 1 ((rstar : ℝ) * Δ) / (s * d₀ / 80))
  filter_upwards [eventually_ge_atTop 1, hgt, hge] with n h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  rw [div_le_iff₀ hlam] at h3
  linarith

/-- If a property holds eventually, then from some size on it holds together with the three
linear size conditions. -/
theorem h6_sizes_of_eventually (Δ rstar : ℕ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (P : ℕ → Prop) (hP : ∀ᶠ n : ℕ in atTop, P n) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n ∧
      max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n ∧ P n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((h6_eventually_linear Δ rstar s d₀ hs hd₀).and hP)
  exact ⟨n₀, fun n hn => ⟨(hn₀ n hn).1.1, (hn₀ n hn).1.2.1, (hn₀ n hn).1.2.2, (hn₀ n hn).2⟩⟩

/-- A sequence bounded, for `n ≥ 1`, by a nonnegative constant times `n ^ k` is eventually below
`exp (κ n / 4)` for every `κ > 0`. -/
theorem h6_eventually_of_bound (f : ℕ → ℝ) (C κ : ℝ) (k : ℕ) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hb : ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ k) :
    ∀ᶠ n : ℕ in atTop, f n ≤ Real.exp (κ * n / 4) := by
  filter_upwards [nz_eventually_const_mul_pow_le_exp (C + 1) κ k (by linarith) hκ,
    eventually_ge_atTop 1] with n hn h1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hpow : 0 ≤ (n : ℝ) ^ k := pow_nonneg (zero_le_one.trans h1') k
  calc f n ≤ C * (n : ℝ) ^ k := hb n h1
    _ ≤ (C + 1) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right (by linarith) hpow
    _ ≤ Real.exp (κ * n / 4) := hn

/-- For `a ≥ 0` and `x ≥ 1`, `log (2 + a x) ≤ (1 + a) x`, from `log y ≤ y - 1`. -/
theorem h6_log_le (a x : ℝ) (ha : 0 ≤ a) (hx : 1 ≤ x) : Real.log (2 + a * x) ≤ (1 + a) * x := by
  have hax : 0 ≤ a * x := mul_nonneg ha (zero_le_one.trans hx)
  have hlog := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + a * x)
  nlinarith

/-- For `x ≥ 1`, the bracket of the sampler condition is at most a constant times `x ^ 3`. -/
theorem h6_bracket_le (Cb b Cβ a x : ℝ) (hCb : 0 ≤ Cb) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 ≤ x) :
    2 + 2 * (Cb * Real.log (2 + a * x)) + b * x ^ 2 + Cβ * x ^ 3 ≤
      (2 + 2 * Cb * (1 + a) + b + Cβ) * x ^ 3 := by
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have h2 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
  have h3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
  have hCa : 0 ≤ Cb * (1 + a) := mul_nonneg hCb (by linarith)
  have hlog : Cb * Real.log (2 + a * x) ≤ Cb * (1 + a) * x ^ 3 :=
    calc Cb * Real.log (2 + a * x) ≤ Cb * ((1 + a) * x) :=
          mul_le_mul_of_nonneg_left (h6_log_le a x ha hx) hCb
      _ = Cb * (1 + a) * x := by ring
      _ ≤ Cb * (1 + a) * x ^ 3 := mul_le_mul_of_nonneg_left h2 hCa
  have hb3 : b * x ^ 2 ≤ b * x ^ 3 := mul_le_mul_of_nonneg_left h3 hb
  nlinarith

/-- For `x ≥ 1`, the left side of the sampler condition is at most a constant times
`x ^ (⌈|c₀|⌉₊ + 3)`. -/
theorem h6_sampler_le (c₀ Cb b Cβ a x : ℝ) (hCb : 0 ≤ Cb) (hb : 0 ≤ b) (hCβ : 0 ≤ Cβ)
    (ha : 0 ≤ a) (hx : 1 ≤ x) :
    (1 + Real.sqrt 3) * (x ^ c₀ * (2 + 2 * (Cb * Real.log (2 + a * x)) + b * x ^ 2 + Cβ * x ^ 3))
      ≤ (1 + Real.sqrt 3) * (2 + 2 * Cb * (1 + a) + b + Cβ) * x ^ (⌈|c₀|⌉₊ + 3) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hD : 0 ≤ 2 + 2 * Cb * (1 + a) + b + Cβ := by
    have := mul_nonneg hCb (by linarith : (0 : ℝ) ≤ 1 + a)
    linarith
  have hD3 : 0 ≤ (2 + 2 * Cb * (1 + a) + b + Cβ) * x ^ 3 := mul_nonneg hD (pow_nonneg hx0 3)
  have h1 := mul_le_mul_of_nonneg_left (h6_bracket_le Cb b Cβ a x hCb hb ha hx)
    (Real.rpow_nonneg hx0 c₀)
  have h2 := mul_le_mul_of_nonneg_right (nz_rpow_le_pow_ceil c₀ hx) hD3
  calc (1 + Real.sqrt 3) * (x ^ c₀ * (2 + 2 * (Cb * Real.log (2 + a * x)) + b * x ^ 2 +
        Cβ * x ^ 3))
      ≤ (1 + Real.sqrt 3) * (x ^ ⌈|c₀|⌉₊ * ((2 + 2 * Cb * (1 + a) + b + Cβ) * x ^ 3)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = (1 + Real.sqrt 3) * (2 + 2 * Cb * (1 + a) + b + Cβ) * x ^ (⌈|c₀|⌉₊ + 3) := by
        rw [pow_add]; ring

/-- Size conditions for the local dynamics: they hold for all large `n`. -/
theorem size_local (Δ rstar : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n ∧
      max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n ∧
      (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
        Real.exp (kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) * n / 4) := by
  apply h6_sizes_of_eventually Δ rstar s d₀ hs hd₀
  exact eventually_atTop.mpr (thm_1_1_n0_proof K₀ α₀ _ (s * d₀ / 80 / 4) hK₀
    (h6_kappa_sizes_pos Δ rstar s d₀ hs hd₀) (by positivity))

/-- Size conditions for the filtered dynamics: they hold for all large `n`. -/
theorem size_filtered (Δ rstar : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n ∧
      max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n ∧
      (1 + Real.sqrt 3) * ((16 + 8 * (s * d₀ / 80 / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
        Real.exp (kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) * n / 4) := by
  apply h6_sizes_of_eventually Δ rstar s d₀ hs hd₀
  obtain ⟨n₀, hn₀⟩ := thm_1_1_n0_proof (8 * K₀) α₀ _ (s * d₀ / 80 / 4 / 2) (by positivity)
    (h6_kappa_sizes_pos Δ rstar s d₀ hs hd₀) (by positivity)
  refine eventually_atTop.mpr ⟨n₀, fun n hn => ?_⟩
  convert hn₀ n hn using 1
  ring

/-- Size conditions for the sampler: they hold for all large `n`. -/
theorem size_sampler (Δ rstar : ℕ) (s d₀ β c₀ Cb C₁ Cβ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hβ : 0 ≤ β)
    (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ 10 * ((rstar : ℝ) * Δ / s + rstar) / d₀ < n ∧
      max 1 ((rstar : ℝ) * Δ) ≤ s * d₀ / 80 * n ∧
      (1 + Real.sqrt 3) * ((n : ℝ) ^ c₀ *
          (2 + 2 * (Cb * Real.log (2 + β * ((Δ : ℝ) + s * d₀ / 80 / 4) * n)) +
            C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 + Cβ * (n : ℝ) ^ 3)) ≤
        Real.exp (kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) * n / 4) := by
  apply h6_sizes_of_eventually Δ rstar s d₀ hs hd₀
  have ha : 0 ≤ β * ((Δ : ℝ) + s * d₀ / 80 / 4) := mul_nonneg hβ (by positivity)
  have hb : 0 ≤ C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 :=
    mul_nonneg (mul_nonneg hC₁ (sq_nonneg _)) (sq_nonneg _)
  have hD : 0 ≤ (1 + Real.sqrt 3) *
      (2 + 2 * Cb * (1 + β * ((Δ : ℝ) + s * d₀ / 80 / 4)) +
        C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 + Cβ) := by
    have := mul_nonneg hCb (by linarith : (0 : ℝ) ≤ 1 + β * ((Δ : ℝ) + s * d₀ / 80 / 4))
    have hsum : 0 ≤ 2 + 2 * Cb * (1 + β * ((Δ : ℝ) + s * d₀ / 80 / 4)) +
        C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 + Cβ := by linarith
    exact mul_nonneg (by positivity) hsum
  refine h6_eventually_of_bound _ _ _ (⌈|c₀|⌉₊ + 3) hD
    (h6_kappa_sizes_pos Δ rstar s d₀ hs hd₀) (fun n hn => ?_)
  exact h6_sampler_le c₀ Cb _ Cβ _ n hCb hb hCβ ha (by exact_mod_cast hn)

end PassiveMemory
