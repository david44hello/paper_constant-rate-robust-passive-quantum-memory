# Notes on scope

## Results of others

One: [CHLT26, Theorem 1.2], the existence of good quantum locally testable codes, a preprint of 2026 by Chen, Huang, Liu and Tang. It is the proposition `CHLT26`: there is a family of binary CSS codes with positive lengths `n_i → ∞`, `k ≥ α n`, distance at least `δ n`, row and column weights at most `w`, at least `c_m n` checks of each type, and the normalized soundness inequality for both check matrices. Only `main_1_3` has it as a hypothesis. `main_1_3_i`, `main_1_3_ii` and `main_1_3_iii` prove the three parts for every family with these properties.

The library declares no axiom.

## Where a Lean statement is wider than the print

1. **`StabCode`** asks only that the checks are commuting Hermitian Pauli operators with `C_a² = 1`. A check may be `±1`, `-1` may lie in the stabilizer group, and `k = 0` is allowed. The storage statements for the local, the filtered and the unitary dynamics hold for all of them. If the code space is zero, there is no reference state `τ₀`, and for `main_1_4` and `main_1_4_unitary` nothing is claimed. A code space of dimension one (`k = 0`) is allowed. `main_1_4_fixed_temperature` (storage for the samplers, mixing times, gap) asks for checks not equal to `±1` and a code space of dimension at least two, as the print does.
2. **`LocalDynamics`** asks for local operators `T_μ` only. The operators `S_μ` may be arbitrary, and only the sum of all terms has to annihilate the trace.
3. **`FilteredDynamics`** allows arbitrary contractions `W_k(τ)`. A phase of a complex measure is a part of the operators.
4. **`IsPerturbation`** asks that the sum `V` is self-adjoint, not every term.
5. **Theorem 1.2 (c)** holds for `n > 10 (r Δ / s + r) / d₀`, which follows from the printed `n ≥ n_loc`, and with `r` in place of `r_*`. The bound of Theorem 1.4 for the unitary evolution has the printed form of `n_loc^bar`, also with `r`.
6. **Theorem 1.3 (ii)** separates any two orthogonal unit vectors of the code space, not only the `2^k` basis codewords.
7. **Row weights and the rate** (parts of (Q1) and (Q2)) are not needed in Theorems 1.1, 1.2 and 1.4, except for the form of Theorem 1.1 that starts from the usual soundness.

## Points where the forms differ

1. **One index set for the local terms.** In `LocalDynamics` the terms `T_μ(t)`, `S_μ(t)` have one finite index set for all times. An evolution whose number of terms grows without bound in time must first be written with a fixed set, for example in matrix units on each support. This changes the constant `K₀` by a factor that depends on `r_dyn` only. The theorems hold for every `K₀`.
2. **The evolution.** For the local and the filtered class, `Φ_t` is a family of channels that solves the master equation in integrated form, for every operator `X`: `Φ_t(X) - X = ∫₀ᵗ L_u(Φ_u(X)) du`. This is the printed "absolutely continuous CPTP evolution". For the samplers `Φ_t = exp(t κ ℒ_β)` is constructed.
3. **Order of the constants.** The sizes `n₀`, `n₁`, `n₂` stand before the code, the perturbation and the evolution. In `main_1_1`, `main_1_2_a` and `main_1_4` they stand before `β`, too. In `main_1_2_b` and `main_1_4_fixed_temperature` the inverse temperature is fixed first. In `main_1_4_fixed_temperature` one `n₀` serves all clauses, so it may depend on `ε`, `c''` and the rates as well. In Theorem 1.3, "for all large members of the family" does not depend on `β` for the local, the filtered and the unitary storage. It depends on `β` for the samplers, and on `β` with `ε` or `c''` in (ii) and (iii).
4. **`T = 0`** in Theorem 1.3 is the unitary statement, as in the print.
5. **The logical space** is any Hilbert space `L` with an isometry `W` onto the code space. The decoder takes values on the code space, and `W†(·)W` carries them to `L`.
6. **The reference state `τ₀`** of the reachability decoder is a density operator on the code space, as in the print.
7. **Detailed balance of the samplers** is proved in Lean, where the print cites it. The statement of Theorem 1.3 (iii) for them is the same.

## Conventions

- The space of `n` qubits is `ℂ^(𝔽₂ⁿ)`. `pauli x z` maps `|y⟩` to `(-1)^{z·y} |y + x⟩`, without the phase `i`. The phases of representatives and noise operators cancel, because these enter as `E · E†` or in linear spans. The checks of a `StabCode` carry their phase `ph` as data.
- `SupportedOn T S`: `T` commutes with `X_i` and `Z_i` for every qubit `i` outside `S`.
- `traceNorm X` is the supremum of `|Tr(A X)|` over `‖A‖ ≤ 1`. The set is bounded, so the supremum is the true one.
- `DiamondLe Φ δ`: `‖(Φ ⊗ id_R)(X)‖₁ ≤ δ ‖X‖₁` for every finite-dimensional `R` and every operator `X`, not only for states.
- `DistAtLeast` speaks of all Pauli strings `X(x) Z(z)`. This is equivalent to the bound for `min(d_X, d_Z)`.
- The signs of the samplers are those of [CKG25, Eqs. (1.1) and (1.3)]: `e^{itH} A e^{-itH}`, the phase `e^{-iωt}`, and `-i[B, ρ] + Φ(ρ)`. The proof of detailed balance confirms them.
- "For all large members of the family" is `∀ᶠ i in atTop`.

## Lean's default values

- The weight of the shifted-Metropolis sampler is not integrable, and Lean gives the value `0` to the integral of a function that is not integrable. `sec_5_3_integrable` proves that the three frequency integrands of the generator are integrable for `β > 0`. The main theorems have `β ≥ β₀ > 0`.
- Mixing times take values in `[0, ∞]`, and the infimum of the empty set is `∞`, as in the print.
- `kmsGap` is an infimum of real numbers. For the Gibbs state on `n ≥ 1` qubits the set is not empty and bounded below, so the default value does not occur. This is a remark, not a Lean statement.
- For `Δ = 0` the weight of the noise is a quotient with denominator `0`, which is `0` in Lean. `main_1_2_c` assumes `Δ ≥ 1`, as the print does. In the theorems for all large `n` the case `Δ = 0` does not occur: a code without checks has distance 1 and energy barrier 0.

## The hypotheses can hold together

The conditions on the code in Theorems 1.1 and 1.2 can hold: the checks `X_1, …, X_n` give a code with `s = 1` and `Δ = 1`. This is a remark, not a Lean statement, and with `k = 0` this code stores nothing. With `k = Θ(n)` the hypotheses hold for the codes of [CHLT26, Theorem 1.2]. That is how `main_1_3` is proved. For Theorem 1.4, `sec_7_example` shows that linear distance and linear energy confinement give a linear barrier.

The unitary evolution and the samplers exist for every `V`. For Theorem 1.1 the paper itself says that it constructs no nontrivial dissipative generator in the class when `[H₀, V] ≠ 0`. The Lean statement is, like the print, for every evolution in the class.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
