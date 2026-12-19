# What to read

This folder proves in Lean 4 the main theorems of the paper on `n` qubits, in diamond norm, with the decoder as a channel: Theorem 1.1, Theorem 1.2(a) and Theorem 1.2(c) with no hypothesis taken from another paper; Theorem 1.2(b) for the Gibbs samplers constructed in Lean from the jump operators, given only [CKG25, Theorem I.1]; Theorem 1.3(i) from the code family of [CHLT26, Theorem 1.2]; Theorem 1.3(ii) and (iii), each as one theorem for the local and for the filtered dynamics, and for Gibbs samplers in an abstract form that takes the bounds of Propositions 5.5 and 5.6 as hypotheses; and Theorem 1.4 with its last sentence, its sampler parts given the bounds of Propositions 5.5 and 5.6 for the reachability decoder. It also proves the results these rest on, among them Lemma 5.3, Corollary 5.4 and Propositions 5.5 and 5.6 for the constructed samplers. `Paper/Statements.lean` states 78 theorems. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) has 81 rows: 78 rows name a theorem (69 PROVED, 8 PROVED GIVEN, 1 PROVED FROM CITED), and 3 rows have no theorem (1 CITED, 2 not formalized). No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms.

## How to trust the result

Read three things. The proofs in `PassiveMemory/Proofs/` need not be read: Lean checks them.

1. The definitions, `PassiveMemory/Defs/*.lean` (13 files). They say what the words mean. Each definition a reader must check is described below in one or two sentences.
2. The statements, `PassiveMemory/Paper/Statements.lean`. They say what is claimed. Each theorem is named for its result in the paper; the docstring above it gives the statement in the paper's notation.
3. [../comparator/Challenge.lean](../comparator/Challenge.lean). It repeats the statements with their proofs left open and imports only the definition files and Mathlib. `lake comparator` checks that the library proves exactly these statements.

Two facts hold for every theorem below.

- **The evolution maps are channels by hypothesis.** A storage theorem takes a family `Φ_t` (`t ≥ 0`) of channels that satisfies the master equation of the generator in integrated form. The exponential `e^{tL}` is not constructed, and the fact that it is a channel is not proved in Lean.
- **Every hypothesis taken from a cited paper is a named hypothesis of the theorem.** All such hypotheses are listed under "Proved given named hypotheses" below. No other theorem uses a result of another paper.

## The definitions

`Defs/Operators.lean`: operators are continuous linear maps `E →L[ℂ] E` on a finite-dimensional complex inner product space `E`, with the operator norm. Products are compositions.

- `specProj A t` is the spectral projection `1{A ≤ t}` of a self-adjoint operator `A`, by the continuous functional calculus. The paper's `P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H ≤ a n}` are `specProj H₀ (a * n)` and `specProj (H₀ + V) (a * n)`.
- `tr` is the trace, `gibbsWeight β H = exp(-β H)`, and `gibbsState β H = exp(-β H) / Tr exp(-β H)`. A density operator (`IsDensity`) is positive with trace one.
- `HasBandwidth H₀ A B` says that `A` maps `ran 1{H₀ ≤ t}` into `ran 1{H₀ ≤ t + B}` for every real `t`.
- `eta λ B = λ log 2 / (2B)` and `kappa0 λ B = min(η, log 2)` are the exponents `η` and `κ₀` of the paper.

`Defs/CSS.lean`: a binary CSS code is a pair of check matrices `H_X`, `H_Z` over `𝔽₂` with `H_X H_Zᵀ = 0`. The Pauli string `X(x)Z(z)` is the pair of vectors `(x, z)`, with weight `pauliWt x z` and syndrome `(H_Z x, H_X z)`. The number of logical qubits is `k = n - rank H_X - rank H_Z`. `DistAtLeast d` says that every Pauli string that commutes with all checks and is not in the stabilizer group has weight at least `d`. `Sound s` is the condition (Q3), `NormSound` is the normalized soundness inequality, and `RowWtLe`, `IncidenceLe` are the two halves of (Q1).

`Defs/Qubits.lean`: the space of `n` qubits is `ℂ^{𝔽₂ⁿ}`. `pauli x z` maps `|y⟩` to `(-1)^{z·y} |y + x⟩`. An operator is supported on a set `S` of qubits (`SupportedOn`) when it commutes with `X_i` and `Z_i` for every qubit `i` outside `S`. `checkHam C` is the violated-check Hamiltonian `H₀ = Σ_a (I - C_a)/2` of the code `C`.

`Defs/Decoder.lean`: syndromes `(j_Z, j_X)`, the feasible syndromes, the code space projection `codeProj = 1{H₀ ≤ 0}`, a choice of minimum-weight representatives `E_j` (`MinWeightReps`, with the identity for the zero syndrome), and the decoded observable `decObs E A = Σ_j E_j A E_j†` of an operator `A` on the code space. In the paper's coordinates this is `I_syn ⊗ A`.

`Defs/DecoderRef.lean`: the same with a reference system `R`: `decObsRef E R A = Σ_j (E_j ⊗ I) A (E_j ⊗ I)†` for `A` supported on `(code space) ⊗ R`, which is `(𝒟† ⊗ id_R)(A)`. `R` is any finite-dimensional complex inner product space.

`Defs/Lindblad.lean`: the local generator `L(ρ) = -iγ[H, ρ] + Σ_μ T_μ ρ S_μ†`.

`Defs/Evolution.lean`: the Heisenberg evolution `S(t) = e^{itH} S e^{-itH}`.

`Defs/Channels.lean`: a superoperator (`SuperOp E F`) is a linear map from the operators on `E` to the operators on `F`.

- `traceNorm X` is the trace norm, defined as the dual of the operator norm: the supremum of `|Tr(A X)|` over all operators `A` with `‖A‖ ≤ 1`. In finite dimension this is `Tr √(X†X)`.
- `ampl Φ R` is the ampliation `Φ ⊗ id_R`. It is written in blocks along an orthonormal basis `|a⟩` of `R`: `(Φ ⊗ id_R)(X) = Σ_{a,b} (I ⊗ |a⟩) Φ((I ⊗ ⟨a|) X (I ⊗ |b⟩)) (I ⊗ ⟨b|)`. The same formula holds for every orthonormal basis of `R` (`ampl_eq_sum` in `Proofs/Ampliation.lean`), so the definition does not depend on the basis.
- `IsTP Φ` says that `Tr Φ(X) = Tr X` for every `X`. `IsCP Φ` says that `Φ ⊗ id_R` maps positive operators to positive operators for every finite-dimensional `R`. `IsChannel Φ` is both: `Φ` is completely positive and trace preserving.
- `IsTraceDual Φ Ψ` says that `Tr(B Φ(A)) = Tr(Ψ(B) A)` for all `A`, `B`. Then `Ψ` is the Heisenberg picture `Φ†` of `Φ`.
- `DiamondLe Φ δ` says that `‖(Φ ⊗ id_R)(X)‖₁ ≤ δ ‖X‖₁` for every finite-dimensional reference space `R` and every operator `X` on `E ⊗ R`, not only for states. This is `‖Φ‖_◇ ≤ δ`.
- `sandwich L M` is the map `X ↦ L X M†`, and `replaceChan σ` is the map `X ↦ Tr(X) σ`.

`Defs/DecoderChannel.lean`: the minimum-weight decoder as a channel.

- `decChan` is `𝒟(τ) = Σ_j Π E_j† τ E_j Π`, summed over the feasible syndromes, where `Π` is the code space projection. Its values are operators on the code space: the logical space is identified with the code space. `decChanDual` is its Heisenberg picture `𝒟†(A) = Σ_j E_j Π A Π E_j†`.
- The encoding isometry `W` is not a definition; it appears in the statements. The bare-encoding bounds hold for every finite-dimensional logical space and every `W` with `W†W = 1` and `WW† = Π`. The encoding is `ℰ_enc(τ) = WτW†` (`sandwich W W`), and the decoder into the logical space is `τ ↦ W† 𝒟(τ) W`.
- `localContractions n r` is the set of contractions supported on at most `r` qubits. `cRate s d₀ r_* Δ` is the exponent `c = κ₀/8`, with `λ = s d₀/80` and `B = max(1, r_* Δ)`.

The master equation in integrated form is not a definition; it is a hypothesis of the storage theorems. For every operator `X` and every `t ≥ 0`, `Φ_t(X) - X = ∫₀ᵗ L_u(Φ_u(X)) du`, with the integrand integrable on `[0, t]`. No semigroup is constructed.

`Defs/Filtered.lean`: the generators of Proposition 5.2.

- `IsEvolvedProduct H 𝒮 θ X` says that `X = c S₁(u₁) S₂(u₂)` with `|c| ≤ 1`, `S₁, S₂ ∈ 𝒮`, `|u₁|, |u₂| ≤ θ` and `S(u) = e^{iuH} S e^{-iuH}`.
- `InFilteredClass H 𝒮 L† M` says that `L†(X) = i[K, X] + Σ_k ∫ W_k(τ)† X V_k(τ) μ_k(dτ)` with `K = Σ_l ∫ U_l(τ) ν_l(dτ)`. Here `μ_k`, `ν_l` are finite positive measures, `‖W_k(τ)‖ ≤ 1`, every `V_k(τ)` and `U_l(τ)` is an evolved product with times at most `θ(τ)`, and the first-moment mass `Σ_k ∫ (1 + θ) dμ_k + Σ_l ∫ (1 + θ) dν_l` is at most `M`. A complex measure is written as a positive measure times a phase, and the phase is put inside the operators. The operators `W_k(τ)` need only be contractions, so the class is larger than the paper's.

`Defs/Mixing.lean`: mixing times and the KMS spectral gap of Section 1.1.

- `tmixTr Φ σ ε` is `inf{t ≥ 0 : sup_ρ ½‖Φ_t(ρ) - σ‖₁ ≤ ε}`, and `tmixDiamond Φ σ ε` is `inf{t ≥ 0 : ½‖Φ_t - R_σ‖_◇ ≤ ε}` with `R_σ(ρ) = Tr(ρ) σ`. Both take values in `[0, ∞]`, and the infimum of the empty set is `∞`, as in the paper.
- `kmsInner σ A B` is `⟨A, B⟩_σ = Tr(σ^{1/2} A† σ^{1/2} B)`. `IsKMSDetailedBalance σ L L†` says that `L†` is the trace dual of `L`, that `L†` is self-adjoint for `⟨·,·⟩_σ`, and that `L(σ^{1/2} A σ^{1/2}) = σ^{1/2} L†(A) σ^{1/2}` for every `A`.
- `kmsGap σ L†` is the Rayleigh infimum `inf{⟨A, -L†(A)⟩_σ / ⟨A, A⟩_σ : A ≠ 0, Tr(σA) = 0}`.

`Defs/Stabilizer.lean`: Pauli stabilizer codes, the Pauli energy barrier and the reachability decoder.

- `StabCode n m` is a list of `m` check operators `C_a = ph_a · X(cx_a)Z(cz_a)` on `n` qubits that are Hermitian, square to the identity and commute. `ham` is `H₀ = Σ_a (I - C_a)/2`. The syndrome `syn x z` lists the checks that anticommute with `X(x)Z(z)`, and its weight is the energy of the string. `IncidenceLe Δ` says that every qubit lies in the support of at most `Δ` checks. `InStab x z` says that `X(x)Z(z)` lies in the stabilizer group up to a phase.
- `Reach E_* x z` says that a single-qubit Pauli path leads from the identity to `X(x)Z(z)` with all energies at most `E_*`. Each step of the path changes the string on at most one qubit.
- `BarrierGt E_*` says that every string reached in this way with zero syndrome lies in the stabilizer group up to a phase; this is `E_bar > E_*`. `BarrierAtLeast Eb` says that `BarrierGt E_*` holds for every integer `E_* < Eb`; this is `E_bar ≥ Eb`.
- `ReachReps E_*` fixes, for every reachable syndrome, a representative string reached below `E_*`, with the identity for the zero syndrome. `sector j` is the projector `Π_j = Π_a (I + (-1)^{j_a} C_a)/2`; the code space is `sector 0`.
- `reachDec` is the decoder of Definition 7.1, `𝒟_reach(ρ) = Σ_{j reachable} Π₀ E_j† Π_j ρ Π_j E_j Π₀ + Σ_{l not reachable} Tr(Π_l ρ) τ₀`, with the logical space identified with the code space. The sums run over all sign patterns `j`, not only over syndromes. `reachDecDual` is its Heisenberg picture.

`Defs/CKG.lean`: the Gibbs samplers of Section 5.3, built from the Hamiltonian `H`, the inverse temperature `β` and a jump family.

- `ckgFilter β t` is the Gaussian time filter `f(t) = e^{-t²/β²} / √(β √(π/2))`.
- `filtTransform β F ω` is the filtered Fourier transform `F̂(ω) = (2π)^{-1/2} ∫ F(t) e^{-iωt} f(t) dt` of an operator-valued function `F`. `oft β H A ω` is the operator Fourier transform `Â(ω)`, the filtered transform of `t ↦ e^{itH} A e^{-itH}`.
- `gammaG β ω = exp(-(βω + 1)²/2)` is the Gaussian weight `γ_G`, and `gammaM β ω = exp(-β max(ω + 1/(2β), 0))` is the shifted-Metropolis weight `γ_M`.
- `IsJumpFamily A` says that the family `A^a` is closed under adjoints with multiplicities (an involution `σ` of the index set with `A^{σ(a)} = (A^a)†`) and that `Σ_a ‖A^a‖² ≤ 1`.
- `ckgK β γ H A` is the operator `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω`.
- `ckgCoherent β γ H A` is the coherent term `B_γ`. It is DEFINED by the energy-basis formula `B_γ = (i/2) Σ_{x, y} tanh(β(x - y)/4) 1{H = x} K 1{H = y}`, a finite sum over the spectrum of `H`; here `eigProj H x = 1{H = x}`.
- `ckgDissipator` is the dissipator `Φ_γ(ρ) = Σ_a ∫ γ(ω) (Â^a(ω) ρ Â^a(ω)† - ½{Â^a(ω)† Â^a(ω), ρ}) dω`, and `ckgDissipatorDual` is its trace dual `Φ_γ†(X) = Σ_a ∫ γ(ω) (Â^a(ω)† X Â^a(ω) - ½{Â^a(ω)† Â^a(ω), X}) dω`.
- `ckgGen` is the generator `ℒ_β(ρ) = -i[B_γ, ρ] + Φ_γ(ρ)`, and `ckgGenDual` is its trace dual `ℒ_β†(X) = i[B_γ, X] + Φ_γ†(X)`.

In Lean the integral of a function that is not integrable is 0, and the weight `γ_M` is not integrable. So these definitions mean what the paper says only where the integrands are integrable. This is why the release proves that they are: `sec_5_3_integrable` (under "Proved") states that the three frequency integrands of the generator are integrable.

## Proved

The main theorems, in diamond norm, with the decoder as a channel. In each, "the two diamond-norm bounds" are `‖W† 𝒟(Φ_t(W · W†)) W - id‖_◇ ≤ δ` for every encoding isometry `W` onto the code space, and `‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇ ≤ δ` for every preparation channel `ℱ` with outputs supported in `ran P_{λ/2}`.

- **Theorem 1.1** (`thm_1_1`): for constants `Δ, r, r_dyn, s, d₀, K₀, α₀` there is `n₀` such that for all `n ≥ n₀` the following holds. Take a CSS code on `n` qubits with combined qubit incidence at most `Δ`, (Q3) with constant `s`, and `DistAtLeast (d₀ n)`; a perturbation `V = Σ_j v_j` with self-adjoint sum, terms on at most `r` qubits and `‖V‖ ≤ εn`, `ε ≤ λ/4`, `λ = s d₀/80`; and `β ≥ 2 log 2/λ`. Take channels `Φ_t` that satisfy the master equation in integrated form for a local generator `L_u(ρ) = -iγ(u)[H, ρ] + Σ_μ T_μ(u) ρ S_μ(u)†`, with every `T_μ(u)` on at most `r_dyn` qubits, `Σ_μ S_μ† T_μ = 0`, `|γ(u)|` and `Σ_μ ‖T_μ‖ ‖S_μ‖` at most `K₀ n^{α₀}`, and `L_u(σ_β) = 0`, for almost every `u ≥ 0`. Then the two diamond-norm bounds hold with `δ = e^{-cn}` for `0 ≤ t ≤ e^{cn}`, `c = κ₀/8`, `B = max(1, max(r, r_dyn)Δ)`. The theorem needs less than the print: no row-weight bound, no rate bound `k ≥ R₀ n`, and no support condition on the `S_μ`. The invariance of the Gibbs state is deduced from `L_u(σ_β) = 0`.
- **Theorem 1.1, last sentence** (`thm_1_1_pauli_noise`): for a CSS code with combined qubit incidence at most `Δ` and `DistAtLeast (d₀ n)`, and Kraus operators `K_a` in the linear span of the Pauli strings of weight at most `n min{λ/(2Δ), d₀/3}` with `Σ_a K_a† K_a = 1`: for every `τ` on the code space, `𝒩(τ) = Σ_a K_a τ K_a†` is supported in `ran P_{λ/2}` and `𝒟(𝒩(τ)) = τ`. (Q3) is not needed.
- **Theorem 1.2(a)** (`thm_1_2_a`): as Theorem 1.1, with a size `n₁`, for every family of channels that fixes the Gibbs state and satisfies the master equation in integrated form for generators whose adjoints annihilate the identity and lie, for almost every `u ≥ 0`, in `InFilteredClass` over the contractions on at most `r_* = max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`. Here `B = max(1, r_* Δ)`.
- **Theorem 1.2(c)** (`thm_1_2_c`): for a CSS code with combined qubit incidence at most `Δ`, (Q3), `DistAtLeast (d₀ n)`, `n > 10(rΔ/s + r)/d₀` and `V` as in Theorem 1.1: for `|t| ≤ e^{ηn/2}` and `𝒰_t(ρ) = e^{-itH} ρ e^{itH}`, the two diamond-norm bounds hold for `𝒰_t` with `δ = (4 + 2εn)e^{-ηn/2}`. Here `η` is computed with `B = max(1, rΔ)`; this gives a larger `η`, so the theorem implies the printed bound.

Theorem 1.3.

- **Theorem 1.3(ii)** (`thm_1_3_ii`): for any evolution `Φ_t`, any encoding that maps density operators to density operators, and any decoder that is contractive in trace norm: if `‖Dec ∘ Φ_t ∘ Enc - id‖_◇ ≤ δ` for `0 ≤ t ≤ T`, then for any two orthonormal logical vectors `x`, `y` and `0 ≤ t ≤ T`, `½‖Φ_t(Enc(|x⟩⟨x|)) - Φ_t(Enc(|y⟩⟨y|))‖₁ ≥ 1 - δ`; and `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ T` for every state `σ` and every `ε < (1 - δ)/2`. The storage bound is the hypothesis. The printed sentence for each class of dynamics is a single theorem below.
- **Theorem 1.3(iii)** (`thm_1_3_iii`): fix `β > 0`, constants `Δ, s, d₀, r_*` and any `c'' < c`. There is `n₃` such that for all `n ≥ n₃`, every CSS code with combined qubit incidence at most `Δ` and `k ≥ 1`, every `V` with self-adjoint sum and `‖V‖ ≤ εn`, `ε ≤ λ/4`, and every time-independent generator `L` with KMS detailed balance for `σ_β(H)` whose evolution satisfies the bare-encoding bound `e^{-cn}` for `0 ≤ t ≤ e^{cn}`: `gap_KMS(L) ≤ e^{-c''n}`. The storage bound is the hypothesis, as in (ii). The printed sentence for each class of dynamics is a single theorem below.
- **Theorem 1.3(ii) for the local Markovian dynamics, as one theorem** (`thm_1_3_ii_local`): `thm_1_1` and `thm_1_3_ii` combined. With the hypotheses of Theorem 1.1, for all `n ≥ n₀`, every encoding isometry `W` onto the code space and any two orthonormal logical vectors `x`, `y`: `½‖Φ_t(W|x⟩⟨x|W†) - Φ_t(W|y⟩⟨y|W†)‖₁ ≥ 1 - e^{-cn}` for `0 ≤ t ≤ e^{cn}`; and `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{cn}` for every operator `σ` and every `ε < (1 - e^{-cn})/2`. A fixed `ε < 1/2` meets this condition for large `n`.
- **Theorem 1.3(iii) for the local Markovian dynamics, as one theorem** (`thm_1_3_iii_local`): fix `β ≥ 2 log 2/λ` and any `c'' < c`. There is `n₃` such that for all `n ≥ n₃`, every CSS code with (Q1), (Q3), distance at least `d₀ n` and `k ≥ 1`, every `V` as in Theorem 1.1, every time-independent local Lindblad generator `L(ρ) = -iγ[H, ρ] + Σ_μ T_μ ρ S_μ†` with every `T_μ` on at most `r_dyn` qubits, `|γ|` and `Σ_μ ‖T_μ‖ ‖S_μ‖` at most `K₀ n^{α₀}`, and KMS detailed balance for `σ_β(H)`, and every family of channels that satisfies its master equation in integrated form: `gap_KMS(L) ≤ e^{-c''n}`. The conditions `Σ_μ S_μ† T_μ = 0` and `L(σ_β) = 0` are not assumed; they follow from trace preservation and detailed balance.
- **Theorem 1.3(ii) for the Heisenberg-filtered dynamics, as one theorem** (`thm_1_3_ii_filtered`): `thm_1_2_a` and `thm_1_3_ii` combined. With the hypotheses of Theorem 1.2(a), for all `n ≥ n₁`, every encoding isometry `W` onto the code space and any two orthonormal logical vectors `x`, `y`: the same separation bound and mixing-time bound as in `thm_1_3_ii_local`, with the exponent `c` of Theorem 1.2(a) (`r_* = max(r, r_A)`).
- **Theorem 1.3(iii) for the Heisenberg-filtered dynamics, as one theorem** (`thm_1_3_iii_filtered`): fix `β ≥ 2 log 2/λ` and any `c'' < c`. There is `n₃` such that for all `n ≥ n₃`, every CSS code with (Q1), (Q3), distance at least `d₀ n` and `k ≥ 1`, every `V` as in Theorem 1.1, every time-independent generator `L` with KMS detailed balance for `σ_β(H)` whose adjoint lies in `InFilteredClass` over the contractions on at most `max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`, and every family of channels that satisfies its master equation in integrated form: `gap_KMS(L) ≤ e^{-c''n}`. The conditions `L†(1) = 0` and `Φ_t(σ_β) = σ_β` are not assumed; they follow from trace preservation and detailed balance.

In these four theorems for the local and the filtered class the decoder is not a binder of the statement: the proof builds it. The sampler forms are under "Proved given named hypotheses".
- **The gap inequality of Appendix B** (`thm_1_3_iii_gap`): for a density operator `σ ≥ e^{-C} I`, a time-independent generator `L` with KMS detailed balance for `σ`, and trace-preserving maps `Φ_t` that satisfy its master equation in integrated form: if `‖Φ_t(ρ₀) - σ‖₁ ≥ 1/2` for some density operator `ρ₀` and some `t > 0`, then `gap_KMS(L) ≤ (C/2 + log 2)/t`.
- **Appendix B** (`app_b_gibbs_lower`, `app_b_check_bounds`): if `aI ≤ H ≤ a'I`, `dim E ≤ 2ⁿ` and `β ≥ 0`, then `σ_β ≥ exp(-(n log 2 + β(a' - a))) I`; and `0 ≤ H₀ ≤ Δn` for every CSS code with combined qubit incidence at most `Δ`, and for every stabilizer code with qubit incidence at most `Δ` whose checks are nontrivial Pauli strings.

Theorem 1.4. In each part, the code is a `StabCode` with qubit incidence at most `Δ`, `λ = b/32`, and the decoder is `reachDec`. The storage parts, the noise part and the last sentence for the local and the filtered class are PROVED; the sampler parts are under "Proved given named hypotheses".

- **Local Markovian storage** (`thm_1_4`): for constants `Δ, r, r_dyn, b, K₀, α₀` there is `n₀` such that for all `n ≥ n₀`, every such code with `E_bar ≥ bn`, the reachability decoder at the level `E_* = ⌊3bn/4⌋` with a reference density operator `τ₀` on the code space, and every `V`, `β` and local evolution as in Theorem 1.1: the two diamond-norm bounds hold with `δ = e^{-cn}`, `c = κ₀/8`, `B = max(1, max(r, r_dyn)Δ)`.
- **Heisenberg-filtered storage** (`thm_1_4_a`): the same for the filtered class of Theorem 1.2(a), over the contractions on at most `max(r, r_A)` qubits.
- **Unitary storage** (`thm_1_4_c`): for a level `E_*` with `bn/2 + rΔ ≤ E_* < E_bar`, reachable representatives below `E_*`, a reference density operator `τ₀` on the code space, `n ≥ 1` and `V` as in Theorem 1.1 with `ε ≤ b/128`: for `|t| ≤ e^{ηn/2}` the two diamond-norm bounds of Theorem 1.2(c) hold for `𝒟_reach`, with `B = max(1, rΔ)`.
- **Pre-storage Pauli noise** (`thm_1_4_pauli_noise`): for a level `E_*` with `λn/2 ≤ E_* < E_bar` and Kraus operators in the linear span of the Pauli strings of weight at most `λn/(2Δ)` with `Σ_a K_a† K_a = 1`: for every `τ` on the code space, `𝒩(τ)` is supported in `ran P_{λ/2}` and `𝒟_reach(𝒩(τ)) = τ`.
- **Last sentence, local Markovian dynamics** (`thm_1_4_mixing`, `thm_1_4_gap`): for every code with `E_bar ≥ bn`, `V`, `β` and local evolution as in `thm_1_4`, for all `n ≥ n₀`, every encoding isometry `W` onto the code space and any two orthonormal logical vectors `x`, `y`: `½‖Φ_t(W|x⟩⟨x|W†) - Φ_t(W|y⟩⟨y|W†)‖₁ ≥ 1 - e^{-cn}` for `0 ≤ t ≤ e^{cn}`, and `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{cn}` for every operator `σ` and every `ε < (1 - e^{-cn})/2`. And for `β ≥ 2 log 2/λ`, any `c'' < c`, nontrivial checks, `E_bar ≥ bn`, a code space of dimension at least two, a time-independent local Lindblad generator as in `thm_1_3_iii_local` with KMS detailed balance for `σ_β(H)`, and channels `Φ_t` that satisfy its master equation in integrated form: `gap_KMS(L) ≤ e^{-c''n}` for all `n ≥ n₃`. Here `c = κ₀/8`, `B = max(1, max(r, r_dyn)Δ)`.
- **Last sentence, Heisenberg-filtered dynamics** (`thm_1_4_mixing_filtered`, `thm_1_4_gap_filtered`): the same for the filtered class of `thm_1_4_a` (for the gap bound, a time-independent generator with KMS detailed balance whose adjoint lies in `InFilteredClass`), over the contractions on at most `max(r, r_A)` qubits.

  In these four theorems the reachability decoder is not a binder of the statement: the proof builds it, and its representatives exist by choice. In the gap theorems some hypotheses of the storage theorem are not assumed, because they follow from KMS detailed balance and trace preservation; see [AUDIT_NOTES.md](AUDIT_NOTES.md).
- **Definition 7.1 and (P2)** (`def_7_1_reach_decoder`): for every `StabCode`, level, choice of representatives and density operator `τ₀`, `𝒟_reach` is a channel with the stated Heisenberg picture; it fixes every operator on the code space; and for every `R` and contraction `A`, `D = (𝒟_reach† ⊗ id_R)(A)` has `‖D‖ ≤ 1` and `[H₀ ⊗ I, D] = 0`.
- **Lemma 7.2, (P3)** (`lemma_7_2`): for a level `E_*` with `bn/2 + rΔ ≤ E_* < E_bar`, every `R`, every operator `A` and every `T` on at most `r` qubits: `[D_reach, T ⊗ I](P_h ⊗ I) = 0` with `h = b/2`.
- **(P1), bandwidth** (`sec_7_bandwidth`): every operator `T` supported on a set `S` of qubits, and `T†`, have bandwidth `B` for every `B ≥ |S|Δ`.
- **The level condition (7.2)** (`sec_7_level`): if `E_bar ≥ bn` and `n ≥ n_loc^bar = 1 + ⌈max{4(r_*Δ + 1)/b, B/λ}⌉`, then `hn + r_*Δ ≤ E_*`, `E_* < E_bar` and `B ≤ λn`, with `h = b/2`, `B = max(1, r_*Δ)` and `E_* = ⌊3bn/4⌋`.
- **The reductions of Section 7** (`sec_7_reduction_local`, `sec_7_reduction_filtered`, `sec_7_reduction_unitary`): any decoder channel with (P2) and (P3), for `H₀` and `V` as in Lemma 3.2 and under the dynamics hypotheses of the theorem in question, has the preparation-form bound of Theorem 1.1, of Theorem 1.2(a), and of Theorem 1.2(c). They are used for Theorems 1.1, 1.2(a), 1.2(c) and for the corresponding parts of Theorem 1.4.

The results the main theorems rest on.

- **Proposition 2.1** (`prop_2_1_counts`, `prop_2_1_sound`, `prop_2_1_sound_rate`): under (Q1), (Q2), distance at least 2 and no zero rows, `min(m_X, m_Z) ≥ R₀ n / w` and `m_X + m_Z ≤ Δ n`; the normalized soundness inequality implies (Q3) with `s = ρ c_m`, and with `s = ρ R₀ / w`.
- **Section 2.2** (`sec_2_2_reps_exist`, `sec_2_2_code_dim`, `sec_2_2_decoded_obs`, `sec_2_2_decoded_obs_ref`): minimum-weight representatives exist; the code space has dimension `2^k`, so an encoding isometry exists; and for `A` on the code space (with or without `R`) with `‖A‖ ≤ 1` the decoded observable has norm at most 1 and commutes with `H₀`.
- **Definition 2.2** (`def_2_2_decoder_channel`): `𝒟` is a channel, its outputs lie on the code space, it fixes every operator on the code space (`𝒟 ∘ ℰ_enc = id`), and its Heisenberg picture is `decChanDual`.
- **Lemma 2.3, second assertion** (`lemma_2_3_commutator`, `lemma_2_3_commutator_ref`): under (Q1), (Q3), distance at least `d₀ n` and `n > 10(rΔ/s + r)/d₀`, `[D, T] P_h = 0` for every operator `T` on at most `r` qubits, with `h = s d₀/5`.
- **Lemma 2.3, first assertion** (`lemma_2_3_bandwidth`): on `n` qubits, an operator `T` supported on a set `S` of qubits, and its adjoint, have bandwidth `B` with respect to the check Hamiltonian for every `B ≥ |S| Δ`, where every qubit lies in at most `Δ` checks.
- **Lemma 3.1** (`lemma_3_1`): if `A₁ ≥ u` and `A₂ ≤ v` with `u > v`, then `A₁X - XA₂ = Y` has exactly one solution, and `‖X‖ ≤ ‖Y‖/(u - v)`.
- **Lemma 3.2** (`lemma_3_2`): for self-adjoint `H₀` and `V`, `V` of bandwidth `B > 0`, `‖V‖ ≤ εn` and `ε ≤ λ/4`, both window overlaps are at most `e^{-ηn}` whenever `b - a ≥ λ`, for every `n ≥ 1`. On qubits (`lemma_3_2_qubits`) this gives both physical overlap bounds of the lemma as printed. The last sentence of the lemma, tensoring with `I_R`, is `lemma_3_2_reference`.
- **Proposition 4.1** (`prop_4_1`): for a positive trace-preserving map `Φ` that fixes the Gibbs state with `β ≥ 2 log 2/λ`, and a density operator `ρ₀` supported in `ran P_{λ/2}`, `Tr((I - Q_{5λ/2}) Φ(ρ₀)) ≤ 2e^{-ηn} + e^{(log 2 - βλ)n} ≤ 3e^{-κ₀n}`, where `dim E ≤ 2ⁿ`.
- **Section 4.2, Gibbs invariance** (`sec_4_2_gibbs_invariance`): if `Φ_t` satisfies the master equation in integrated form with an essentially bounded generator and `L_s(σ) = 0` for almost every `s ≥ 0`, then `Φ_t(σ) = σ` for all `t ≥ 0`. No positivity of `Φ_t` is needed.
- **Lemma 4.2** (`lemma_4_2_observable`, `lemma_4_2_states`, `lemma_4_2_diamond`, `lemma_4_2_hermitianization`): the estimate for one observable, `|Tr(D(ρ_t - ρ_0))| ≤ e^{-cn}` for `0 ≤ t ≤ e^{cn}`, `c = κ₀/8`; equation (4.2), the trace-norm bound on decoded states for every reference system; equation (4.3), the diamond-norm bound for every preparation channel; and the Hermitianization step, from states to the diamond norm.
- **The earlier forms of Theorems 1.1 and 1.2(c)** (`thm_1_1_qubits_ref`, `thm_1_1_qubits`, `thm_1_1_abstract`, `thm_1_1_n0`, `thm_1_2_c_qubits_ref`, `thm_1_2_c_qubits`, `thm_1_2_c_abstract`): the bounds for one decoded observable `D = (𝒟† ⊗ id_R)(A)`, with or without a reference system, and in abstract operator form; and the existence of the threshold `n₀`. The forms of Theorem 1.1 take positive trace-preserving maps that fix the Gibbs state.
- **Lemma 5.1** (`lemma_5_1_a`, `lemma_5_1_b`, `lemma_5_1_c`), abstract form: the window and commutator bounds for Heisenberg-evolved operators of bandwidth `B ≤ λn`.
- **Proposition 5.2** (`prop_5_2`): for a generator whose adjoint annihilates the identity and lies in `InFilteredClass` over a set of contractions of bandwidth `B ≤ λn` with mass at most `K`, and an operator `D` with `‖D‖ ≤ 1`, `[H₀ ⊗ I, D] = 0` and the commutator property for `V` and for the set: `‖(L† ⊗ id_R)(D)‖ ≤ 2K` and `‖(L† ⊗ id_R)(D) Q_{5λ/2}‖ ≤ (16 + 8εn) K e^{-ηn}`.

The Gibbs samplers of Section 5.3, for the definitions of `Defs/CKG.lean`:

- **The weights** (`sec_5_3_weight_gaussian`, `sec_5_3_weight_metropolis`): `γ_G` is measurable with values in `[0, 1]` for every real `β`, and `γ_M` is measurable with values in `[0, 1]` for `β > 0`.
- **The frequency integrals converge** (`sec_5_3_integrable`): for `β > 0`, self-adjoint `H`, any operator `A` and any measurable weight `γ` with values in `[0, 1]`, the three integrands of the generator are integrable in `ω`: `γ(ω) Â(ω)† Â(ω)`, and `γ(ω)` times the Lindblad term of `Â(ω)` in the Schrödinger picture and in the Heisenberg picture. This theorem exists because `γ_M` is not integrable and Lean gives the value 0 to the integral of a function that is not integrable; with it, the integrals in `ckgK`, `ckgDissipator` and `ckgDissipatorDual` are the integrals of the paper.
- **Lemma 5.3(a)** (`lemma_5_3_a`): for `β > 0` and a measurable, bounded operator-valued function `F`, the function `ω ↦ F̂(ω)† F̂(ω)` is integrable, and `∫ F̂(ω)† F̂(ω) dω = ∫ f(t)² F(t)† F(t) dt`.
- **Lemma 5.3(b)** (`lemma_5_3_b`), abstract form: let `H₀`, `V` be self-adjoint with `V` of bandwidth `B > 0`, `B ≤ λn`, `‖V‖ ≤ εn` and `ε ≤ λ/4`, and let `A` and `A†` have bandwidth `B`. Then for every real `j ≥ 0` and every `ω`, `‖(I - Q_{(j+3)λ}) Â(ω) Q_{jλ}‖ ≤ 2‖A‖ ‖f‖₁ (2π)^{-1/2} e^{-ηn}`. And for every reference space `R` and every `D` with `‖D‖ ≤ 1` that commutes with `H₀ ⊗ I` and whose commutators with `V ⊗ I`, `A ⊗ I` and `A† ⊗ I` vanish on `ran P_{16λ} ⊗ R`: for `0 ≤ j ≤ 12` and every `ω`, both `‖[D, Â(ω) ⊗ I] Q_{jλ}‖` and `‖[D, Â(ω)† ⊗ I] Q_{jλ}‖` are at most `‖A‖ ‖f‖₁ (2π)^{-1/2} (6 + 4εnβ) e^{-ηn}`.
- **Lemma 5.3(c)** (`lemma_5_3_c`): let `H` be self-adjoint with `⟨v, Hv⟩ ≥ E_min ‖v‖²` for every `v`, `β > 0` and `b ≥ 0`. For every `ω < E_min - bn`, `‖Â(ω) Q_b‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(E_min - bn - ω)²)`.
- **Corollary 5.4** (`cor_5_4`): let `H` be self-adjoint with `⟨v, Hv⟩ ≥ -εn ‖v‖²` (`ε ≥ 0`), `β > 0`, `b ≥ 0`, `γ ∈ {γ_G, γ_M}` and `p ∈ {1/2, 1}`. Then `ω ↦ γ(ω) ‖Â(ω) Q_b‖^p` is integrable, and `∫ γ(ω) ‖Â(ω) Q_b‖^p dω ≤ (‖A‖ ‖f‖₁ (2π)^{-1/2})^p ((b + ε)n + 8/β)`.
- **Proposition 5.5** (`prop_5_5`): there is a constant `C₁ ≥ 0` such that the following holds for all constants `Δ, r, r_A`, `s, d₀ > 0` and `β > 0`. Take a CSS code on `n` qubits with combined qubit incidence at most `Δ`, (Q3) with constant `s` and `DistAtLeast (d₀ n)`, with `n > 10(r_*Δ/s + r_*)/d₀` and `max(1, r_*Δ) ≤ λn` for `r_* = max(r, r_A)`; a perturbation `V` as in Theorem 1.1; a jump family with every `A^a` on at most `r_A` qubits; and `γ ∈ {γ_G, γ_M}`. Then for every reference space `R` and contraction `A`, with `D = (𝒟† ⊗ id_R)(A)`: `‖Φ_γ†(D)‖ ≤ 2` and `‖Φ_γ†(D) Q_{5λ/2}‖ ≤ C₁(1 + ε₀)²(1 + β)²n² e^{-ηn/2}`, with `λ = s d₀/80`, `ε₀ = λ/4`, `B = max(1, r_*Δ)` and `η = λ log 2/(2B)`.
- **Proposition 5.6** (`prop_5_6`): there is a constant `C ≥ 0`, and for all constants `Δ, r, r_A`, `s, d₀ > 0` and `β > 0` a constant `C_β ≥ 0`, such that in the setting of Proposition 5.5, for every measurable weight `γ` with values in `[0, 1]`: `‖B_γ‖ ≤ C log(2 + β‖H‖)`, and for every reference space `R` and contraction `A`, with `D = (𝒟† ⊗ id_R)(A)`: `‖[D, B_γ ⊗ I] Q_{5λ/2}‖ ≤ C_β n³ e^{-ηn}`. Here `B_γ` is the coherent term defined by the energy-basis formula.

## Proved given named hypotheses

- **Theorem 1.2(b) for the constructed generator** (`thm_1_2_b_ckg`): PROVED GIVEN [CKG25, Theorem I.1]. The generator is the Gibbs sampler `ℒ_β` built in `Defs/CKG.lean` from a jump family on at most `r_A` qubits each and the weight `γ_G` or `γ_M`, with `L = κℒ_β` and `0 < κ ≤ n^{c₀}`. The only hypothesis taken from another paper is that the constructed generator annihilates the Gibbs state, `ℒ_β(σ_β) = 0`, the content of [CKG25, Theorem I.1]. The bounds of Propositions 5.5 and 5.6 are not hypotheses: they are theorems of this release (`prop_5_5`, `prop_5_6`), proved for the constructed generator. The conclusion is the two diamond-norm bounds of Theorem 1.1 with `δ = e^{-cn}` for `0 ≤ t ≤ e^{cn}`.
- **Theorem 1.2(b), abstract form** (`thm_1_2_b`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]. Fix `β ≥ 2 log 2/λ` and constants `c₀, C_b, C₁, C_β`. There is `n₂` such that for all `n ≥ n₂`, every CSS code and `V` as in Theorem 1.1, and every family of channels that satisfies the master equation in integrated form of a time-independent generator `L`, the two diamond-norm bounds of Theorem 1.1 hold, with `B = max(1, max(r, r_A)Δ)`. The named hypotheses on `L` are:
  - its adjoint is `L†(X) = κ(i[B_γ, X] + Φ_γ†(X))` with `0 < κ ≤ n^{c₀}`;
  - `L(σ_β) = 0`, the content of [CKG25, Theorem I.1];
  - `‖B_γ‖ ≤ C_b log(2 + β(Δ + ε₀)n)`, the bound of Proposition 5.6 on the coherent term;
  - for every reference space `R` and contraction `A`, with `D = (𝒟† ⊗ id_R)(A)` and `Q = Q_{5λ/2}`: `‖Φ_γ†(D)‖ ≤ 2` and `‖Φ_γ†(D) Q‖ ≤ C₁(1 + ε₀)²(1 + β)²n² e^{-ηn/2}` (Proposition 5.5), and `‖[D, B_γ] Q‖ ≤ C_β n³ e^{-ηn}` (Proposition 5.6).

  This is the abstract form: the bounds are hypotheses on any generator of this shape. For the constructed generators and the minimum-weight decoder they are theorems (`prop_5_5`, `prop_5_6`), and `thm_1_2_b_ckg` above assumes none of them.

  The seven theorems `thm_1_2_b`, `thm_1_4_b`, `sec_7_reduction_sampler`, `thm_1_3_ii_sampler`, `thm_1_3_iii_sampler`, `thm_1_4_mixing_sampler` and `thm_1_4_gap_sampler` keep their status, because their statements take the bounds of Propositions 5.5 and 5.6 as hypotheses; for the reachability decoder of Theorem 1.4 these bounds are not proved.
- **Theorem 1.4, Gibbs samplers** (`thm_1_4_b`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]. The same as `thm_1_2_b` for a `StabCode` with qubit incidence at most `Δ` and `E_bar ≥ bn`, the reachability decoder at `E_* = ⌊3bn/4⌋` with a reference density operator `τ₀` on the code space, and `β ≥ 2 log 2/λ`, `λ = b/32`. The bounds of Propositions 5.5 and 5.6 are hypotheses for `D = (𝒟_reach† ⊗ id_R)(A)`. The print obtains them for this decoder from (P1)–(P3); in Lean they are hypotheses.
- **The sampler reduction of Section 7** (`sec_7_reduction_sampler`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]. For any decoder channel with `‖D‖ ≤ 1` and the bounds of Propositions 5.5 and 5.6 in the form `‖Φ_γ†(D)‖ ≤ 2`, `‖Φ_γ†(D) Q‖ ≤ a₅ e^{-ηn/2}`, `‖[D, B_γ] Q‖ ≤ a₆ e^{-ηn}`, `‖B_γ‖ ≤ b`, and for `L(σ_β) = 0`: if `(1 + √3) κ (2 + 2b + a₅ + a₆) ≤ e^{κ₀n/4}`, the preparation-form bound `e^{-cn}` holds for `0 ≤ t ≤ e^{cn}`. It is the deduction of `thm_1_2_b` and `thm_1_4_b`.
- **Theorem 1.3(ii) for the Gibbs samplers** (`thm_1_3_ii_sampler`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]. With the hypotheses of `thm_1_2_b`, for all `n ≥ n₂`, every encoding isometry `W` onto the code space and any two orthonormal logical vectors `x`, `y`: the same separation bound and mixing-time bound as in `thm_1_3_ii_local`, with the exponent `c` of Theorem 1.2(b).
- **Theorem 1.3(iii) for the Gibbs samplers** (`thm_1_3_iii_sampler`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper. Fix `β ≥ 2 log 2/λ`, the constants of `thm_1_2_b` and any `c'' < c`. There is `n₃` such that for all `n ≥ n₃`, every CSS code with (Q1), (Q3), distance at least `d₀ n` and `k ≥ 1`, every `V` as in Theorem 1.1, every time-independent generator `L` with KMS detailed balance for `σ_β(H)` whose adjoint is `κ(i[B_γ, ·] + Φ_γ†)` with `0 < κ ≤ n^{c₀}` and the bounds of Propositions 5.5 and 5.6 as in `thm_1_2_b`, and every family of channels that satisfies its master equation in integrated form: `gap_KMS(L) ≤ e^{-c''n}`. `L(σ_β) = 0` is not assumed: it follows from KMS detailed balance and trace preservation. So [CKG25, Theorem I.1] is not a hypothesis. That the two CKG generators satisfy KMS detailed balance is a result of [CKG25] and is not a Lean statement.
- **Theorem 1.4, last sentence, Gibbs samplers** (`thm_1_4_mixing_sampler`, `thm_1_4_gap_sampler`): the mixing-time part is PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]; the KMS gap part is PROVED GIVEN Propositions 5.5 and 5.6 of this paper. They are the analogues of `thm_1_3_ii_sampler` and `thm_1_3_iii_sampler` for the hypotheses of `thm_1_4_b`; the gap part also asks for nontrivial checks and a code space of dimension at least two.

In the four sampler theorems for Theorem 1.3(ii), (iii) and for the last sentence of Theorem 1.4, the decoder stays a binder of the statement, because the assumed bounds of Propositions 5.5 and 5.6 are stated for that decoder.

- **Theorem 1.3(i)** (`thm_1_3_i`): PROVED FROM CITED [CHLT26, Theorem 1.2]. The named hypothesis is the code family of [CHLT26, Theorem 1.2]: constants `α, δ, ρ, c_m > 0` and `Δ_c ≥ 1` such that for infinitely many `n` there is a binary CSS code on `n` qubits with `k ≥ αn`, `DistAtLeast (δn)`, every row and column of both check matrices of weight at most `Δ_c`, `m_X, m_Z ≥ c_m n`, and the normalized soundness inequality with constant `ρ` for both check matrices. The theorem concludes that for infinitely many `n` there is a code with row weight at most `Δ_c`, combined qubit incidence at most `2Δ_c`, `k ≥ αn`, `DistAtLeast (δn)` and (Q3) with `s = ρ c_m`. These are the code hypotheses of `thm_1_1`, `thm_1_2_a`, `thm_1_2_b` and `thm_1_2_c`.

## CITED, and not formalized

CITED: that the code families of Theorem 1.3 are explicit and polynomial-time computable (part of [CHLT26, Theorem 1.2], and of [GGJ26, Theorem 4.14] for the second family). Nothing in Lean is about computability. The route through [GGJ26, Theorem 4.14] is not used; one family suffices.

Not formalized:

- the syndrome coordinates `U` of Section 2.2 and the all-state convention of [GGJ26] (the decoder and the decoded observable are written directly as sums over syndromes);
- the example of Section 7: linear distance and linear energy confinement imply a linear Pauli energy barrier. No code with `k ≥ 1` and `E_bar ≥ bn` is exhibited in Lean.

Some printed sentences are two theorems together, and no single theorem states the composition: equation (1.2) for the noisy preparation `ℱ = 𝒩 ∘ ℰ_enc` (`thm_1_1` with `thm_1_1_pauli_noise`, and the same for Theorems 1.2 and 1.4); and `thm_1_4_c` with `sec_7_level`. See [AUDIT_NOTES.md](AUDIT_NOTES.md).

## Where a Lean proof takes another route

- **Lemma 2.3, first assertion.** Lean splits the checks into those that touch the support of `T` and those that do not. The second kind commute with `T`; the first kind add at most `|S| Δ` to the energy. A comparison of the two spectral cuts then gives the bandwidth, without expanding `T` in Pauli strings. Property (P1) for stabilizer codes (`sec_7_bandwidth`) uses the same argument.
- **Proposition 4.1.** In place of trace-norm contractivity, Lean bounds `ρ₀` by the operator inequality `(A + B)ρ(A + B)* ≤ (1 + t) AρA* + (1 + 1/t) BρB*` with `t = e^{-ηn}`, and uses only that `Φ` is positive, preserves the trace and fixes the Gibbs state; the constants are the same.
- **Lemma 2.3, second assertion.** Lean expands a local operator in Pauli strings supported on its support (the strings are orthogonal for the trace), shows that the Pauli translates of one codeword span the whole space, so that the syndrome sectors resolve the identity with exact energies, and then shows as in the paper that each transition between corrections is a scalar on the code space.
- **Lemma 3.1.** The paper writes the solution as an integral. Lean applies the equation to a vector where `X` attains its norm and uses the adjoint; injectivity then gives a solution in finite dimension.
- **Lemma 4.2.** Lean expands the trace in an eigenbasis of `ρ` and replaces the Cauchy–Schwarz step by the inequality `x ≤ a/2 + x²/(2a)`, with the same constant `√3`.
- **Theorem 1.2(c).** Instead of differentiating `Tr(D σ_t)`, Lean bounds the drift of the compressed observable `Q'DQ'` directly; the constants are the same.
- **Lemma 5.1(b).** Duhamel's identity is replaced by the mean-value inequality for the operator path `s ↦ e^{-isH} D e^{isH}`.
- **Definition 2.2.** The decoder is written on the physical operators with values on the code space. The print's decoder into `B(H_log)` is `τ ↦ W† 𝒟(τ) W`; the coordinates `U` and the partial trace of the print are not used.
- **Definition 7.1.** The sums run over all sign patterns, not only over syndromes. This gives `Σ_j Π_j = I` with no dimension count, so the decoder is a channel for every `StabCode`.
- **Theorem 1.3(i).** The printed proof deletes zero rows and takes `s = ρα/Δ_CHLT`. Lean takes `m_X, m_Z ≥ c_m n` from the source and gets `s = ρ c_m`, another route to uniform constants.
- **Lemma 5.3(a).** Lean uses the Plancherel theorem on `L²` and proves that for a function in `L¹ ∩ L²` the `L²` transform is the integral formula almost everywhere; the operator identity is then read off through inner products `⟨u, · v⟩`.
- **Lemma 5.3(c).** The print shifts the contour of the time integral. Lean uses no contour shift: with `δ = E_min - bn - ω` it proves the exact identity `Â(ω) Q_b = e^{-β²δ²/4} · (G A G')^(ω + δ)`, where `G` and `G'` are functions of `H` of norm at most one, from the Gaussian Fourier transform of the filter. The bound holds for every real `b`; the hypothesis `b ≥ 0` is the print's and is not used.
- **Corollary 5.4.** Lean dominates the integrand by one integrable function for both weights and gets `(√(8π) + 1)/β`, which is below the printed `8/β`; only `p ≥ 1/2` is used.
- **The frequency integrals** (`sec_5_3_integrable`). One integration by parts in time gives `(1 + |ω|) ‖Â(ω)‖ ≤ const`, so `‖Â(ω)‖²` is integrable; the print does not need this step because it does not define the integral of a function that is not integrable.
- **Proposition 5.5.** The absolute constant is `C₁ = 200`. Integrals of operators on `E ⊗ R` are taken through an abstract space with a star homomorphism in place of `X ↦ X ⊗ I`.
- **Proposition 5.6.** `B_γ` is defined by the energy-basis formula, and the time-integral formula with the `sinh` kernel is proved from it. The absolute constant is `C = 2`. The cut-off width is `W = 2‖H‖ + 2(1 + η)n/β`, which makes the cut-off error at most `e^{-ηn}`.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 78 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32. Both NanoDa runs reported a printing error for the axiom list and no type-checking errors. We verified the axiom list directly in Lean and in the export.

`lake comparator` accepted all 78 statements in standard and `--paranoid` modes with NanoDa 0.4.32. The second run used the same challenge and solution exports as the first. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
