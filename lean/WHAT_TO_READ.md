# What to read

This guide explains what the Lean files prove about *Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long* and where to look.

## The short version

1. The twelve main statements stand in `PassiveMemoryChallenge.lean`, after all definitions that they use, with open proofs. The library has the same definitions in `PassiveMemory/Defs.lean` and proves the statements under the same names in `PassiveMemory/Paper/Theorems.lean`. To trust the compared statements, read this one file. Lean checks the rest.
2. The propositions and lemmas of the paper stand in `PassiveMemory/Paper/Statements.lean`. They are proved in the library and not compared. Three theorems about the samplers stand in `PassiveMemory/Proofs`: `sampler_detailed_balance`, `sampler_evolution_is_channel` and `sampler_bounds_reach`. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) has one row for each claim.
3. Theorems 1.1, 1.2 and 1.4 have no assumed result. In Theorem 1.3 the statements (i), (ii) and (iii) hold for every family of codes with the properties of [CHLT26, Theorem 1.2]. `main_1_3` adds that such a family exists, and has this cited theorem as its hypothesis `CHLT26`.

## The words of the statements

| Word | Meaning |
| --- | --- |
| `CSSCode`, `IsGood Δ s d₀` | Two binary check matrices with `H_X H_Zᵀ = 0`. Every qubit is in at most `Δ` checks, (Q3) holds with the constant `s`, and the distance is at least `d₀ n` |
| `StabCode`, `BarrierAtLeast` | Commuting Hermitian Pauli checks, CSS or not. A path of single-qubit steps from the identity to a nontrivial logical operator breaks at some step at least this number of checks |
| `Memory` | A record with a Hamiltonian `H₀`, an operator for the code space, a decoder, the energy density `λ`, and a bound for the weight of the noise before storage. The record imposes no law on them, the theorems are about two memories: `CSSCode.memory` takes the minimum-weight decoder and `λ = s d₀/80`, `StabCode.memory` the reachability decoder and `λ = b/32` |
| `IsPerturbation r ε V` | `V` is self-adjoint, `‖V‖ ≤ ε n`, and `V` is a sum of terms on at most `r` qubits each |
| `LocalDynamics` | Channels that solve the integrated master equation of `-iγ[H, ρ] + Σ T_μ ρ S_μ†`, with rates at most `K₀ n^α₀`. The `T_μ` act on at most `r_dyn` qubits, the `S_μ` are arbitrary, the sum annihilates the trace, and the Gibbs state is annihilated at almost every time. This contains the class of Theorem 1.1 |
| `FilteredDynamics` | Channels that fix the Gibbs state and solve the master equation of a generator in the class of Proposition 5.2, with first-moment mass at most `K₀ n^α₀` and local operators on at most `max(r, r_A)` qubits |
| `SamplerDynamics` | `Φ_t = exp(t κ ℒ_β)` for a sampler of [CKG25] built from `H` and from jumps on at most `r_A` qubits, closed under adjoints, with `Σ ‖A^a‖² ≤ 1`, and with `0 < κ ≤ n^c₀` |
| `Stores Φ δ` | The diamond-norm error is at most `δ`: for the bare encoding, for the encoding followed by Pauli noise, and, for every preparation with outputs in `ran P_{λ/2}`, compared with decoding directly after the preparation |
| `Recovers` | Pauli noise before the storage keeps the code space in `ran P_{λ/2}`, and the decoder removes it exactly |
| `Robust r c D` | `Stores` with the error `e^{-cn}` for all `0 ≤ t ≤ e^{cn}`, for every perturbation of strength `ε₀ = λ/4` and every evolution in the class `D` |
| `RobustUnitary` | `Stores` for `ρ ↦ e^{-itH} ρ e^{itH}` with the error `(4 + 2εn) e^{-ηn/2}` for all `\|t\| ≤ e^{ηn/2}` and every `ε ≤ λ/4`, as in Theorem 1.2(c) |
| `MixesSlowly`, `GapLe`, `SamplerGapLe` | The conclusions of Theorem 1.3 (ii) and (iii) |
| `IsLTCFamily`, `CHLT26` | A family of codes with the properties of [CHLT26, Theorem 1.2], and the statement that one exists |

The constants are the printed ones: `η = λ log 2 / (2B)`, `κ₀ = min(η, log 2)`, `c = κ₀/8`, `B = max(1, r_* Δ)`, `ε₀ = λ/4`, `β₀ = 2 log 2 / λ`. In Theorem 1.3, Lean uses `s = ρ c_m`, where `c_m n` is a lower bound for the number of checks of each type. Section 6.1 of the paper uses `s = ρ α / w`. Both are forms of Proposition 2.1, and `c_m = α / w` gives the second one.

## The main theorems

| Paper | Lean |
| --- | --- |
| Theorem 1.1 | `main_1_1`; with the usual soundness of locally testable codes: `main_1_1_locally_testable` |
| Theorem 1.2 (a), (b), (c) | `main_1_2_a`, `main_1_2_b`, `main_1_2_c` |
| Theorem 1.3 (i), (ii), (iii), for every family with the cited properties | `main_1_3_i`, `main_1_3_ii`, `main_1_3_iii` |
| Theorem 1.3, with the existence of such a family | `main_1_3`, given `CHLT26` |
| Theorem 1.4: local and filtered dynamics, unitary evolution | `main_1_4`, `main_1_4_unitary` |
| Theorem 1.4: the samplers, and the last sentence (mixing times and gap) | `main_1_4_fixed_temperature` |

## How the proof is organized

| Step | Main result | Files in `PassiveMemory/Proofs` |
| --- | --- | --- |
| Codes and decoders | the decoders are channels, and decoded observables commute with local operators at low energy | `Css`, `DecoderKraus`, `DecoderCommutator`, `ReachDecoder`, `BarrierCommutator` |
| Energy windows of `H₀` and `H` | Lemmas 3.1 and 3.2, Proposition 4.1 | `Windows`, `Confinement` |
| From one decoded observable to the diamond norm | Lemma 4.2 | `Transfer`, `TransferDiamond`, `Hermitianize` |
| Local, filtered and unitary dynamics | Lemma 5.1, Proposition 5.2, the reductions of Section 7 | `Evolved`, `FilteredBounds`, `ReductionLocal`, `ReductionFiltered`, `ReductionUnitary` |
| The Gibbs samplers | Lemma 5.3, Corollary 5.4, Propositions 5.5 and 5.6 for both decoders | `Ckg*`, `ReachSampler` |
| Two properties of the samplers that the paper uses without proof | `sampler_detailed_balance`, `sampler_evolution_is_channel` | `DetailedBalance`, `SamplerChannel` |
| Mixing times and gap | storage in the sense of `Robust` implies slow mixing and a small gap, for every `Memory` with the properties `Memory.Regular` (and `Memory.EnergyLe` for the gap) and a code space of dimension at least two | `MemoryGeneral`, `KmsGap` |
| Assembly | the storage theorems for both kinds of codes | `MemoryStorage`, `MemoryAssembly` |

## Where the Lean proof differs from the paper

1. **Detailed balance.** The paper cites it. The Lean proof uses the identity `Â(ω) σ^{1/2} = e^{βω/2 + 1/4} σ^{1/2} Â(ω + 1/β)` and a change of variables in the frequency.
2. **The evolution of the samplers is a channel.** The proof works in the closed cone of completely positive maps. It does not use the general theorem of Lindblad and of Gorini, Kossakowski and Sudarshan.
3. **Lemma 5.3 (c).** An exact identity for `Â(ω) Q_b` replaces the shift of the contour.
4. **Theorem 1.3 (ii), (iii) and the last sentence of Theorem 1.4.** Three general lemmas (`Robust.mixesSlowly`, `Robust.gapLe`, `Robust.samplerGapLe`) derive them from storage, for all three classes of dynamics and both kinds of codes.

None of these changes a statement of the theorems.

## What is not here

- "Explicit, polynomial-time computable" in Theorem 1.3. Nothing in Lean is about computability. The theorems hold for the same codes that the cited theorem provides.
- The second family of codes, [GGJ26, Theorem 4.14], and the remark of Section 2.2 that its convention for soundness implies (Q3). Theorem 1.3 needs one family only.
- A concrete code. The example of Section 7 is proved as a general statement: linear distance and linear energy confinement give a linear energy barrier (`sec_7_example`). No single code with a logical qubit and a linear barrier is constructed.
- The syndrome coordinates `U` of Section 2.2. The decoders are written directly as sums over syndromes.
- That `sup_i Σ_{X∋i} ‖v_X‖ ≤ ε` implies `‖V‖ ≤ ε n` (Section 1.1). Lean starts from `‖V‖ ≤ ε n`.
- That the KMS gap is `0` if `ℒ†` has a stationary observable that is not a multiple of the identity (Section 1.1).
- The other remarks and the discussion of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
