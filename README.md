# Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/QCMQU.XXLGN  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25452022  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25348895  
**Hexagon Math:** https://hexagonmath.org/2612.03661

## Abstract

We prove that any family of asymptotically good, bounded-degree binary CSS quantum locally testable codes on n qubits is a constant-rate passive quantum memory that survives low-temperature thermal noise and weak static perturbations with no active error correction. Below a positive temperature threshold, suppose we add any few-body perturbation whose global norm is below a constant per-qubit threshold that does not depend on temperature down to zero temperature. When we decode with the fixed minimum-weight decoder (an ideal map, not claimed efficient), we recover bare codewords on all Theta(n) logical qubits to exponentially small diamond-norm error for exponentially long times, and for low-syndrome noisy inputs we get the same stability relative to initial decoding. Our results cover Heisenberg-filtered dynamics, the Gaussian and shifted-Metropolis Chen-Kastoryano-Gilyen (CKG) quantum Gibbs samplers, and zero-temperature unitary evolution, giving unconditional constant-rate memories, exponential mixing-time lower bounds, exponentially small KMS gaps, and an extension to any bounded-degree stabilizer code whose Pauli energy barrier is linear. The proofs use no cluster expansions.

## Lean 4 Verification

11 of 12 checked statements are proved unconditionally (Theorems 1.1, 1.2 and 1.4, and the three parts of Theorem 1.3 for every family of codes with the properties stated in [CHLT26, Theorem 1.2]), and 1 (Theorem 1.3 with the existence of such a family) is proved from [CHLT26, Theorem 1.2] passed as a theorem input (not formalized in Lean, and not a custom Lean axiom). The words "explicit, polynomial-time computable" in Theorem 1.3 and the second code family [GGJ26, Theorem 4.14] are not formalized in Lean.

## Contents

- `paper/constant_rate_robust_passive_quantum_memory_v5.pdf`: the paper (v5, 24 pages).
- `paper/constant_rate_robust_passive_quantum_memory_v5.tex`: its LaTeX source.
- `paper/fig1_phase_diagram.pdf, paper/fig2_energy_windows.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (128 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-23 11:01:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
