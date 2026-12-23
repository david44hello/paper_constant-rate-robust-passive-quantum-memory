# Kernel axiom audit

Lean reported dependencies for 62 distinct declarations in 62 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PassiveMemory.app_b_check_bounds` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.app_b_gibbs_lower` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.cor_5_4` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.def_2_2_decoder_channel` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.def_7_1_reach_decoder` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_bandwidth` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator_ref` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_1` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_qubits` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_reference` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_diamond` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_hermitianization` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_observable` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_states` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_a` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_b` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_c` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_a` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_b` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_c` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_7_2` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_1_locally_testable` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_2_a` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_2_b` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_2_c` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_3_i` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_3_ii` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_3_iii` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_4_fixed_temperature` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.main_1_4_unitary` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_counts` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound_rate` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_4_1` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_2` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_5` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_6` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sampler_bounds_reach` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sampler_detailed_balance` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sampler_evolution_is_channel` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_code_dim` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs_ref` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_reps_exist` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_4_2_gibbs_invariance` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_integrable` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_weight_gaussian` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_weight_metropolis` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_bandwidth` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_example` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_level` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_filtered` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_local` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_unitary` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii_gap` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_c` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_pauli_noise` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
