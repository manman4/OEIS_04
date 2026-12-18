# A403799 verification map

[Mathematical method](403799_method.md) · [Japanese](403799_verification_ja.md) · [Lean project](A403799Lean/README.md) · [C++ source](403799_01.cpp)

## Proof dependencies

The definition in [Definitions](A403799Lean/A403799Lean/Definitions.lean) permits unused colours. Failure with one fewer colour therefore excludes every smaller palette. [Main](A403799Lean/A403799Lean/Main.lean) combines the following branches in `twelve_terms`.

| Branch | Lean reductions | Finite work |
|---|---|---|
| Upper bounds | `passes_iff`, `upper` | Verify a table on every four-set for each order. |
| 4–8 | `repeat_unique`, `double_count`, `endpoint_bound`, `small_exclusions` | C++ also checks DP minima 33, 36, 84. The Lean proof does not need them. |
| 9–13 | `two_centers`, `linear_lower`, `decomposition`, `thirteen` | No external lower-bound hypothesis. |
| 14 | `rooted_of_twelve`, `count310`, `five_points`, `tail_reduction`, `rooted_projection`, `best_exists`, `key_iff_iso`, `order_candidates` | Exhaust the rooted representatives in `check_rooted_n14_k12`. |
| 15, all cases | `mark_exists`, `row_budget`, `totals`, `case_bounds`, `parallel_cover`, `extra_packing`, `exact_columns` | Generate full classes, compatible residual triangles and exact covers. |
| 15, fast paths | `seven_bound`, `filter30`, `filter31`, `three_blocks`, `fast_threshold` | For three full classes, batch the cases with 30 and 31 triangles. Pass survivors to the general solver. |
| Reconstruction | `generated_rows`, `compressed_branch`, `lifted_projection`, `permuted_passes` | Expand each selected key and check the resulting edge colouring. |

### Representatives and reconstruction

For order 14, `completion` and `link_types` give the rooted system and the four possible cycle types. For any fixed subset of the triples, `sts_branch` shows that every uncovered pair has a completing triple with all three pairs still available. This justifies choosing a pair with the fewest options in `enumerate_all_sts15`. In [LinkSeed](A403799Lean/A403799Lean/LinkSeed.lean), `push_outside` transports the uncovered edges and `second_seed` fixes the second link while preserving the first. In `lower14`, `third_completion` establishes uniqueness of the third point for pairs through the root and for old pairs. The proof uses `best_exists` and `key_iff_iso` to obtain an isomorphism from equal minimum keys. The image of the original root determines which of the 15 tests to use. [RootTransfer](A403799Lean/A403799Lean/RootTransfer.lean) restricts the resulting permutation to the old points after root deletion. The proof transports the colouring and rederives the necessary conditions.

[Ordered](A403799Lean/A403799Lean/Ordered.lean) connects `rooted_projection` to `check_rooted_n14_k12`. The theorem `order_candidates` selects the least remaining missing point. The number of distinct points still needed gives the inclusive bound `v <= 14 - need`. Each prefix passes the separate cherry, base and uncovered-triple checks. At depth eight a successful tail test ends the search. Otherwise a ninth candidate is required.

For order 14, [Orbits](A403799Lean/A403799Lean/Orbits.lean) proves the orbit formula and the sum for disjoint orbits. The lemma `accepted_count` applies when acceptance depends only on the labelled blocks. In [Pasch](A403799Lean/A403799Lean/Pasch.lean), `pasch_invariant` transports the score of each vertex. An increment records an unordered pair of starting blocks and their cross-pairing’s third point. The two successful pairings, when both exist, have distinct third points by `distinct_crossings`. For any attained key satisfying the first two score minima and the forced third-point rule, `sts_order_count` gives the full stabilizer count.

[OrderExists](A403799Lean/A403799Lean/OrderExists.lean) proves that an admissible order exists for `canonicalize_sts15`. [Canonical](A403799Lean/A403799Lean/Canonical.lean) proves that the sorted triple key distinguishes labelled systems and that minimum keys agree exactly for isomorphic systems. The lemma `triple_order` compares the base-16 codes in `encode_sts`. In [STSCheck](A403799Lean/A403799Lean/STSCheck.lean), `stored_mass` applies the stabilizer count to representatives obtained from completions with distinct minimum keys. The sum counts the represented orbits only. The program still enumerates completions and checks keys.

[ThirdTable](A403799Lean/A403799Lean/ThirdTable.lean) constructs the third-point lookup from a completion and proves the inverse identity for distinct inputs. [Fork](A403799Lean/A403799Lean/Fork.lean) and [Crossings](A403799Lean/A403799Lean/Crossings.lean) handle either ordering of the endpoints. Disjoint blocks add nothing. If both crossings succeed, they count separately. In [PaschCount](A403799Lean/A403799Lean/PaschCount.lean), `scores_iff` sums the updates and `scored_iff` identifies the resulting minimum with `BestOrder`. The proof of `lower14` uses this equivalence when applying `RootRecords.keys`.

For order 15, [Catalogue](A403799Lean/A403799Lean/Catalogue.lean) starts with pairs of parallel classes. The parent of a triple is a pair, the parent for sizes 4 through 6 is a triple, and the parent for size 7 has size 6. The hypotheses on the pair shapes and the forced seventh class come from `seed_projection` and `forced_projection`. Before colouring, [ClassKeys](A403799Lean/A403799Lean/ClassKeys.lean) proves the generation rule in `extraPool_seventh`. Six parallel classes use twelve of the fourteen edges at each point, so two distinct residual triangles cannot meet. If five remain, they cover all fifteen points. Given the matrix check, `seventh_key_exists` then supplies a least key for the extended family. The induction `catalogue_complete` transports extensions to a stored parent. The two fixed classes in `KeyMatch` must be distinct and absent from the remainder. [MatrixSeeds](A403799Lean/A403799Lean/MatrixSeeds.lean) lifts row and column permutations to a permutation of the 15 points. In [Records](A403799Lean/A403799Lean/Records.lean), `added_projection` covers extensions starting at the first unused point of each new class. `emitted_collision` restores both omitted classes from the type and proves that equal keys suffice for merging. `records_catalogue` combines these checks.

For `canonicalize_t`, [AxisKeys](A403799Lean/A403799Lean/AxisKeys.lean) proves that row and column permutations for ordered pairs of classes give exactly the candidates in `Emitted`. [ClassKeys](A403799Lean/A403799Lean/ClassKeys.lean) proves injectivity of the sorted mask encoding, existence of a least key given `MatrixCheck`, and the equivalence between equal least codes and isomorphism. The smaller pair type always wins. The lower bound needs only safe merging. Uniqueness of representatives additionally requires distinct least codes.

Given a hypothetical valid colouring, `projection15` provides `Candidate15` internally. The proof constructs a packing, proves each required row meets the generation conditions and follows a compact cover for any allowed pivot. The original rows supply a lift. By `raw_write` every write from these rows agrees with the colouring, and `decode_restores` covers all three edge roles. The check may choose one ordering of the rows in `reconstruct_and_verify`. The theorem `permuted_passes` proves success for every ordering of the original rows, contradicting that check. No input assumption supplies the original rows or a successful restoration.

The following guards enter `lower15` through `Negative15`.

| C++ search decision | Lean justification |
| --- | --- |
| `enumerate_packings_tomita` | `Tomita.round_sound` and `Tomita.prefix_bound` bound even a partial last round. `packing_visited` preserves the target through the include or exclude branch at each pivot. |
| Three classes and 30 or 31 triangles | `active_subset` transfers the thresholds of 10 and 8 partitions to the uncoloured packing. `fast_projection` supplies a cover by the required regular or exceptional rows. |
| Reject fewer than ten rows or incomplete column coverage | `mask_projection` proves the existence of ten distinct masks even after dropping all costs. Any collection containing them and confined to the board covers the board. |
| Prune while generating a row | [RowPrefix](A403799Lean/A403799Lean/RowPrefix.lean) bounds all three charges for any subset of the completed stars and single edges. |
| Subtract the three row costs | `paid_projection` and `paid_sums` preserve the residual sums in any order, reserving one defect unit for each remaining row. |

Theorems `dp_profile` and `dp_exclusion` cover the alternative DP lower bound. Theorems `Count.packing_iff` and `Count.by_size` relate the optional independence polynomial to packing counts. [Truncation](A403799Lean/A403799Lean/Truncation.lean) proves that discarding coefficients above the cutoff after each addition and multiplication preserves every requested count. [Callback](A403799Lean/A403799Lean/Callback.lean) models an uninterrupted traversal of `enumerate_packings_tomita` for a fixed residual pool. Only entry to a call reports the current packing. The loop continues without reporting it again. Theorem `Count.trace_exact` gives every in-range packing exactly once. Theorem `Count.callback_count` equates the number reported for `B = 5*t + k` with coefficient `k`, including zero extra triangles when allowed. Neither the DP nor the optional count comparison is required by the twelve-term theorem.

[GraphRun](A403799Lean/A403799Lean/GraphRun.lean) models the empty graph, component products, cliques, paths, cycles and vertex deletion. `Count.shift_entries` gives the coefficient shift. `Count.runs_agree` permits reuse of results for the same graph and cutoff. `Count.verify_counts` equates the recursive result with the output count at each requested size for a complete traversal. The C++ implementation handles storage, arithmetic limits and interruption.

### Checks used by the implementation

[PackingGuards](A403799Lean/A403799Lean/PackingGuards.lean) applies before a colouring is known. Two triples share an edge exactly when they have at least two common points. At most seven triples meet a point, leaving at most four extra triples there for three fixed parallel classes. A five-set admits at most one distinct block, counting both an unordered pair of triples and a triple with its complementary unused edge. This bounds the mathematical candidates. The program must still enumerate each once. `paid_column_break` shows why a sorted column scan may stop at the first excessive defect.

[Tabu](A403799Lean/A403799Lean/Tabu.lean) proves the multiplicity, distinct-colour and penalty updates for a single recolouring. Zero total penalty is equivalent to passing all four-set checks. This gives no guarantee of finding a colouring within the restart budget. The program checks the resulting table directly.

In the optional count check, `Count.run_exists` uses `connected_pair_complete` and `regular_of_min_ne_one` to justify the two-vertex and cycle shortcuts. Both use the positive degree of every vertex in a connected component of size at least two.

## Finite verification boundary

[FiniteChecks](A403799Lean/A403799Lean/Main.lean) records three inputs. These are mathematical statements about the checks carried out by the program. Running Lean does not ingest logs or execute C++.

1. **tables** requires a passing colouring at each target. For 15 vertices the constructed 14-colouring passes all 1,365 four-sets.
2. **fourteen** uses `RootRecords`. Check both link tables, match the minimum key of every seeded completion to that of a stored representative, move each selected root to zero and exclude `Ordered14` after deleting it. The full run generated 80 STS(15) representatives and the labelled orbit sum 60,281,712,691,200. Testing 1,200 roots generated 20,115 individual candidates and no surviving family. The projection only uses necessary conditions.
3. **fifteen** requires [Negative15](A403799Lean/A403799Lean/SearchEnd.lean). `SearchRecords` requires the two matrix models, their seed entries and a matching stored key for each permitted extension of a stored parent. For each `Packing` satisfying `Reached`, consider every `Ready` cover satisfying `FastGate` and `Paid`. Each `Lifted` row assignment must fail the final test in at least one ordering. This includes all choices hidden by compression. Completeness of the concrete C++ loops, bit operations and early exits remains an external obligation.

| $`t`$ | Representatives | Packings | Prefiltered | Covers | Valid |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 7 | 0 | 720 | 0 |
| 6 | 49 | 433 | 0 | 1,992 | 0 |
| 5 | 9,719 | 39,668 | 0 | 1,982 | 0 |
| 4 | 13,933 | 3,697,680 | 0 | 2,133 | 0 |
| 3 | 251 | 254,915,108 | 5,003,609 | 14,149 | 0 |

These are counters from a completed eight-thread run. Packings are indexed by search case and representative. Covers count compact covers before expansion. Counts are regression checks. No implication from equal counters alone to completeness is used. A count-only run, an interrupted run, a single case or an upper-bound search cannot supply all three inputs.

### Independent normalization check

From `403/403799` run `python3 -B 403799_normalization.py`. The [script](403799_normalization.py) checks the relabelling of all 135,135 first matchings into consecutive pairs. It compares all 6,040 possible second matchings with the images of the four templates under permutations and flips of the six fixed pairs. It checks 2,040 empty-cell matrices against the two models under row and column permutations (1,440 and 600 respectively). Each occupied cell identifies one vertex. The script tests the mathematical templates independently of C++ and does not check the rest of the search.

## Reproduction

Start in the repository root with a C++17 compiler supporting unsigned 128-bit integers. Run the shell blocks in order. The C++ command has no timeout. Lean and Mathlib are pinned independently of the C++ build.

```sh
cd 403/403799 &&
clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  -pthread 403799_01.cpp -o 403799_01 &&
./403799_01 --threads 8
```

```text
PROVED: OEIS A403799 a(4..15) = 5, 5, 5, 7, 7, 8, 9, 10, 11, 12, 13, 14
```

```sh
cd A403799Lean &&
lake build &&
lake env lean A403799Lean/AxiomAudit.lean
```

The audit prints dependencies of theorems. It does not discharge the hypotheses of `FiniteChecks`. The older C/Python route remains available separately. Neither its external catalogue nor any saved colouring is required to run the C++ executable, which includes its own small-order witnesses.
