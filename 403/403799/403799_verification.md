# A403799 verification map

[Mathematical method](403799_method.md) · [Japanese](403799_verification_ja.md) · [Lean project](A403799Lean/README.md) · [C++ source](403799_01.cpp)

## Proof dependencies

The definition in [Definitions](A403799Lean/A403799Lean/Definitions.lean) permits unused colours. Failure with one fewer colour therefore excludes every smaller palette. [Main](A403799Lean/A403799Lean/Main.lean) combines the following branches in `twelve_terms`.

| Branch | Lean reductions | Finite work |
|---|---|---|
| Upper bounds | `passes_iff`, `upper` | Verify a table on every four-set for each order. |
| 4–8 | `repeat_unique`, `double_count`, `endpoint_bound`, `small_exclusions` | C++ also checks DP minima 33, 36, 84. The Lean proof does not need them. |
| 9–13 | `two_centers`, `linear_lower`, `decomposition`, `thirteen` | No external lower-bound hypothesis. |
| 14 | `rooted_of_twelve`, `count310`, `five_points`, `tail_reduction`, `rooted_projection` | Exhaust the rooted representatives in `check_rooted_n14_k12`. |
| 15, all cases | `mark_exists`, `row_budget`, `totals`, `case_bounds`, `parallel_cover`, `extra_packing`, `exact_columns` | Generate full classes, compatible residual triangles and exact covers. |
| 15, fast paths | `seven_bound`, `filter30`, `filter31`, `three_blocks`, `fast_threshold` | For three full classes, batch the cases with 30 and 31 triangles. Pass survivors to the general solver. |
| Reconstruction | `compact_injective`, `pivot`, `reconstruction`, `projection15` | Expand compact keys, restore roles and test every candidate colouring. |

## Finite verification boundary

[FiniteChecks](A403799Lean/A403799Lean/Main.lean) records three inputs. These are mathematical statements about the checks carried out by the program. Running Lean does not ingest logs or execute C++.

1. **tables** requires a passing colouring at each target. For 15 vertices the constructed 14-colouring passes all 1,365 four-sets.
2. **fourteen** rules out `Survives14` for every rooted system. The full run generated 80 STS(15) representatives and the labelled orbit sum 60,281,712,691,200. Testing 1,200 roots generated 20,115 individual candidates and no surviving family. The projection only uses necessary conditions.
3. **fifteen** rules out a passing reconstruction of any [Candidate15](A403799Lean/A403799Lean/Verification.lean) for each $`3\le t\le7`$ and $`30\le B\le35`$. The contract represents a reconstructed row assignment by its edge table and marks. The actual program iterates representatives, packings, component masks and their lifts. Completeness of the concrete enumerators, including canonicalization and mask operations, is part of the external verification.

| $`t`$ | Representatives | Packings | Prefiltered | Covers | Valid |
|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 7 | 0 | 720 | 0 |
| 6 | 49 | 433 | 0 | 1,992 | 0 |
| 5 | 9,719 | 39,668 | 0 | 1,982 | 0 |
| 4 | 13,933 | 3,697,680 | 0 | 2,133 | 0 |
| 3 | 251 | 254,915,108 | 5,003,609 | 14,149 | 0 |

These are counters from a completed eight-thread run. Packings are indexed by search case and representative. Covers count compact covers before expansion. Counts are regression checks. No implication from equal counters alone to completeness is used. A count-only run, an interrupted run, a single case or an upper-bound search cannot supply all three inputs.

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
