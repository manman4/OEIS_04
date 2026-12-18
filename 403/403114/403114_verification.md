# A403114: verification, proof and shortcut map

[日本語版](403114_verification_ja.md)

This index connects the [computational method](403114_method.md), its [Japanese version](403114_method_ja.md) and the [Lean project](A403114Lean/README.md). It records the original routes, what was skipped or replaced, and why the resulting conclusions are preserved. The map is not a substitute for the proofs or certificates themselves.

## Reading the map and identifying the baseline

- **L: Lean.** Mathematical implications, equivalences and inequalities checked by the kernel.
- **P: ordinary programs.** Deterministic finite counting, comparison or certificate checking. This does not mean the entire C/C++ or Python implementation has been formally verified.
- **E: external premises.** Facts such as catalogue completeness that depend on their sources. A count, file hash or check of individual graphs does not prove completeness.

The completion criterion is to verify numerical computations with ordinary programs and prove their mathematical foundations in Lean. The computational-method proof is complete under this criterion; recomputing every number in Lean and formally verifying every implementation are not required. A verified P result remaining an argument of an L theorem is different from an unperformed P check.

The code/proof baseline is commit `46b25de0d9f3d165cbc84015b46de40ed21e1c93`. The documentation immediately before this map is identified by `3c2d307f1f67454611147e2ba0e65baad6a64a17`. The [baseline directory](https://github.com/manman4/OEIS_04/tree/3c2d307f1f67454611147e2ba0e65baad6a64a17/403/403114) retains the earlier files. Keep these identifiers when reorganizing, and append the new version and changes.

The [order-twenty evidence bundle](A403114Lean/data/twenty/README.md) now includes both recorded CNFs and newly generated, verified LRAT certificates. The CNF hashes agree with the historical records. The certificates are new runs, not claimed historical originals; their provenance and hashes are retained separately.

## 1. Proof map from the definition to the 28 terms

At a merge in this diagram, the incoming evidence is combined. The table and final theorem make the external premises explicit.

```mermaid
flowchart TD
  D["L: Definition of cochromatic number and a(n)"] --> R["L: Add/remove classes, monotonicity, Ramsey bounds"]
  D --> B["L: Lower-bound witnesses and incidence counting"]
  D --> L8["L: Kernel checking of the order-eight CNF proof"]
  L8 --> U12["Upper bound 4 at order 12"]
  R --> U12
  E12["E: Complete order-twelve catalogue"] --> U12
  P12["P: Partition checks for all 1449166 graphs"] --> U12
  U12 --> U20["Upper bound 6 at order 20"]
  R --> M20["L: Reduction to two cross-edge models and CNFs"]
  U12 --> M20
  E16["E: Complete order-sixteen catalogue"] --> M20
  M20 --> U20
  P20["P: Actual CNF comparison and LRAT verification"] --> U20
  B --> F["Exact values a(1) through a(28)"]
  R --> F
  U12 --> F
  U20 --> F
```

| Connection | Original definitions/proofs | Evidence and conclusion |
| --- | --- | --- |
| D: definition | [Definitions.lean](A403114Lean/A403114Lean/Definitions.lean) | Define the minimum homogeneous partition size and its maximum over all graphs. |
| R: propagation | [ColorClasses.lean](A403114Lean/A403114Lean/ColorClasses.lean), [Monotonicity.lean](A403114Lean/A403114Lean/Monotonicity.lean), [Ramsey.lean](A403114Lean/A403114Lean/Ramsey.lean), [Propagation.lean](A403114Lean/A403114Lean/Propagation.lean) | Remove a homogeneous set as one part, obtain lower bounds from induced subgraphs, and use Ramsey upper bounds 6 and 20. |
| B: lower bounds | [PaleyWitnesses.lean](A403114Lean/A403114Lean/PaleyWitnesses.lean), [PartialProduct.lean](A403114Lean/A403114Lean/PartialProduct.lean), [CycleProduct.lean](A403114Lean/A403114Lean/CycleProduct.lean) | Explicit graphs, covers and incidence counting provide all lower bounds needed for the 28 terms. |
| L8: order eight | [EightUpperBound.lean](A403114Lean/A403114Lean/EightUpperBound.lean), [regeneration](A403114Lean/README.md#8頂点の有限証明の再生成) | Reduce every 28-edge-bit graph to finite cover conditions. Translate the necessary 10,311 steps for a 140-variable, 1372-clause CNF into ordinary Lean logic and check them in the kernel. |
| U12: order twelve | [TwelveReduction.lean](A403114Lean/A403114Lean/TwelveReduction.lean), [CatalogueBridge.lean](A403114Lean/A403114Lean/CatalogueBridge.lean) | A homogeneous four-set reduces to order eight. Otherwise use the complete catalogue and its exhaustive P partition check. |
| M20/U20: order twenty | [TwentyReduction.lean](A403114Lean/A403114Lean/TwentyReduction.lean), [CrossEdgeModel.lean](A403114Lean/A403114Lean/CrossEdgeModel.lean), [CachedTwentyInput.lean](A403114Lean/A403114Lean/CachedTwentyInput.lean) | Normalize a counterexample into a front four-clique and rear sixteen vertices. The rear catalogue has two graphs; only 64 cross edges remain unknown. Connect the CNF conditions to P comparison and unsatisfiability checks. |
| F: 28 terms | [EightUpperBound.lean](A403114Lean/A403114Lean/EightUpperBound.lean), [ReportedValues.lean](A403114Lean/A403114Lean/ReportedValues.lean) | `first_twenty_eight_of_upper_twelve_and_twenty` receives the order-12 and order-20 upper bounds and derives all terms using proved lower bounds and propagation. |

The current input interface, `first_twenty_eight_of_lexicographic_cached_input`, receives:

1. The order-twelve upper bound of 4.
2. Catalogue completeness for the two explicitly defined rear graphs of order sixteen.
3. Successful comparison of the internally generated CNF and the actual input.
4. Unsatisfiability of that input CNF.

Flag-list completeness, uniqueness and numbering are proved internally; a supplied list or assumed count of 873 is not needed. The concrete 937-variable, 108965-clause input is connected by the recorded P checks. Orders 1–11 have Lean proofs without external numerical premises; that is distinct from proving all 28 concrete values entirely in Lean.

## 2. Algorithmic shortcut map

The arrows preserve a value or meaning. The diagram does not assert that one implementation applies every shortcut in sequence.

```mermaid
flowchart LR
  G["Reference: all labelled graphs"] --> S1["S1: degree-ordered graphs"]
  DP["Reference: try every homogeneous DP part"] --> S2["S2: stop at a certified lower bound"]
  C["Reference: full-variable CNF specification"] --> S4["S4: omit impossible flags"]
  S4 --> O["Clause generation with ordered pairs"]
  O --> S6["S6/S7: omit reversed pairs and empty blocks; older route"]
  O --> S8["S5/S8: internal numbering and caching; current route"]
  Q["Reference: compare clauses in both directions"] --> S9["S9: sorting and duplicate removal"]
```

| ID | Work omitted or replaced | Preserved property and justification | Original reference/evidence to retain |
| --- | --- | --- | --- |
| S1 | Restrict DP to degree-ordered graphs instead of every labelled graph. | **Maximum value:** `exists_degree_ordered_copy`, `a_eq_sup_degree_ordered_partitionDP`. For induced subgraphs of any order `k ≤ n`, use `a_le_iff_degree_ordered_induced_partitionDP`. Ties are unrestricted; no unique representative per isomorphism class is claimed. | [Enumeration.lean](A403114Lean/A403114Lean/Enumeration.lean), [DegreeOrder.lean](A403114Lean/A403114Lean/DegreeOrder.lean). |
| S2 | Stop scanning candidates once a certified lower bound is reached. | **Every DP state value:** `partitionDPEarlyStop_eq_partitionDP`. A positive homogeneous-size bound remains valid in induced subgraphs. | [SubsetDP.lean](A403114Lean/A403114Lean/SubsetDP.lean), [EarlyStopDP.lean](A403114Lean/A403114Lean/EarlyStopDP.lean). |
| S3 | Use smaller upper bounds, witnesses and propagation instead of enumerating every order-28 graph. The C runtime does not reprove the order-12/20 lemmas. | **Exact values from matching bounds:** U12/U20/F above. Faster execution does not remove these lemmas or their E/P dependencies. | Both C/C++ implementations, the reductions, catalogues, original CNFs, certificates and checking records. |
| S4 | Omit flags for four-sets that fixed edges make nonhomogeneous. | **Equisatisfiability:** `reducedTwentyCNF_equisatisfiable`. This does not assert identical variable counts or clause lists. | [TwentyCNF.lean](A403114Lean/A403114Lean/TwentyCNF.lean), [ReducedTwentyCNF.lean](A403114Lean/A403114Lean/ReducedTwentyCNF.lean). |
| S5 | Construct the complete flag list and numbering internally instead of accepting an external list and arbitrary numbering. | **Coverage, uniqueness and a variable bijection:** `mem_executableFlagList`, `nodup_executableFlagList`, `mem_lexicographicFlagList`. Supplied-list checks are unnecessary for the current interface. | [SequentialNumbering.lean](A403114Lean/A403114Lean/SequentialNumbering.lean), [SuppliedFlags.lean](A403114Lean/A403114Lean/SuppliedFlags.lean), [ExecutableFlags.lean](A403114Lean/A403114Lean/ExecutableFlags.lean). |
| S6 | Keep one orientation of each disjoint pair rather than both. | **CNF meaning/equisatisfiability:** `forwardReducedClauses_iff`. Clause order, count and file bytes need not agree. | [ExecutableBlocks.lean](A403114Lean/A403114Lean/ExecutableBlocks.lean), [PairOrientation.lean](A403114Lean/A403114Lean/PairOrientation.lean). |
| S7 | Omit empty blocks for five-sets made impossible by fixed edges. | **Exact flattened clause-list equality:** `prunedNumberedClauses_eq`. Empty blocks are omitted; an empty clause expressing unsatisfiability is not deleted. | [PairOrientation.lean](A403114Lean/A403114Lean/PairOrientation.lean), [ActiveFiveBlocks.lean](A403114Lean/A403114Lean/ActiveFiveBlocks.lean). |
| S8 | Cache variable numbers instead of computing them repeatedly. | **Exact clause-list equality for the same reference blocks:** `cachedNumberedClauses_eq`. The current cache retains both pair orientations; it need not pass through S6/S7. | `suppliedAllBlocks` in [CachedTwentyInput.lean](A403114Lean/A403114Lean/CachedTwentyInput.lean) and the ordinary `numberedClauseList`. |
| S9 | Sort injective signed-literal keys and remove duplicates instead of searching both clause families. | **Boolean answer:** `sortedCnfMatchesB_eq`. `eraseReps_eq_destutter` connects the tail-recursive operation to the reference. Empty clauses remain. | [InputCheck.lean](A403114Lean/A403114Lean/InputCheck.lean), [SortedInputCheck.lean](A403114Lean/A403114Lean/SortedInputCheck.lean). |
| S10 | Check counts, variable totals and concrete input equality using ordinary programs instead of expensive kernel evaluation. | **Checked finite data plus proved mathematical connections.** This is the chosen division of verification work, not a formal proof of the whole Python implementation. | Both counters, the Lean exporter, exact comparison script, actual inputs, P results and L bridge theorems. |
| S11 | Use incidence counting and an explicit eight-part partition instead of all vertex-subset DP states of the order-25 product graph. | **Cochromatic number 8 for that witness:** `cycleProduct_cochromaticNumber`. Verify lower counting and upper partition separately. | [CycleProduct.lean](A403114Lean/A403114Lean/CycleProduct.lean), [Counting.lean](A403114Lean/A403114Lean/Counting.lean), C `product_lower` and its partition data. |

### Alternative implementations and witnesses

- **C:** [403114_01.c](403114_01.c) uses small labelled enumeration, all induced-subgraph DP states of the Paley graph, a fixed order-21 witness and incidence counting for the product graph. It reuses the checked order-12/20 upper bounds.
- **C++:** [403114_01.cpp](403114_01.cpp) generates and canonically labels Ramsey graphs with nauty, then performs extension searches. Two partition searches check the witnesses. This is another computational route, not a Lean formal verification of the C++ implementation or nauty.
- **Order 21:** distinguish the C adjacency masks, the C++ Paley extension and Lean's `partialProduct`. The C/C++ labelled tables differ; the Lean partial product is different data too. The data comparison found 108 edges for the C witness and 105 for the Lean partial product. All can establish the same lower bound 7 without being identical graphs.
- **Order 25:** C and Lean use the product graph; C++ uses a circulant representation. For C vertex `u=5b+x`, the C++ label is `5x+b`. An ordinary check of all 25×25 adjacency pairs verified this correspondence. This is not a Lean proof of the full C/C++ source-code correspondence.

An older interface being unused by the current call does not mean its module is unnecessary to the proof. The cached/sorted versions are proved using equalities or equivalences with simple reference versions. Keep those references and dependencies even when the visible entry point becomes shorter.

## 3. Checks performed and their scope

The following entries retain earlier completed checks. They are not a recipe to repeat every expensive search after each documentation edit.

| Check | What was checked | Result and boundary | Source/reproduction |
| --- | --- | --- | --- |
| V1 | Strict C compilation, Clang static analysis, UBSan and integer sanitizer. | Recorded passes. ASan failed during runtime initialization and is not counted as passing. This is not whole-program formal verification. | [Validation scope](403114_method.md#safety-and-verification-scope). |
| V2 | Compare C DP with an independent direct partition oracle on all 1099 labelled graphs of orders 1–5. | Every graph value agrees, rather than only the sequence of maxima. A finite test does not replace the general proof. | [Method](403114_method.md#safety-and-verification-scope). The dedicated oracle is not included in this public folder; the result is recorded there. |
| V3 | Matching C lower/upper bounds through order 28, normal/direct modes, malformed/out-of-range arguments and output streams. | Only determined values are printed. The two upper-bound lemmas are not reverified by that runtime. | [C implementation](403114_method.md#c-implementation). |
| V4 | Partition every one of the 1,449,166 order-twelve catalogue graphs into four homogeneous triples. | All passed. Catalogue completeness remains E. | [Order-twelve bound](403114_method.md#upper-bound-4-at-order-12). The full catalogue and exhaustive checker are not included here. |
| V5 | Independently reconstruct both order-twenty CNFs and check their LRAT certificates with cake_lpr. | Both UNSAT. UNKNOWN/timeouts are not success. New checked LRAT runs are now retained with the byte-identical inputs. | [Evidence bundle](A403114Lean/data/twenty/README.md). |
| V6 | Compare graph6 adjacency using two bit-position calculations; prove Lean decoding equals the explicit graphs. | The supported case is an order-16 line without header/newline. Not formal verification of I/O, hashing or catalogue completeness. | [RearGraph6.lean](A403114Lean/A403114Lean/RearGraph6.lean), [README](A403114Lean/README.md#16頂点の具体的な隣接データ). |
| V7 | Count flags by enumerating all four-sets and independently by front-vertex count. | 873 flags and 937 variables in each case. The expected count is used only after counting. | [check_rear_flag_counts.py](A403114Lean/check_rear_flag_counts.py). |
| V8 | Compare the ordinary Lean export's 213489 clauses with each 108965-clause input as integer clause sets. | Both contain exactly the same 108965 distinct clauses. No concrete Lean proof term of success was added. | [Exporter](A403114Lean/export_twenty_cnf.lean), [comparison](A403114Lean/check_twenty_cnf.py), [record](A403114Lean/README.md). |
| V9 | Full Lean build and axiom audit of 353 roots. | After the last proof addition: 3179 jobs succeeded, zero warnings; only `propext`, `Classical.choice`, `Quot.sound`, no custom axioms or proof holes. Recheck the appropriate version after future changes. | [AxiomAudit.lean](A403114Lean/A403114Lean/AxiomAudit.lean), pinned dependencies and baseline. |
| V10 | Run all four regeneration scripts in an isolated copy and compare 50 generated Lean files during the document audit. | Byte-identical to current files; originals unchanged. | [Regeneration](A403114Lean/README.md#8頂点の有限証明の再生成). |

Most checks above are inherited completed records, not newly repeated computations. For the evidence bundle, both LRATs were newly generated and checked, the bundled CNF generator reproduced the exact earlier input bytes, and its small-instance tests checked 16384 assignments plus CLI file protection. V8's expensive Lean export was reused because the input hashes and Lean source were unchanged. The order-21/25 data comparisons above did not recompute cochromatic numbers.

## 4. Original evidence, derived files and identifiers

**“Verified” and “the original evidence is included” are different claims.** Hashes and success records alone cannot recover a certificate's contents.

| Material | Identifier/current availability | Preservation rule |
| --- | --- | --- |
| Reference specifications, optimized versions, generators and C/C++ code | Baseline commits and links above. | Retain original and optimized versions. Keep old Git references and this mapping when moving them. |
| Order-eight CNF | [eight.cnf](A403114Lean/data/eight.cnf), 16,654 bytes, 140 variables/1372 clauses; SHA-256 `de348272ae79d7cb3bda2f64716f0ffdc8c105e7f84f244e7a4c739ce809430f`. | Keep the input and the Lean proof generated from it. |
| Order-eight LRAT restricted to necessary steps | [eight.lrat](A403114Lean/data/eight.lrat), 981,818 bytes; SHA-256 `9e7ccfd39f0af373cbb488da9fa35fe44f6e8ee46a12110ea662c6a3b6bfbd85`. | This is the restricted version. The solver's unreduced original is not included and cannot be located from this folder alone. Preserve any separately located original too. |
| Order-twelve catalogue gzip | SHA-256 `4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f`; not included. | Keep the catalogue, exhaustive checker and result together. A count alone is insufficient. |
| Original order-sixteen catalogue bytes | [r44_16.g6](A403114Lean/data/twenty/r44_16.g6), 44 bytes; SHA-256 `b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927`. The strings and adjacency tables also remain in Lean. | Distinguish original bytes, provenance and decoded data; compare a reconstruction with both the hash and acquisition record. |
| Actual order-twenty case 0 CNF | [case0.cnf](A403114Lean/data/twenty/case0.cnf), 937 variables/108965 clauses; SHA-256 `5b8c5aec81f66a69dfef658de950242d47d7d3a57ec688af6f4cf0fbed1f84f7`. | Keep the original numbering/clause sequence that the certificate references. Do not replace it with normalized comparison data. |
| Actual order-twenty case 1 CNF | [case1.cnf](A403114Lean/data/twenty/case1.cnf), 937 variables/108965 clauses; SHA-256 `7e7b6033807ab0d1535d8cbd50c0fe7c05f25a05cb021238a3660e52622c8e6b`. | Apply the same rule without confusing the two cases. |
| Newly generated order-twenty LRATs and verification record | [case0.lrat](A403114Lean/data/twenty/case0.lrat), [case1.lrat](A403114Lean/data/twenty/case1.lrat), [metadata](A403114Lean/data/twenty/verification.json), [checksums](A403114Lean/data/twenty/SHA256SUMS). | Both new proofs were checked successfully. Historical LRAT originals were not located in the searched task directories; do not describe these new runs as recovered originals. Retain these exact new proofs with their inputs. |
| The 213489-clause Lean export | Derived data compared as clause sets with the actual inputs. | Its duplicate clauses do not make it a replacement for the 108965-clause input and corresponding LRAT. |

The supplied order-twenty data can now be rechecked without another SAT search, using an installed cake_lpr. The full order-twelve catalogue/checker and the unreduced historical order-eight proof are still outside this public folder. Availability and verification are recorded separately; no existing original was deleted while assembling the bundle.

## 5. Reverification entry points

Choose checks for the layer that changed, separating cheap checks from expensive recomputation. Documentation edits alone do not require full enumeration or another SAT search.

| Layer | Entry point | Additional requirements |
| --- | --- | --- |
| Lean definitions/proofs/bridges | In `A403114Lean`: `lake build`, then `lake env lean A403114Lean/AxiomAudit.lean`. | Pinned Lean/Mathlib; see the README for initial dependencies. |
| Concrete flag count | `python3 -B check_rear_flag_counts.py` in `A403114Lean`. | Included adjacency data; no catalogue download needed. |
| Reproduce the exact CNF bytes | `python3 -B generate_twenty_cnf.py --check data/twenty`. | Included raw graph6 input. |
| CNF/Lean-generator equality | `python3 -B check_twenty_cnf.py data/twenty/case0.cnf data/twenty/case1.cnf --timeout 180`. | Build the required Lean modules first. |
| Certificates | Follow the [bundle instructions](A403114Lean/data/twenty/README.md) for each supplied CNF/LRAT pair. | An installed cake_lpr; no new SAT search. |
| Independent encoding/CLI tests | `python3 -B test_generate_twenty_cnf.py`. | Python standard library; no solver. |
| Order-eight regeneration | Run the four generators in an isolated copy and compare. | Included CNF/LRAT; generators overwrite generated files, so do not run them on the original copy. |
| C/C++ output | Use the [separate build/run instructions](403114_method.md#c-and-c-implementations). | C++ requires nauty; do not use known answers as computational premises. |

## 6. What future reorganizations must retain

Reorganization need not mean deleting files. Preserve both the old route and the optimized route:

- For every S entry, record old/new files or theorem names, versions and the preserved property. Clause-list equality, equisatisfiability, a Boolean answer and a final extremal value are different guarantees.
- Identify assumptions removed by a new shortcut and those still needed. A missing entry-point parameter does not establish that an older lemma/import is unused.
- If numbering, clause order or multiplicity changes, do not blindly reuse an old LRAT. Keep its original input and verify the new data's correspondence and any required certificate checks.
- Compare performance on the same inputs/scope and record environment conditions. Do not mix incomplete experiments with completed comparisons.
- Keep retrievable Git history or a separate original archive. Merely writing down a commit ID/hash is not a substitute for retaining the actual files.
- If a check uses temporary storage, preserve accepted inputs, certificates and results before cleanup. Distinguish these originals from reproducible intermediate comparison JSON.
- Record missing original data honestly. A regeneration or new SAT run is a new record, not evidence that the historical execution files survived.

Refer to the S identifiers in change records to show what was omitted, which original was retained and which guarantee justifies the shortcut.
