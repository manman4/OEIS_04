# A403114: order-twenty CNFs and checked LRAT certificates

This directory retains the two concrete inputs used by the order-twenty upper-bound argument, together with newly generated and checked LRAT certificates. See the [proof map](../../../403114_verification.md), [mathematical reduction](../../../403114_method.md#upper-bound-6-at-order-20) and [Lean interface](../../README.md).

## Provenance

Copies of the CNFs matching the previously recorded SHA-256 hashes were located. The bundled deterministic generator reproduces both files byte for byte. A retained historical LRAT was not located in the checked task directories: **the certificates here are new runs, not claimed historical originals.** They were generated and checked on 2026-12-05 (Asia/Tokyo). Existing input copies were left unchanged.

The 44-byte `r44_16.g6` is the two-graph input from Brendan McKay's [Ramsey graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html). It agrees with the two graphs embedded and decoded in the Lean project. Catalogue completeness remains an external premise; storing these two lines does not prove completeness.

## Recorded results

| Case | Variables | Clauses | LRAT bytes | CaDiCaL | cake_lpr |
| --- | ---: | ---: | ---: | --- | --- |
| 0 | 937 | 108965 | 650795 | UNSAT, exit 20 | VERIFIED UNSAT, exit 0 |
| 1 | 937 | 108965 | 486735 | UNSAT, exit 20 | VERIFIED UNSAT, exit 0 |

`verification.json` records every input/certificate hash, the checker binary hash, the generator hash and the test results. `SHA256SUMS` checks the five mathematical data files. Raw machine-specific diagnostic logs, solver/checker executables and their program sources are not included.

CaDiCaL was version 3.0.1, using `--lrat --binary=false -q -t 60`. The installed cake_lpr source checkout was `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`; its recorded CakeML and HOL4 revisions and formal-source link are in the metadata. Different builds may have different binary hashes.

The earlier completed Lean-export comparison remains applicable to these byte-identical CNFs: each case has 937 variables; 213489 generated clauses and 108965 stored clauses have the same 108965 distinct clauses. That expensive exporter comparison was not repeated for this packaging step. The new LRAT checks and generator checks were executed for this package.

## Recheck without rerunning SAT

Run from the `A403114Lean` project directory. `cake_lpr` must be installed and on `PATH` (or replace its name with your installed path). These commands must all succeed:

```sh
python3 -B generate_twenty_cnf.py --check data/twenty
(cd data/twenty && shasum -a 256 -c SHA256SUMS)
cake_lpr data/twenty/case0.cnf data/twenty/case0.lrat
cake_lpr data/twenty/case1.cnf data/twenty/case1.lrat
```

Both checker runs must exit 0 and print `s VERIFIED UNSAT`. Checking the stored proof does not require a new SAT search. This is an ordinary execution of a formally verified checker; it is not an additional Lean proof term discharging the input-unsatisfiability premise.

The independent small-instance tests require only Python's standard library:

```sh
python3 -B test_generate_twenty_cnf.py
```

They check all 16384 cross-edge assignments over all labelled four-vertex rear graphs of the six-vertex analogue, directly against the graph definition, and exercise the generator's file-protection behavior. This finite test complements the Lean reduction and exact input hashes.

## Generate another pair of certificates

Use a new working directory and retain the resulting files. The generator refuses nonempty output directories, and the supplied evidence is never overwritten:

```sh
work_dir=$(mktemp -d)
python3 -B generate_twenty_cnf.py --output "$work_dir"
cadical --lrat --binary=false -q -t 60 "$work_dir/case0.cnf" "$work_dir/case0.lrat"
cake_lpr "$work_dir/case0.cnf" "$work_dir/case0.lrat"
cadical --lrat --binary=false -q -t 60 "$work_dir/case1.cnf" "$work_dir/case1.lrat"
cake_lpr "$work_dir/case1.cnf" "$work_dir/case1.lrat"
```

CaDiCaL returns **20** on UNSAT, rather than shell success 0; a shell `&&` chain or `set -e` must not mistake that expected status for an unverified proof. A timeout, UNKNOWN or missing/failed proof check is incomplete. Record the new tool versions, hashes and results separately; do not relabel a new certificate as an older original.
