# Independent verification

## Results for version 1.0.0

On 23 December 2026 a fresh project build on Windows 11 used Lean 4.36.0 and the pinned dependency cache, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The commands were `lake build --wfail` and `python scripts/verify.py` with Python 3.12. The build started without project artifacts. All 3,256 Lean files, the three build and dependency files and the verification scripts in this release match the checked files byte for byte. The SHA-256 digest of [the build input list](../scripts/sources.sha256) is `a4ea17e99ebeac2428e3ac7fd2b7217e10ac44fc664f42ed20127f8fe829634c`.

| Check | Result |
|---|---|
| Build and elaboration | 14,036 Lake jobs, 3,256 project modules including the root, no warnings or errors, no upstream recompilation. All 9,768 project artifact parts retained the same hashes throughout verification. |
| Statements | Both theorem applications passed with the full types. Five explicit classical premises occur in one statement and seven in the other, with three in common. |
| Proof dependencies | The two roots reach 9,529 and 2,301 project names respectively, with 10,272 in their union. The graph contains 202 records of explicit classical parameters. |
| Axioms | Both roots and the entire library use only `propext`, `Classical.choice` and `Quot.sound`. The walk from all 36,258 project names reached 111,811 names including upstream dependencies. |
| Kernel replay | The three successive segments added 36,169, 28 and 61 declarations. The replay checked equality for 235 repeated entries. |

The scope and definitions in the paper were compared with the Lean statements separately. These comparisons include written arguments. Their mathematical validity does not follow from a successful run of the verifier.

## Rebuild

Use a fresh checkout, Git, elan and Python 3.11 or newer. The verifier uses only the Python standard library. Run the following in the project root. Keep the toolchain and manifest unchanged. Start without a project build directory or extra Lean search paths.

```sh
lake exe cache get
lake build --wfail
python scripts/verify.py
```

The cache step requires network access on a new installation. Skip it when all nine locked dependency checkouts and their compiled artifacts are already present. If the cache is unavailable, Lake can build dependencies from source. Use the same package revisions. The pinned versions are [Lean 4.36.0](../lean-toolchain) and [Mathlib 4.36.0 with its transitive dependencies](../lake-manifest.json). The script checks Git revisions and tracked edits in the dependency directories. Use trusted dependencies and a clean environment.

The build covers 3,256 project modules. Allow several hours on a laptop. To limit concurrent compilation set `LEAN_NUM_THREADS` to `2` before the build. The verifier runs serially. Kernel replay can require substantial memory. Run one copy at a time. A nonzero exit or an interrupted run is incomplete.

## What to inspect

[The verifier](../scripts/verify.py) writes tab-separated results and lists in `.verification/`. Each run replaces these generated files. It checks the [source inventory](../scripts/sources.sha256), both approved commands, the library imports and the package revisions. It also hashes the public, server and private parts of each project module before and after the probes.

| Output | Meaning |
|---|---|
| `consumer.tsv` | Both full theorem types checked by application. The two axiom lists should each contain exactly `propext`, `Classical.choice` and `Quot.sound`. |
| `graph.tsv`, `main-closure.txt`, `topthm-closure.txt` | Project declarations, typed edges, explicit classical parameters and reachable names. Compare with the [proof guide](PROOF-DEPENDENCIES.md). |
| `closure.tsv` | A census of project names followed by three transitive walks, including upstream references, for each root and the entire library. |
| `modules.txt` | Dependency order computed from imports. Every project module must occur. |
| `prefix.tsv`, `edge.tsv`, `last.tsv` | Kernel receipts. Each module has a beginning and a replay record. All three files must finish with a matching `DONE` record. |

The expected last message is `Checks passed for both conditional theorems.` A different source tree requires a new comparison. The inventory is a consistency check. It requires a trusted copy of the release.

## Kernel replay and trust

[Segment](../scripts/Segment.lean.in) checks the first 3,246 modules in order, starting with upstream imports. It reads all three artifact parts and replays declarations from the private part. It rejects project axioms, unsafe or partial declarations and unequal duplicate entries. A repeated declaration can be reused only when Lean's `ConstantInfo` comparison succeeds. The final nine modules reload the checked prefix and the intervening module. Both public theorems must exist in the resulting kernel environment.

[SourceReplay](../scripts/SourceReplay.lean.in) handles the intervening module `StableRemoval.RadialLastEdge` separately to control memory. It imports the module's recorded dependencies at exported visibility, as for normal module compilation. It replays all 28 entries from the target's private part one at a time in dependency order. This includes `radial_last_edge_residual`.

The replay uses `Lean.Kernel.Environment.replay` in the pinned toolchain. It trusts the compiler, loader, kernel and upstream libraries. It does not replay third-party libraries or use a second kernel implementation. The combined import environments do not establish minimal imports. The axiom traversal follows upstream dependencies, but neither check proves the [nine classical premises](CLASSICAL-INPUTS.md) or the written mathematical identifications. The [statement comparison](STATEMENTS.md) explains what the two proofs establish.

## Scope of the manuscript comparison

The manuscript revision changes the exposition and the comparison documents. The Lean source inventory is unchanged. The build, graph, axiom checks and replay apply to those proof files. They do not check the LaTeX, bibliographic reductions, interpretation of the definitions or the applications. See [the statement comparison](STATEMENTS.md) for the two document hashes and the command hashes.
