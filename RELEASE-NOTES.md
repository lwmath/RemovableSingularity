# Removable Singularities for Anisotropic Minimal Surfaces · v1.0.0

This first public release contains Lean 4 proofs of two [conditional implications](docs/STATEMENTS.md) for a properly embedded stationary surface near a puncture. Theorem 1.1 assumes local stability and also extends stability on each qualifying open set. Theorem 1.2 assumes local finite genus. In both cases the closure is an embedded stationary surface, represented near the point by one graph on a fixed disk for every Hölder exponent strictly between zero and one.

The proofs share three classical disk results. Theorem 1.1 also uses two planar Harnack estimates and Theorem 1.2 uses four results on curves and surfaces. These [nine explicit arguments](docs/CLASSICAL-INPUTS.md) remain unproved in this library. See the [proof guide](docs/PROOF-DEPENDENCIES.md) and [scope of the manuscript comparison](docs/ERRATA-AND-DEVIATIONS.md).

The fresh Windows build, both theorem applications, dependency and axiom checks and Lean kernel replay of project declarations passed with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a fresh checkout run `lake exe cache get`, `lake build --wfail` and `python scripts/verify.py`. The [verification report](docs/VERIFICATION.md) explains the checks and their limits.

See the [citation metadata](CITATION.cff), [Apache License 2.0](LICENSE) and [file manifest](SHA256SUMS).
