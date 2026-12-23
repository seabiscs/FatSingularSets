# Verifying the Palomar branch

The Lean project is at the repository root. [The comparison](comparator.json) selects Theorem 1.1 and Corollary 1.2. The remaining library provides the proofs and supporting results. The original paper is linked in the [README](README.md).

1. Run `shasum -a 256 -c audit/SHA256SUMS` to check the snapshot. The manifest covers every tracked file except itself.
2. Follow the [build and audit instructions](README.md#verification). The source check permits exactly two statement placeholders in `Challenge.lean`. The library and `Solution.lean` must remain independent of it.
3. Check the [Palomar workflow](.github/workflows/palomar.yml) for the exact commit on the `palomar` branch. This runs the full mechanical preflight using Palomar’s pinned verifier.
4. For [Palomar intake](https://submit.palomar-registry.org/), use `seabiscs/FatSingularSets`, the full commit hash, `comparator.json` and the root `formalization.yaml`. The preflight alone does not submit or register the result.

The [Apache-2.0 license](LICENSE) applies to the project’s own formalization files in this snapshot. The [De Giorgi license](vendor/DeGiorgi/LICENSE), [citation](vendor/DeGiorgi/CITATION.cff) and [notices](vendor/DeGiorgi/NOTICE.md) accompany the vendored sources.
