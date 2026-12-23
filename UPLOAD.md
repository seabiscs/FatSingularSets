# Preparing the GitHub repository

This is the Lean source tree intended for [seabiscs/FatSingularSets](https://github.com/seabiscs/FatSingularSets). Put the contents of the extracted folder at the repository root, with `lakefile.toml`, `lean-toolchain` and `FatSingularSets.lean` at the top level. Include the hidden `.github` directory and `.gitignore`. A Git client can add the full directory, including the vendored dependency and audit files.

The [verification commands](README.md) run from that root. The source ZIP excludes build caches, the TeX manuscript, PDFs and the separate challenge used for local comparisons. [The manuscript manifest](audit/manuscript.json) identifies the revised TeX by its exact hash. A manuscript copy is optional for repeating the TeX comparison.

The project-owned license remains undecided. Preserve the [De Giorgi license](vendor/DeGiorgi/LICENSE), [citation](vendor/DeGiorgi/CITATION.cff) and [notices](vendor/DeGiorgi/NOTICE.md). No human review has been reported.

The checksums describe this source snapshot. Run `shasum -a 256 -c audit/SHA256SUMS` before editing the distribution. Changes to tracked files will require an updated manifest. This archive is separate from any registry submission.
