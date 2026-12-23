# Mathematical scope and verification

This release follows `dkm_fat.tex` with SHA-256 `82a5790e7b38ce359b5abff9949687adf7854f7c460a31ff02062b0bdb3b3fca`. The [manuscript record](audit/manuscript.json) identifies the exact source, the numbered items and the files containing the two principal theorems and their definitions.

## What was checked

The [numbered statements](audit/NumberedStatements.md) link the manuscript's 32 numbered items to their Lean declarations. The [full index](audit/SourceMap.md) also includes the regularity results in the introduction, intermediate estimates and sharpness arguments. There are 114 indexed theorems. Some arguments span several declarations. The [section review](audit/SectionReview.md) describes how the development supplies the hypotheses of intermediate results.

| Result | Scope in this release |
|---|---|
| Theorem 1.1 | One choice of target dimension and quantitative constants works for all $n\ge3$. The same minimizer satisfies the Dirichlet uniqueness, Cantor cylinder, measure, dimension, pointwise and Sobolev conclusions. The finite-exponent equivalence excludes the threshold itself. |
| Corollary 1.2 | The supremum over local minimizers with arbitrary positive target dimension and admissible ellipticity constants is $n-2$. No member of the set attains it. The uniform strict gap for fixed data is derived inside Lean. |
| Regularity | The all-radii characterization uses all positive real radii tending to zero. On the regular set the Sobolev class has a smooth representative. A representative continuous there is itself smooth there. |
| Equation (4.15)₃ | The simultaneous estimate now covers the Euclidean norms of the first and second derivative arrays and their operator norms. The lower endpoint $R=R_0$ is included. |
| Proposition 6.3 | The input to [exists_full_cellIteration](FatSingularSets/PaperIteration.lean#L43) consists of the two exponents and the four strict inequalities. Lean chooses the parameters and proves uniform convergence, the Hölder bound, strong local second-order Sobolev convergence and the copy identities. |
| Sections 7 and 8 | The extension theorem chooses its integration data internally. The construction gives the pointwise sharpness and quantitative oscillation estimates. The necessity argument also covers almost-everywhere bounds on a weak gradient for the constructed cylinder. |

The [principal comparison](audit/PrincipalStatements.md) checks the source hypotheses, order of quantifiers, domains and definitions. The two main statements and the corrected display are also tested by direct applications at expanded types in [CheckStatements.lean](scripts/CheckStatements.lean). These checks found no extra assumptions or weakened conclusions in the two main results.

## The revised display on page 16

In [WarpBounds.lean](FatSingularSets/WarpBounds.lean#L77), the derivative perturbation $D=D\Phi_i-I$ satisfies

$$
\lVert D\rVert_{\mathrm F}=\lVert D\rVert_{\mathrm{op}}\le\frac{R_0}{2R}\le\frac12.
$$

The rank-one formula, including the zero case, gives the norm equality. For $A=D^2\Phi_i$, Lean tabulates $A(e_j,e_k)$ for all nine pairs of basis vectors. Their joint Euclidean norm is at most $3\lVert A\rVert_{\mathrm{op}}$. The proof takes $c=3B$ from the uniform second derivative bound $B/R^2$. The choice of $c$ precedes the number of centers, the index, the radius and the evaluation point. It occurs only in the second derivative estimates. The first derivative bound uses the prescribed $R_0$ exactly. This resolves the earlier ambiguity at line 1022.

## Scope of the review

- The [source comparison](audit/source-identity.txt) confirms that the 32 numbered environments and 24 proof environments are unchanged from the earlier manuscript. The revision clarifies (4.15), updates a background citation and the bibliography, shortens an introductory explanation and adjusts the acknowledgments of AI use. The [historical record](audit/baseline-frozen-anchors.json) describes the earlier Lean 4.33.0 sources. Its old hashes identify that history. The [current record](audit/manuscript.json) corresponds to this release.
- At $n=2$ Lean proves emptiness of the singular set. Mathlib gives the empty set Hausdorff dimension zero. The numerical strict inequality below $n-2$ is proved for $n\ge3$, which is the range of Corollary 1.2.
- Section 4 fixes a particular admissible smooth cutoff. Intermediate constants and proof choices can differ while retaining the required dependencies. In particular, a radius can be increased in the single-cell argument. The target dimension and ellipticity ratio are bounds for the construction, with no optimality claim.
- The coverage concerns the paper's mathematical results. The project does not independently prove every literature citation or every informal identity in the exposition. The source comparison is an AI-assisted mathematical review. No human review has been reported.

## Verification evidence

The project uses Lean 4.35.0 and the dependency revisions in [lake-manifest.json](lake-manifest.json). The local build compiled the project and the bundled De Giorgi sources from scratch using cached external dependencies. The [build record](audit/build.txt) lists the modules. The [source scan](audit/source-scan.txt) covers the 206 Lean files in the original proof distribution. The [axiom audit](audit/axioms.txt) checks the owning module of each indexed theorem and walks the dependencies of all project and vendored declarations, including private declarations. Its permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

A [comparison with the previous release](audit/revision-comparison.txt) using Scott Armstrong’s statement driver found the same 112 pre-existing theorem types and the same 157 project and vendor constants reachable from their statements. The two additions are the norm identity and the simultaneous derivative bounds for (4.15)₃.

The [elaborated types](audit/elaborated-types.txt), [expanded checks](audit/expanded-statements.txt) and [iteration check](audit/iteration-check.txt) record the other statement tests. The [kernel replay](audit/kernel-replay.txt) covers all 202 library and vendor modules. An independent [comparison of the two main types and 16 project definitions](audit/statement-comparison.txt) used Scott Armstrong's statement driver. The [local Comparator run](audit/comparator.txt) checked these two proof targets with Lean and con-ron in a separate test directory. It ran on macOS with the Linux sandbox disabled. That earlier run used an external challenge. This branch includes a separate [Challenge](Challenge.lean) built from the same definitions and theorem statements. Its two deliberate statement placeholders are isolated from the proofs. The [Palomar workflow](.github/workflows/palomar.yml) checks the submitted pair at each pushed commit on this branch.

See [README.md](README.md) for reproduction commands. The [file manifest](audit/SHA256SUMS) covers every distributed file except the manifest itself.
