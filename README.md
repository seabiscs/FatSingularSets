# Fat singular sets of minima of uniformly convex integrals

A Lean 4 formalization of the mathematical results in the [manuscript](https://github.com/seabiscs/FatSingularSets/blob/d23266b32a24c0637413997cc6628daa0fcbeb6c/dkm_fat.pdf) by Cristiana De Filippis, Jan Kristensen and Giuseppe Mingione.

For smooth autonomous integrands with a uniformly positive and bounded Hessian, the following bound is sharp. For each $n\ge3$, the singular set of a local minimizer has Hausdorff dimension strictly below $n-2$. The examples in the paper realize every dimension in $(n-3,n-2)$. Thus the supremum is $n-2$ and no minimizer attains it.

## Palomar comparison

[Challenge.lean](Challenge.lean) states Theorem 1.1 and Corollary 1.2 using only Mathlib imports. Each statement ends in a deliberate `sorry` so that readers can inspect it independently of the proof. [Solution.lean](Solution.lean) imports the two proved declarations. The proof library never imports the Challenge.

[comparator.json](comparator.json) selects these two results. The other results listed below belong to the supporting library. See [formalization.yaml](formalization.yaml) for authorship, sources, automation and the scope of review.

## Reading the proofs

| Result | Lean entry point |
|---|---|
| Theorem 1.1, the construction and sharp Sobolev equivalence | [exists_fat_singular_minimizer](FatSingularSets/Frozen/Theorem11.lean) |
| Theorem 1.1 with the sharpness remarks for the same examples | [exists_fat_singular_minimizer_with_sharpness](FatSingularSets/JointSharpness.lean) |
| Corollary 1.2, supremum and nonattainment | [singular_set_dimension_supremum](FatSingularSets/Frozen/Corollary12.lean) |
| Smoothness of a representative on the regular set, for $n\ge2$ | [IsLocalMinimizer.smooth_regularSet](FatSingularSets/RegularSmoothness.lean) |
| Singular-set characterization over all real radii | [IsLocalMinimizer.singularSet_eq_all_radii](FatSingularSets/PlanarRegularity.lean) |
| Equation (4.15)₃, both Euclidean and operator norms | [phi_derivative_estimates](FatSingularSets/WarpBounds.lean#L77) |
| Proposition 6.3, uniform convergence, Hölder bound, strong local Sobolev convergence and copy identities | [exists_full_cellIteration](FatSingularSets/PaperIteration.lean) |
| Uniform strict dimension estimate | [exists_uniform_singularSet_dimension_gap](FatSingularSets/PartialRegularity.lean) |

All names have prefix `FatSingularSets.`. See the [manuscript index](audit/SourceMap.md) for all sections, the [audit](AUDIT.md) for hypotheses and coverage, and the [module dependencies](Dependencies.md) for the import graph.

The source is [`dkm_fat.tex`](https://github.com/seabiscs/FatSingularSets/blob/d23266b32a24c0637413997cc6628daa0fcbeb6c/dkm_fat.tex), SHA-256 `82a5790e7b38ce359b5abff9949687adf7854f7c460a31ff02062b0bdb3b3fca`. The review was performed by AI agents. No human review has been reported.

The [numbered statements](audit/NumberedStatements.md) cover all 32 items in the supplied TeX. The [principal statement review](audit/PrincipalStatements.md) explains the scope of the main results. The [revised derivative estimate](FatSingularSets/WarpBounds.lean#L77) uses the explicit bound $R_0/(2R)$ in (4.15)₃. The [section review](audit/SectionReview.md) covers the intermediate statements and their hypotheses.

## Verification

With Elan, Git and Python 3 installed, run these commands from the project root.

```sh
lake exe cache get
lake build FatSingularSets Challenge Solution
python3 scripts/CheckSources.py
python3 scripts/CheckManuscript.py
lake env lean scripts/CheckStatements.lean
lake env lean scripts/CheckIteration.lean
lake env lean --run scripts/CheckProofAxioms.lean
lake env leanchecker -v FatSingularSets DeGiorgi
```

Lean and Mathlib are pinned to 4.35.0. The axiom audit verifies the owner of every theorem in the index and checks the dependency closure of all project and vendored declarations, including private ones. The [saved report](audit/axioms.txt) lists the results for 114 named theorems and gives counts for the whole library and its vendored dependency. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The proof library and its vendored dependency contain no proof placeholders. To check the manuscript against the index, use the linked TeX source.

```sh
python3 scripts/CheckManuscript.py "/path/to/dkm_fat.tex"
```

## Credits and release

Scott Armstrong’s [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20) guided the Lean workflow and statement comparison. The proof uses the Sobolev and Poincaré infrastructure of Scott Armstrong and Julia Kempe’s [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7). The [vendor notes](vendor/DeGiorgi/NOTICE.md) describe the included files, the endpoint extension and the compatibility port.

Cristiana De Filippis is the author and responsible maintainer of this formalization. The project’s own code and documentation are licensed under [Apache-2.0](LICENSE). The linked manuscript is outside the scope of this license. The [vendor license](vendor/DeGiorgi/LICENSE) and notices remain in force for the vendored code. See the [verification instructions](UPLOAD.md) for the Palomar branch.
