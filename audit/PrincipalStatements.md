# Statement review of the principal results

The input is the supplied manuscript by Cristiana De Filippis, Jan Kristensen and Giuseppe Mingione, *Fat singular sets of minima of uniformly convex integrals*. The source file is `dkm_hex (1).tex`. Its SHA-256 is `82a5790e7b38ce359b5abff9949687adf7854f7c460a31ff02062b0bdb3b3fca`. Source numbers below refer to that snapshot.

## Which statements were compared

The two approved anchors are t.1.v1 and c.1.v1. The archived baseline is a 4.33.0 record. The current snapshot is 4.35.0. In both files the declaration and proof after the namespace header agree byte for byte with the historical sources. The file hashes change with the module headers and visibility. The weak derivative module likewise changes its header. The variational module also names the standard scalar-isometry and topological-group instances in two sections. These instance witnesses are proved by instance synthesis and introduce no new mathematical premises. The [identity record](source-identity.txt) reports the source comparison and the [current manifest](manuscript.json) gives the hashes of the checked Lean files.

The expanded statement test in scripts/CheckStatements.lean uses each exported theorem directly as a term with the variational conditions written out. In particular it expands the energy comparisons, competitors, Hessian inequalities and definition of the singular set. A changed quantifier order, an extra premise or a weaker conclusion in those interfaces would require more than the direct application used here. Lean does not determine the meaning of the TeX. The correspondence below is a mathematical judgment by AI agents.

## Inputs of Theorem 1.1 and Corollary 1.2

An input is a universally supplied parameter or hypothesis. A consequent universal quantifier after an existence assertion is recorded with its scope in the discussion below. SOURCE indicates a parameter or premise in the text, STANDING an assumption set for the whole section, TYPING the representation of a mathematical object, RULED an approved change and EXCESS an input that would need a mathematical proof. The counts apply to the root statements, after distinguishing inputs from conclusions.

| Result | Lean input | Classification | Source |
|---|---|---|---|
| 1.1 | $s:\mathbb R$ | SOURCE | 409–412 |
| 1.1 | $\alpha:\mathbb R$ | SOURCE | 409–412 |
| 1.1 | $0<s$ | SOURCE | 412 |
| 1.1 | $s<1$ | SOURCE | 412 |
| 1.1 | $0<\alpha$ | SOURCE | 412 |
| 1.1 | $\alpha<(1-s)/2$ | SOURCE | 412 |
| 1.1 | $n:\mathbb N$ after the constants | SOURCE | 409, 414 |
| 1.1 | $3\le n$ | SOURCE | 409 |
| 1.2 | $n:\mathbb N$ | SOURCE | 438 |
| 1.2 | $3\le n$ | SOURCE | 438 |

| Result | SOURCE | STANDING | TYPING | RULED | EXCESS |
|---|---:|---:|---:|---:|---:|
| 1.1 | 8 | 0 | 0 | 0 | 0 |
| 1.2 | 2 | 0 | 0 | 0 | 0 |

**Theorem 1.1, lines 408–435.** Lean chooses $N,\nu,L,c,d_0$ before $n$. This enforces the claimed dependence on $s,\alpha$. For each $n$ it produces $F,\mathcal C,u$, a weak gradient $G$ and a Hölder constant. The gradient and Hölder constant are witnesses in the conclusion. One map satisfies all the assertions, including the equivalence for every finite real $q\ge1$. The upper endpoint is excluded. The gradient estimate is two-sided at every point with $0<r\le d_0$, including equality at the upper end. The power is applied to the distance of the first three coordinates to the Cantor set. The set is nonempty, compact, perfect, totally disconnected, contained in the open unit ball and contained in an affine line with nonzero direction. The Hölder estimate holds on the closed ball of radius two. The singular cylinder uses the open ball. The conclusion includes positive finite critical Hausdorff measure, dimension, smoothness off the cylinder and actual failure of differentiability at every point of the cylinder.

**Corollary 1.2, lines 437–444.** Each element of the set whose supremum is taken must equal the dimension for an actual local minimizer. The target dimension ranges over every positive integer. The ellipticity constants are existential within the set. There is no common upper bound on the target dimension or the ratio. The domain can be any open subset of the source space, matching line 443. The introductory convention on bounded domains at line 385 does not restrict this corollary. Even for a bounded-domain reading the upper bound applies and the lower examples are on balls. The extended-real supremum equals $n-2$ and $n-2$ is absent from the set. Realization is for the interval $(n-3,n-2)$ at fixed $n$, as in line 464.

## Meaning of project definitions

| Definition or group | Evidence and scope |
|---|---|
| Euclidean and GradientMatrix | Variational.lean 24–38. Finite real coordinate spaces with the $\ell^2$ norm. Each matrix entry is the corresponding component of the derivative on a standard basis vector. This is the Frobenius norm. |
| firstThree | Variational.lean 40–42. Coordinates zero, one and two, with the dimension witness ensuring that all are valid. |
| IsUniformlyConvexIntegrand | Variational.lean 44–50. Positivity and order of the constants, smoothness of every finite order, and both Hessian comparisons on every base point and vector. No normalization is required by the corollary. Theorem 1.1 supplies the two normalizations separately. |
| SmoothCompactlySupportedIn | WeakDerivative.lean 26–28. Smooth ambient tests whose compact closed support is contained in the domain. Extension by zero identifies these with the usual tests on open sets. |
| HasWeakFDerivOn | WeakDerivative.lean 38–43, 74–89. Local integrability of both map and gradient and integration by parts on every scalar test in every direction. Compact support justifies ambient integrals. Weak gradients are unique a.e. on open domains. |
| HasW1pGradient and MemW2p | WeakDerivative.lean 45–52. Integrability of the map and its derivative, followed by the same property for the derivative. The subsidiary operator norms define the same Sobolev spaces in finite dimensions. Exact numerical norm identities require separate treatment, supplied in EuclideanIterationNorms.lean. |
| HasW1pZeroGradient | WeakDerivative.lean 54–62. The map and its supplied weak derivative are simultaneously approximable by compactly supported smooth functions and their classical derivatives. |
| HasLocalW12Gradient | Variational.lean 68–73. Distributional differentiation with square integrability of map and gradient on every compact subset. |
| energy | Variational.lean 52–55. Integral of the actual integrand evaluated at the gradient matrix. On every tested domain the gradient is square integrable and the Hessian bound gives at most quadratic growth. The energy comparison therefore does not exploit the convention for a nonintegrable function. |
| IsLocalMinimizer | Variational.lean 77–85. Every relatively compact open subdomain, every zero-trace variation and its gradient, and the inequality against their sum. Line 390 has the same competitors. |
| IsUniqueDirichletMinimizer | Variational.lean 87–94. Global $W^{1,2}$ membership, minimality against every zero-trace variation and equality only when the variation vanishes a.e. This is uniqueness of the Sobolev class. |
| regularSet and singularSet | Variational.lean 100–112. Existence of a continuous representative of the weak gradient on an open neighborhood contained in the domain, then relative complement. Changing the gradient on a null set preserves these sets. |

## Regularity and limits

For every $n\ge2$ the all-radii result in PlanarRegularity.lean uses the filter of positive real radii tending to zero. The first alternative takes the lower limit of the averaged square Frobenius excess. The second takes the upper limit of the norm of the matrix average. The claimed result is equality of sets, including the converse for regular points. No dyadic condition or a priori gradient bound is an input.

RegularSmoothness.lean gives openness, nullity of the singular set and a representative agreeing with the minimizer a.e. on the entire domain, smooth on the regular locus. Its derivative agrees there a.e. with the supplied gradient. If the supplied function is continuous on that locus, it is itself smooth there. An arbitrary pointwise representative of a Sobolev class cannot be required to be smooth. Changing the zero function at a single point illustrates the obstruction.

For $n\ge3$ the positive dimension gap depends on $n,N,\nu,L$ alone. The higher exponent is chosen in $(2,n]$ before the integrand, domain and minimizer, so the extended nonnegative real convention does not truncate a negative right hand side. For $n=2$ the regularity theorem yields an empty singular set. Mathlib gives the empty set Hausdorff dimension zero. A negative numerical right hand side at $n=2$ would consequently require a different convention.

The analysis checks the original claims and named auxiliary results, with the qualifications in the report. It does not purport to formalize historical commentary, every theorem cited from other papers, or all identities mentioned in passing. In particular the introduction's general scalar regularity statement belongs to the literature review.
