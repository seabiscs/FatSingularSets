# Section-by-section statement comparison

This review distinguishes the initial 170-module development from its extensions. The present release has 177 project modules, including the new proof of (4.15)₃. Original line references identify what was audited before making changes. The [current index](SourceMap.md) points to the declarations in this revised tree. Each section records the original comparison and the resolution or qualification of material differences. The expanded entry points are PrescribedRadius, PositiveEvenOrder, EuclideanIterationNorms, PaperIteration, ExtensionAndOscillation, WeakPowerNecessity and WarpBounds.

The terms SOURCE, STANDING, TYPING, RULED and EXCESS describe where a declaration's inputs come from. An excess input on an internal helper has to be proved by the public theorem that uses it. The [main statement review](PrincipalStatements.md) explains the counts.

### §§2–4 in the original GitHub archive

The historical baseline identifies the earlier manuscript. Both §1 statements and the numbered results have identical text in the current manuscript. The comparisons below concern the actual declarations in `FatSingularSets/*.lean`. Numbers after filenames are lines in that archive.

**Scope differences.** In §4 the manuscript fixes $R_* = \max(8,\|\chi'\|_\infty)$ and allows every $R\ge R_*$ (TeX 907–917, 1014). `CellCutoff:386–405` proves existence of a derivative upper bound $B$. `CellMap:47–66` and `InverseGaugeDerivative:79–109` use $\max(8,B)$ and export existence of a threshold at least 8. An upper bound for the supremum cannot justify every radius starting at the supremum. In particular `GaugeDiffeomorphism:20–30` exports a possibly larger threshold and `FarConeEstimate:26–37` even allows that threshold to depend on $\ell,\gamma$. The chosen large radii in the construction suffice for its uses of these lemmas. The original statements do not certify every radius in §4.

Remark 3.4 (TeX 901–903) has two readings. The angular obstruction in `ConeObstruction:15–26,67–92` proves the negative endpoint derivative and strictly negative unit secant, then eventual failure at fixed even order, with $\ell\ge3$. This covers the section's standing lower bound 8. If “an even integer” includes all tensor orders allowed in §2 (TeX 647), order 2 is missing. For example $\beta=0.51$ gives $0.06<0.2601$ there. The term containing $t^{\ell-3}$ then has zero coefficient and needs separate treatment. The positive derivative under the order condition is `ConeKernel:89`. The Sobolev equivalence in `ModelSobolev:282–291` is for $0<\gamma<1$, including the critical value, on all balls centered at zero. These balls exhaust the space. The assertion is independent of the order on this range. The standing positive degree of homogeneity is retained.

**Conventions.** Matrix gradients use the Euclidean norm of all entries (`Variational:25–37`, `ModelMap:233–245`, `CellNull:24–38,76–98`). Bounds on bare Fréchet derivatives use the operator norm, including $DH$ in Lemma 3.1 and $D\pi_i$ in Lemma 4.2. With the convention in TeX 554, summing over three orthonormal input directions costs at most $\sqrt3$. Enlarging the unspecified constant accordingly preserves its dependence. The factor 2 in the inverse warp estimate is expressly an operator norm bound (TeX 1025). Lean gives total functions for gauges and $V$ and restricts the relevant identities to the indicated punctured sets. No conclusion relies on prescribing a value of a punctured gauge at its center.

| Manuscript | Comparison with declarations |
|---|---|
| Lemma 2.1, 589–605 | `QuadraticPerturbation:87,138–162` uses the equivalent pointwise quadratic bound and twice the polarized bilinear form. Both inequalities in the chain, the size estimate, the subtraction case and $d=0$ are covered with the printed constants. |
| Definition 2.2 and Lemma 2.3, 614–634 | `FullNullLagrangian:239–253,326–338,379–394` proves equivalence of the skew-column and minor formulas and integrability plus vanishing of the first variation. `NullDirectSum:12–23` takes the sum on disjoint row blocks. Euclidean targets are in orthonormal coordinates. `WeakDerivative:27–52` and `Variational:69–73` give actual distributional derivatives, local square integrability on compact subsets for the map and global square integrability for the test. Vanishing almost everywhere off a compact subset of the open domain suffices. |
| Tensors and Lemma 2.4, 647–681 | `SymmetricTensors:24–74,92–125,182–194,335–360,406–431` uses actual arrays, permutation invariance, the sum of slot actions, the three identities for $J_i$, and the binomial dimension. It uses multisets for dimension. The polynomial correspondence and equality of individual slot operator norms in the explanatory text are not separate results (`238–251,318–333` give upper bounds). `HausdorffMeasure:23–28` gives the exact denominator $2^t c$ for all sets and measures satisfying the ball bound. Mathlib's `Measure/Hausdorff:536–552` uses unnormalized powers of diameters. |
| Lemmas 3.1–3.2 and Proposition 3.3, 692–767, 846–857 | `ConeComparison:123–162` selects the least admissible even order. `ModelOrderLimit:34` gives its divergence. `ModelMap:32–37,148–204,233–268,387–407,426,471` defines $g,H$, including both zeros, and proves gauge representation, nonnegative scaling, exact norm, smoothness and both bounds. `ModelHomogeneity:20` and `ModelSobolevBounds:106` give higher homogeneity and power bounds. `ConePairing:25–30,71–77`, `ConeKernel:26–30` and `ConeIdentity:212–221` give the cyclic form, half-polarization and exact unit kernel. Both secants are present. `ConeComparison:72–95` chooses the Lemma 3.1 constant internally, though the exported conjunction does not repeat its defining bounds. |
| Setup and Lemma 4.1, 918–1003 | `CellQuadratic:26–38,43–76,116–176,184–212,217–270` and `CellNull:166–195,323` give the actual Euclidean blocks, minors, identities, norm bounds and block estimates, uniform in $m$. `CantorMeasure:264` offsets Lean's zero-based index by one. `CellCutoff:27–45,48–100,112–129,172,208,244–247,796–819` fixes one admissible cutoff as allowed and gives all smoothness, plateaus, signs, speed, saturation and derivative bounds before quantifying over the scales and $m$. A nonnegative upper constant may be replaced by its maximum with one. |
| Lemma 4.2, 1040–1068 | `GaugeDiffeomorphism:20,64,98,122` has the punctured maps, two inverse laws, derivative estimate, both chain-rule regimes, exact punctured closed levels and radius, both unwarped identities, containment, disjointness and both alternatives for separation with $8/(1-2\gamma)$. The derivative and level helpers take injectivity of the warp as input. See the radius issue above. |
| Lemma 4.3, 1089–1161 | `CellMap:29–32,74–83,107–124,137–151,173,223,271` gives the two sums, background subtraction, smoothness and both identities including the endpoints. The outer helper takes $\|x\|\ge1$ and $(K\sqrt m)^{-1}\le1/2$, immediate under the standing bounds. The inner helper takes warp injectivity and $\widetilde T\ge1$. |
| Lemma 4.4, 1166–1192 | `NearComparison:27` and `FarComparison:23–28` use columns of the actual derivative. `ExteriorComparison:27` includes equality at $2R$. `FarConeEstimate:26–32` includes both endpoints $\rho\le T$ and the exact sum of inverse scales. `MarkerComparison:27–41`, `MarkerDerivative:186` and `MarkerLipschitz:181` cover zero, the derivative identity assuming warp injectivity, and the bound on arbitrary lists, including zero entries. The two constants can be combined by a maximum. |
| Lemma 4.5, 1270–1287 | `RotationDerivative:171–178` and `MarkerDerivative:225` give the actual two derivative formulas with warp injectivity. `RotationError:24–34,171–173,285–288` gives the signed radial factor, zero at the origin and both transition endpoints, and one uniform constant for both estimates on all vectors. The map in the original index pointed only to the last pair of estimates. |

These are comparisons of mathematical content. The separate helper theorems with additional inputs, the use of coordinates, and the changes of norm do not constitute a literal declaration-by-declaration match.

### Supplemental declarations for §§3–4

`PrescribedRadius:32–55` uses the actual supremum on the half-line, which equals the essential supremum by continuity. The first-derivative and inverse statements at lines 79–140 hold at the prescribed endpoint. Line 174 gives all of Lemma 3.1 with the Euclidean column norm on $DH$ and the two secants of Proposition 3.3 with the same $c_H$. Lines 220, 265 and 275 give the punctured diffeomorphism (including both norms for $D\pi_i$), chain rule and level formulas without assuming injectivity. The separation theorem at `GaugeDiffeomorphism:122` already needs no such input. Lines 288, 418 and 458 give the conclusions of Lemmas 4.3–4.5 for all the prescribed radii, with the constants in the last two lemmas chosen before $m,R,K,T,\varepsilon,\mu$. The 18 public theorems each returned only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. The order-two case in Remark 3.4 is addressed by `PositiveEvenOrder:18,54,61,88,109`.

**Equation (4.15)₃ in the revised manuscript.** [The simultaneous estimate](../FatSingularSets/WarpBounds.lean#L77) proves the four norm bounds using one absolute constant for the second derivative and the explicit $R_0/(2R)$ for the first. The proof at line 49 identifies the Euclidean column norm with the operator norm for the rank-one perturbation. For the second derivative it sums over all nine input pairs. The estimate holds for every permitted scale, including $R=R_0$. An independent [type check](../scripts/CheckStatements.lean) expands the three basis columns, the nine second derivative vectors and the cutoff supremum.

## Sections 5 and 6. Comparison and iteration

I checked the TeX statements at lines 1302–1848 against the Lean files in the original GitHub archive. Only Theorem 1.1 and Corollary 1.2 have entries in the baseline frozen manifest. Here I distinguish direct statements, conclusions obtained by combining proved statements, and differences between the exported types and the paper. All Lean line references in this section are relative to `FatSingularSets/`.

### Findings

* **Proposition 5.1 and Remark 5.2** (TeX 1302–1335, 1488–1490). `CellComparisonComplete.lean:15–27` chooses all nine constants before quantifying over every integer $m\ge 2$. The four clauses of `SingleCellComparison.lean:27–34` include independent shifts with the closed tolerance bound, the one-point inequality, the lower bound up through $|x|=4R$, and the global upper bound. The matrix in `NearComparison.lean:27–34` consists of the columns of the actual $DV$ and the scalar identity shifts. Its Euclidean norm is preserved by the rearrangement in `CellNull.lean:76–106`. The bound uses the maximum over all branches (`CellSize.lean:160–163`). The source of the uniformity in $m$ is `UniformCellBounds.lean:36–58`, including the freezing estimate supplied at `CellComparisonComplete.lean:22–27`. The remark concerns dependence on $\gamma$ alone. The export listed for the remark in the source map, `Construction.lean:24`, quantifies separately over $s,\alpha$ and is insufficient on its own. The preceding uniform comparison applied at $\ell(\gamma)$ supplies the dependence.

* **Parameter choices** (TeX 695–700, 910–917, 1014, 1347–1357, 1494–1526). The comparison export gives $R\ge8$ and injectivity. It omits the numerical guarantee $R\ge\max(8,\|\chi'\|_\infty)$. Internally `InverseGaugeDerivative.lean:79–99` chooses a maximum with a uniform derivative bound. `UniformCellBounds.lean:36–39,56–58` uses that radius via an existential whose conclusion forgets the derivative bound. `CellParameterChoice.lean:40–61` uses separate error constants for $R=K$ and makes the stated choice $\delta=\sigma_0\mu/8$. The equality for $\delta$ is also absent from the comparison export. `IterationParameterChoice.lean:21–26,47–65,99–109` selects the least $m$ for the separation, collar, marker and comparison conditions. Its marker threshold $1+\mu\eta_\infty/\delta$ equals the paper's $1+8\eta_\infty/\sigma_0$ under that equality. The downstream package retains the inequalities and drops minimality. Similarly, `ConeComparison.lean:123–151` defines and verifies the least even order, but `Construction.lean:55–59` takes an admissible order via `exists_modelOrder`. The resulting construction satisfies the estimates used later. The specific least-order and least-size conventions are not both certified for its exported witnesses.

* **Lemma 6.1** (TeX 1527–1548). `IterationSeries.lean:28–60,87–167` gives the word maps, closed-ball formula, disjointness and first-level inclusion. Applying $S_w$ to that inclusion gives the child containment. `GaugeIteration.lean:23–24,70–95` proves $\rho_\Lambda>4R$ and the full gauge identity, including $|y|=\rho_\Lambda$, and supplies avoidance of all centers. With `IterationScales.lean:23–42` these give the hypotheses of `CellCollar.lean:29–45` throughout the closed collar. The shorter interval used at `CellCollar.lean:258–265` suffices for gluing.

* **Lemma 6.2** (TeX 1557–1610). `CellCollar.lean:85–102,128–170,208–224` implements $U_0,U_1$, including the open replacement balls and the closed $2R$ support bound. `IterationSeries.lean:215–255,275–344,380–388` provides the sum over all $m^k$ words, smoothness, vanishing, the cell scaling and the two parts of the recursion. At 229–248 the summands' support is the nonzero set. Taking its closure inside the closed word balls at 87–90 gives the ordinary closed-support assertion. The original scaling exports `IterationSupremum.lean:63–71` and `IterationSeries.lean:610–619` have the exact factors and include $q=1$. They use the **operator norm** on the first and higher Fréchet derivatives. TeX 554 uses the Euclidean column norm. For example, on the identity in three dimensions the norms are $1$ and $\sqrt3$. Norm equivalence preserves convergence but does not establish an equality of norms. The underlying derivative rescaling at `IterationSeries.lean:353–377,435–451` holds for the entire multilinear map, which allows the Frobenius formulas to be proved separately.

* **Proposition 6.3** (TeX 1627–1648). `FullIteration.lean:340–362` gives all four parts for the same $U_k,U$. It gives uniform convergence on all of $\mathbb R^3$, continuity, the estimate with exponent $1-\alpha$ for every pair at distance at most one, strong local $W^{2,q}$ convergence for every real $1\le q<(3-s)/(1+\alpha)$, the affine copy on the open $4R$ ball and equality with $V$ off the union of closed $2R$ cells. The formal Hölder constant is nonnegative, so increasing it to $\max(1,C)$ gives the convention at TeX 548. The quantifiers in `FullIteration.lean:25–34` give two successive weak derivatives and all three strong norm limits on every compact set, including closed balls. See `WeakDerivative.lean:40–47` for the distributional tests and integrability. This implies the usual local statement, since each relatively compact open subset lies inside one of those balls. The derivative norms here induce the same finite-dimensional topology. The proof at 384–432 supplies the compact support, regularity, convergence and strict geometric-factor conditions of the generic theorem at 149–161. The full result is available separately. The subsequent construction uses individual estimates and identities.

* **Lemma 6.4** (TeX 1665–1701). `CantorMeasure.lean:344–346,371–373,410–418,522–527` and `CantorCoding.lean:26–31` identify the nested closed balls with the infinite sums, give compactness and both assertions for the pieces. `StoppingRegions.lean:27–36,205–225,249–252,319–342` gives the positive half-open segment, self-similarity, unique stopping triple including the empty word, and all three distance bounds. The index's Hausdorff measure entry is insufficient to identify these results.

* **Lemma 6.5** (TeX 1709–1732). `StoppingRegions.lean:622–635,847–864` and `CollarPromotion.lean:204–235,296–297` prove smoothness and the full formula for $DU$ with the correct normalized word shift, recursion and bound. The two size estimates are immediate combinations. For any stopping point, `IterationGradientGrowth.lean:78–90` gives $\rho(y)\le\Lambda$, so the upper estimate is $c^*\Lambda^{k+1}$. The one-cell lower bound at $|y|\le4R$ gives $\Lambda^k/c_*$, also for the empty word when its source satisfies this condition. The indexed derivative theorem does not itself state the size bounds. The downstream proofs at `IterationGradientGrowth.lean:166–179` and `CrossScaleComparison.lean:142–154` use the positive-level cases.

* **Propositions 6.6 and 6.7** (TeX 1746–1753, 1762–1769). `IterationGradientGrowth.lean:94–119` gives the two-sided pointwise bound on the exact strict distance range. Positive distance is equivalent to membership in the complement because the Cantor set is nonempty and compact. The conditional inputs at 101–109 are supplied by `Construction.lean:61–68,89–97` using $a=1/c_*$ and $b=c^*$. `CrossScaleComparison.lean:68–95` compares every pair in the complement with the same $8c_1$ denominator. Its four one-cell implications are premises of the helper. `IterationContact.lean:166–186` actually supplies them, including the version of the upper bound for any common gauge majorant. The single-cell package itself comes from `IterationParameterChoice.lean:99–109` and `Construction.lean:55–59`. There is no independent assumption of these estimates in the construction.

* **Lemma 6.8 and the target dimension** (TeX 1799–1848). `LiftedGradient.lean:29–88,143–156,259–305,341–348` uses the actual polynomial, gradient image, negative principal minors, and $N=m[\binom{\ell+2}{2}+3]+3$. The criterion at 125–132 gives a smooth parametrization on a neighborhood in $\mathbb R^3$, injective derivative, and continuous local readback covering nearby image points. At 181–215 the readback is the restriction of the explicit affine map $P\mapsto\mathfrak L(P)-x$ and is a two-sided inverse in these coordinates. This proves an embedded three-dimensional graph. The chart statement for the actual image is at 459–479. The closedness and secant lemma at 384–398 is conditional. `IterationContact.lean:81–100,119–129,166–186` proves or supplies all its inputs, with $\eta=1/(8c_1)$. The later extension call may increase the denominator to $\max(8c_1,\ell)$, after proving the claimed secant bound.

### Inputs of the two principal declarations

Each row names one variable or hypothesis of the declarations before the conclusions. STANDING records the fixed objects and ranges of the relevant section. EXCESS marks an input obtained by a proof rather than stipulated numerically in the manuscript. These are discharged for the actual iteration. Counting them separately avoids treating the isolated helper as a self-contained source declaration.

| Declaration | Binder | Classification | TeX lines or derivation |
|---|---|---|---|
| 5.1 | $\ell$ | STANDING | 697–700 |
| 5.1 | $8\le\ell$ | STANDING | 700 |
| 5.1 | $\ell$ even | STANDING | 697 |
| 5.1 | $\gamma$ | STANDING | 692–695 |
| 5.1 | $0<\gamma$ | STANDING | 695 |
| 5.1 | $\gamma<1/2$ | STANDING | 695 |
| 5.1 | $1\le(1-2\gamma)\ell$ | STANDING | 700 |
| 6.3 | $\ell$ | STANDING | 1499 |
| 6.3 | $m$ | STANDING | 1510–1521 |
| 6.3 | $s$ | STANDING | 1494 |
| 6.3 | $\alpha$ | STANDING | 1494 |
| 6.3 | $R$ | STANDING | 1499 |
| 6.3 | $K$ | STANDING | 1499 |
| 6.3 | $T$ | STANDING | 1499 |
| 6.3 | $\varepsilon$ | STANDING | 1499 |
| 6.3 | $\mu$ | STANDING | 1499 |
| 6.3 | $0<s$ | STANDING | 1494 |
| 6.3 | $0<\alpha$ | STANDING | 1494 |
| 6.3 | $\alpha<(1-s)/2$ | STANDING | 1494 |
| 6.3 | $2\le m$ | STANDING | 1510 |
| 6.3 | $8\le R$ | STANDING | 910, 1014 |
| 6.3 | $8\le K$ | STANDING | 910 |
| 6.3 | $1/2\le T$ | STANDING | weaker than $T\ge4$ at 910 |
| 6.3 | $0<\varepsilon$ | STANDING | 910 |
| 6.3 | $1\le T_\varepsilon$ | EXCESS | `CellCutoff.lean:100–103`, `Construction.lean:62–65` |
| 6.3 | injectivity of every $\Phi_i$ | EXCESS | TeX 1025, `CellComparisonComplete.lean:20–21`, `IterationParameterChoice.lean:100` |
| 6.3 | separation inequality | STANDING | 1515 |
| 6.3 | collar inequality | STANDING | 1517 |

Totals in order SOURCE / STANDING / TYPING / RULED / EXCESS are $0/7/0/0/0$ for the uniform comparison and $0/19/0/0/2$ for the conditional full iteration declaration. The numerical upper endpoints and additional inequalities missing from the hypotheses of the latter only increase its scope. The constants for the paper are obtained by fixing all choices before applying it.

## Revised interfaces for Sections 5 and 6

The original conditional statement CellMap.full_cellIteration in FullIteration.lean remains useful for arbitrary fixed parameters. Its arguments include injectivity of the warps and a lower bound for the transition scale. The statement directed at readers of the paper is now exists_full_cellIteration in PaperIteration.lean. Its complete inputs are as follows.

| Input | Class | TeX |
|---|---|---|
| $s$ | SOURCE | 409–412, 1494 |
| $\alpha$ | SOURCE | 409–412, 1494 |
| $0<s$ | SOURCE | 412 |
| $s<1$ | SOURCE | 412 |
| $0<\alpha$ | SOURCE | 412 |
| $\alpha<(1-s)/2$ | SOURCE | 412 |

There are six source inputs and zero other inputs. In particular there is no requirement that the caller supply a minimizer, an admissible cell, a transition bound, a sequence with a known limit, a weak derivative of the limit or injectivity of a warp.

* **Proposition 5.1.** CellComparisonComplete.lean now chooses a radius at least the maximum of eight and the supremum of the absolute derivative of the cutoff on the nonnegative half-line. This is the essential supremum because the derivative is continuous. The stronger auxiliary result with an arbitrary lower radius retains the equality of $K$ and $R$ and the formulas for $\mu,\epsilon,\delta$. The single-cell witnesses precede the quantifier over every $m\ge2$.
* **Least choices.** PaperIteration.lean obtains the least admissible even order, the uniform parameters and then the least $m$ satisfying the actual inequalities at lines 1515–1518. The proof uses $\delta=\sigma_0\mu/8$ to convert the marker threshold exactly. Construction.lean also selects the least tensor order. The proof may increase $R$ to dominate auxiliary error estimates. This changes an intermediate choice in the proof, with the same allowed parameter dependence in the statements.
* **Lemma 6.2.** EuclideanIterationNorms.lean evaluates each iterated derivative on all ordered tuples of standard basis vectors and uses their joint Euclidean norm. For orders zero, one and two these are the value, the matrix of first derivatives and the full array of second derivatives. The proof gives the exact $L^\infty$ identities and finite-exponent equalities, including $q=1$. The old operator-norm estimates alone would not have justified the numerical equalities.
* **Proposition 6.3.** For the same parameters and profiles as the norm identities, the theorem gives uniform convergence on the entire space, continuity, the Hölder bound for all pairs at distance at most one with a constant at least one, strong local second-order Sobolev convergence for each $1\le q<(3-s)/(1+\alpha)$, the copy relation for $|y|<4R$, and exact agreement outside the indicated closed cells. The definition of strong local convergence in FullIteration.lean 25–34 tests every compact set, including closed balls whose interiors exhaust the space. On the interiors uniqueness identifies the successive weak derivatives, and the three error norms converge to zero. Equivalent norms on these finite-dimensional derivative spaces give the same convergence.
* **Pointwise sharpness.** This same theorem gives a nonzero second difference at the three printed points and the oscillation lower bound on $B_{4R\lambda^k}(x_0)$ for every Cantor point and every $k\ge1$. JointSharpness.lean gives the pointwise optimal exponent for the actual minimizers of Theorem 1.1.

The additional [iteration check](../scripts/CheckIteration.lean) proves directly that the image of the closed $4R$ ball for an appended letter lies in the parent image of the open unit ball. It bounds the closed supports of the correction terms and proves their pairwise disjointness. It also proves the two size estimates at every stopping word, retaining the condition $\lVert y\rVert\le4R$ for the lower estimate. All three conclusions apply to one set of parameters obtained from exists_full_cellIteration. The application supplies the cell bounds, the transition estimate and warp injectivity.

The Section 6 theorem and the theorem constructing the final minimizers are distinct existential results. No identity between arbitrary choices of their existential witnesses is asserted. Each theorem proves its own conclusions simultaneously. The theorem on final minimizers uses the construction and the estimates on its profiles directly.

## Theorem 1.1 and §§7–8

The following comparisons start with the original archive. The numbered statements match the current manuscript. Lean paths are relative to `FatSingularSets/`. The revised manuscript is `dkm_hex (1).tex`, SHA-256 `82a5790e7b38ce359b5abff9949687adf7854f7c460a31ff02062b0bdb3b3fca`.

### Theorem 1.1

**All conclusions and parameter dependencies are present.** At `Frozen/Theorem11.lean:13–36` the real parameters and their four strict inequalities come first. The same positive integer $N$ and constants $\nu,L,c,d_0$ work for every integer $n\ge3$. The theorem then chooses $F,C,u$, a weak gradient $G$ and a finite Hölder constant. The manuscript specifies uniformity in $n$ for the numerical parameters. The construction in fact fixes $C$ and the underlying three-dimensional map before introducing $n$ at `AllDimensionsConstruction.lean:64–81,163–168`. The dimension is exactly $m[\binom{\ell+2}{2}+3]+3$ in the proof, as at TeX 1845–1849.

* `Variational.lean:24–55` uses Euclidean coordinates, the Frobenius norm and the first three source coordinates. The lifted integrand uses the corresponding three columns. Smoothness is of all finite orders. Both Hessian inequalities hold everywhere in all directions. The normalizations $F(0)=0$ and $DF(0)=0$ are explicit. Adding the half squared norm of the remaining columns and subtracting the tangent plane at zero gives TeX 2012, including $n=3$ (`LiftIntegrand.lean:22–46`, `LocalStationarity.lean:278–296`).
* `WeakDerivative.lean:27–28,40–62,86–89,141–147` tests all directions against smooth compactly supported scalar functions, requires local integrability, and takes two successive weak derivatives with all required $L^q$ bounds. The zero-trace space requires simultaneous approximation of the function and gradient. `Variational.lean:88–94` includes $W^{1,2}$ and quantifies over every such variation, with uniqueness up to equality almost everywhere. Integrability of both energies, stationarity and the coercive gap are supplied in `ProjectedContact.lean:87–119,145–189`, `NullStationarity.lean:87`, `EnergyGap.lean:139–170` and `DirichletMinimality.lean:34–69`. In particular the integral convention for nonintegrable functions creates no loophole.
* `Variational.lean:102–112,123–137` uses a continuous representative of the weak gradient on a neighborhood, invariant under a.e. changes. The singular set equals exactly the cylinder intersected with the open ball. All four Cantor properties, containment in a line and $B_1$, positivity and finiteness of the critical Hausdorff measure, dimension, smoothness away from the cylinder and pointwise nondifferentiability on it are explicit. Hölder continuity is on the **closed** ball. The pointwise power bounds use the classical derivative on the full window $0<d\le d_0$. There $u$ is smooth, so Lean’s convention for a derivative at a nondifferentiability point is irrelevant. See `AllDimensionsConstruction.lean:178–234`.
* The equivalence quantifies over all finite real $q\ge1$ for the same map. `AllDimensionsConstruction.lean:196–209,255–258,292–299` provides sufficiency, the actual weak gradient at $q=2$, and the compact null subset of positive critical measure. `Frozen/Theorem11.lean:38–69` supplies these data and the other hypotheses of the matrix necessity lemma. Neither an unproved Poincaré inequality nor a lower mass estimate appears among the inputs.

### Proposition 7.1

`SmoothContactExtension.lean:19–20,59–115` covers arbitrary finite-dimensional real inner-product spaces, quadratic forms and nonempty closed smooth embedded sets, including unbounded sets. It even allows $a>0$. The local parametrization in `ContactChart.lean:260–266` requires smoothness near zero, inclusion in the set there, an injective differential, and a continuous relative inverse at the center. A smooth embedded chart at TeX 1927 supplies these by extending the coordinate maps arbitrarily away from their chart neighborhoods. No global parametrization or uniform chart radius is required.

The quadratic operator represents twice the polarized form, hence its norm is $2\|Q\|$ by TeX 566–573, 1872. Lean proves the upper bound at lines 80–90 and the reverse inequality follows by evaluating on a unit vector. The displayed constants depend only on this norm and $a$, with exactly TeX 1877, 1895, 1976 and 2003. Both values and first derivatives agree **on all of** $K$, and both Hessian bounds are global.

**Literal interface difference.** Lean explicitly takes a Borel structure and an additive Haar measure. These are always available on a Euclidean space. The measure is a proof input to smoothing and absent from the conclusion. `IterationContact.lean:100–133` supplies the Borel structure, basis Haar measure, closedness, nonemptiness, charts and secant bound for the actual gradient image. Thus the abstract export has extra measure arguments under a strict binder count, with no restriction of the mathematical class. In this application the denominator can be enlarged to $\max\{\eta^{-1},\ell\}$ at lines 123–129, whereas TeX 2009 chooses $8c_1$. This gives valid uniform ellipticity constants.

### Lemma 8.2 and Proposition 8.3

The shared theorem counter at TeX 66–72 counts the unlabeled remark at 2090 as Remark 8.1. The revised comments use this numbering. The manuscript labels are `l.16` at 2094 and `p.7` at 2124.

The centers, scale and nested closed balls in `CantorMeasure.lean:264–265,344–346` and `IterationScales.lean:23–24` are exactly TeX 965, 1503 and 1668, with branch indices shifted by one. `CantorMeasure.lean:469–483` gives a probability measure supported on that set and the precise bound $\lambda^{-s}\rho^s$ at all centers and all positive radii. Its auxiliary exponent is the standing construction parameter, used for the scale identity at lines 331–334.

`CantorNecessity.lean:18–30,31–64` covers the manuscript’s constructed Cantor set, any target dimension, $C^1$ off the cylinder and the two precise pointwise bounds. The displayed $\alpha>0$ is **arbitrary**. The different exponent $(1-s)/4$ at lines 33–35 is used solely to obtain geometry and imposes no upper bound on the tested exponent. The conditions on $m,R,\lambda$ are standing choices from TeX 912, 1500–1515. The proof uses only the first separation condition, so it covers additional choices as well.

`BallPoincare.lean:259–276,299–339,366–385` obtains Poincaré from the actual weak derivatives and identifies the Frobenius gradient a.e. `LowerBallIntegral.lean:410–465` applies the displaced-ball estimate. `SharpExponent.lean:58–71,100–112,118–142` rules out **equality** by proving $n-3+s<n-q(1+\alpha)$ on a compact null set of positive critical measure. The result includes $q=1$ and explicitly gives $s+2\alpha<1$ for $q=2$.

### Sharpness and scope

* TeX 449. `WeakDifferentiability.lean:373–391` proves local $W^{2,2}$ regularity of minimizers. `SharpnessRemarks.lean:21–24,76–83` gives the threshold arithmetic and decay of admissible exponents. The original archive’s `cantor_power_necessity` retains Proposition 8.3’s $C^1$ assumption. The broader reading of “no $W^{2,2}$-map” with a.e. bounds on a weak gradient alone needs a separate argument. The local regularity result also does not by itself give global $W^{2,2}$ up to the boundary.
* TeX 451. `JointSharpness.lean:16–45,67–84` gives divergence of the average distance of the weak gradient from **every fixed matrix** at every singular point, for the same witnesses as all the conclusions of Theorem 1.1. `SharpnessRemarks.lean:28–33,38–72` gives the stronger strict restriction $q<3-s$ from the exact threshold and existence for every $2<q<3-s$ and every indicated positive $\alpha$. The proof bypasses the general measure-theoretic statement about non-Lebesgue points.
* TeX 453. `AllDimensionsConstruction.lean:147–165`, `JointSharpness.lean:18–20` and `SharpnessRemarks.lean:88–102` force both **chosen** bounds $N,L/\nu$ to exceed or equal $1/(1-s)$. This says nothing about optimal ellipticity constants. `UniformRatio.lean:49–57,76–86` proves that any family approaching the limiting dimension eventually exceeds every pair of simultaneous upper bounds. The exceeding quantity may vary along the family.
* TeX 2090–2092. The pointwise optimal exponent at **every** singular point is proved in `IterationNonDifferentiability.lean:158–175,249–304` and transferred in `AllDimensionsConstruction.lean:235–254`, `JointSharpness.lean:41–42`. The quantitative oscillation inequality in the second sentence is not exported in its exact form. The argument at `IterationNonDifferentiability.lean:95–122` uses distances at most $8R\lambda^k$ for a word of length $k$, whereas TeX 2091 states a lower bound in $B_{4R\lambda^k}$. This distinction affects the explicit ancillary bound only.

### Additional proofs in the revised distribution

The following three improvements were added separately after the review above.

* `ExtensionAndOscillation.lean:22–40` gives Proposition 7.1 with the manuscript’s $a\ge1$. The theorem takes no Borel or Haar data. It installs the Borel structure and chooses a basis Haar measure internally.
* `WeakPowerNecessity.lean:23–83,90–127` gives the stronger reading of TeX 449. For the constructed Cantor cylinder, any $w\in W^{2,q}(\mathcal B_2)$, any weak gradient representative and the two bounds **almost everywhere**, the strict threshold and its $q=2$ consequence hold without classical regularity. Clamping the gradient norm to the given interval within the distance window preserves its a.e. class. The Poincaré comparison for the matrix field transfers to this scalar representative. The domain in the statement is the whole open ball.
* `ExtensionAndOscillation.lean:85–106,203–259` proves that the displayed second difference $b$ is nonzero and for each $x\in C$ and integer $k\ge1$ there is $y\in B_{4R\lambda^k}(x)$ with $|U(y)-U(x)|\ge\lambda^{k(1-\alpha)}|b|/4$. The cylinder radius bound places all three test points strictly inside the indicated open ball. A separate Lean application to `exists_cantor_contact_construction` verified that the choices of the manuscript provide all the inputs, including injectivity of the warps, separation and the collar inequality.

Both added modules compiled using Lean 4.35.0. The axiom checks for all four new public declarations returned only `propext`, `Classical.choice` and `Quot.sound`.

### Binder inventory for the original archive

The table counts outer mathematical inputs, including implicit parameters and instances. The numerical and geometric witnesses of Theorem 1.1, the gradient, the Hölder constant and all consequent tests belong to its conclusion. The chart and Sobolev predicates are expanded above. EXCESS here records explicit proof data absent from the source hypotheses even when canonically available.

| Result | Lean input | Classification | TeX lines |
|---|---|---|---|
| 1.1 | s | SOURCE | 409–412 |
| 1.1 | α | SOURCE | 409–412 |
| 1.1 | 0 < s | SOURCE | 409–412 |
| 1.1 | s < 1 | SOURCE | 409–412 |
| 1.1 | 0 < α | SOURCE | 409–412 |
| 1.1 | α < (1−s)/2 | SOURCE | 409–412 |
| 1.1 | n | SOURCE | 409–412 |
| 1.1 | 3 ≤ n | SOURCE | 409–412 |
| 7.1 | V | SOURCE | 1855 |
| 7.1 | NormedAddCommGroup | TYPING | 1855 |
| 7.1 | InnerProductSpace | TYPING | 1855 |
| 7.1 | FiniteDimensional | SOURCE | 1855 |
| 7.1 | MeasurableSpace | TYPING | 1855 and 1990 |
| 7.1 | BorelSpace | TYPING | 1855 and 1990 |
| 7.1 | μ | EXCESS | 1990 proof only |
| 7.1 | IsAddHaarMeasure μ | EXCESS | 1990 proof only |
| 7.1 | P | SOURCE | 1855–1860 |
| 7.1 | a | SOURCE | 1855–1860 |
| 7.1 | 0 < a (weaker) | SOURCE | 1855–1860 |
| 7.1 | K | SOURCE | 1855–1860 |
| 7.1 | IsClosed K | SOURCE | 1855–1860 |
| 7.1 | K.Nonempty | SOURCE | 1855–1860 |
| 7.1 | local smooth charts | SOURCE | 1855 and 1927 |
| 7.1 | all secant inequalities | SOURCE | 1855–1860 |
| 8.2 | V (specialize to ℝ³) | STANDING | 436 and 2095 |
| 8.2 | NormedAddCommGroup | TYPING | 436 and 2095 |
| 8.2 | NormedSpace | TYPING | 436 and 2095 |
| 8.2 | CompleteSpace | TYPING | 436 and 2095 |
| 8.2 | m | STANDING | 1500 |
| 8.2 | MeasurableSpace | TYPING | 2095 |
| 8.2 | BorelSpace | TYPING | 2095 |
| 8.2 | e (specialize to e₃) | STANDING | 965 |
| 8.2 | unit norm | STANDING | 965 |
| 8.2 | s | STANDING | 1494–1500 and 2008 |
| 8.2 | α | STANDING | 1494–1500 and 2008 |
| 8.2 | R | STANDING | 1494–1500 and 2008 |
| 8.2 | 0 < s | STANDING | 1494–1500 and 2008 |
| 8.2 | α < (1−s)/2 | STANDING | 1494–1500 and 2008 |
| 8.2 | 2 ≤ m | STANDING | 1494–1500 and 2008 |
| 8.2 | 8 ≤ R | STANDING | 912 and 1515 |
| 8.2 | separation | STANDING | 912 and 1515 |
| 8.3 | n | STANDING | 409 and 2008 |
| 8.3 | k (even k = 0 allowed) | SOURCE | 2125 |
| 8.3 | m | STANDING | 409–412 and 1494–1500 |
| 8.3 | 3 ≤ n | STANDING | 409–412 and 1494–1500 |
| 8.3 | s | STANDING | 409–412 and 1494–1500 |
| 8.3 | R | STANDING | 409–412 and 1494–1500 |
| 8.3 | 0 < s | STANDING | 409–412 and 1494–1500 |
| 8.3 | s < 1 | STANDING | 409–412 and 1494–1500 |
| 8.3 | 2 ≤ m | STANDING | 409–412 and 1494–1500 |
| 8.3 | 8 ≤ R | STANDING | 912 and 1515 |
| 8.3 | separation | STANDING | 912 and 1515 |
| 8.3 | w | SOURCE | 2125–2130 |
| 8.3 | α | SOURCE | 2125–2130 |
| 8.3 | c | SOURCE | 2125–2130 |
| 8.3 | d₀ | SOURCE | 2125–2130 |
| 8.3 | q | SOURCE | 2125–2130 |
| 8.3 | 0 < α | SOURCE | 2125–2130 |
| 8.3 | 1 ≤ c | SOURCE | 2125–2130 |
| 8.3 | 0 < d₀ | SOURCE | 2125–2130 |
| 8.3 | d₀ < 1 | SOURCE | 2125–2130 |
| 8.3 | 1 ≤ q | SOURCE | 2125–2130 |
| 8.3 | $W^{2,q}$ membership | SOURCE | 2125–2130 |
| 8.3 | C¹ off cylinder | SOURCE | 2125–2130 |
| 8.3 | two pointwise bounds | SOURCE | 2125–2130 |

| Result | SOURCE | STANDING | TYPING | RULED | EXCESS |
|---|---:|---:|---:|---:|---:|
| 1.1 | 8 | 0 | 0 | 0 | 0 |
| 7.1 original | 10 | 0 | 4 | 0 | 2 |
| 7.1 revised | 10 | 0 | 2 | 0 | 0 |
| 8.2 | 0 | 12 | 5 | 0 | 0 |
| 8.3 | 14 | 10 | 0 | 0 | 0 |
