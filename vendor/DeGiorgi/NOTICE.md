# Armstrong–Kempe DeGiorgi library

These files contain the transitive source dependencies of `DeGiorgi.SobolevPoincare`
from Scott Armstrong and Julia Kempe's DeGiorgi project, at commit
`4c1b3077d3782b24065184df4ba59501b2e56fc7`. The library is licensed under
Apache 2.0. See the accompanying license and citation metadata.

This copy has been modified to build with Lean and Mathlib 4.35.0 using the
Lean module system and the current Mathlib measurability and norm APIs.
The historical `lean-4.33-source.patch` records the previous compatibility
port. The endpoint patch extends
the unit-ball proof to exponent one and preserves the original public signatures. The project reuses the unit-ball
Sobolev Poincaré theorem and proves the bridges to its own Sobolev predicates
in `FatSingularSets/BallPoincare.lean`.

The present distribution also updates deprecated Lean names, removes redundant simplification arguments, uses local instance syntax for propositions, and marks unused proof argument names in the compatibility port. The formulas and mathematical hypotheses of the imported results are unchanged.
