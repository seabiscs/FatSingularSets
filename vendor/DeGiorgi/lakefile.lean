import Lake
open Lake DSL
package DeGiorgi where
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"
lean_lib DeGiorgi
