import Lake
open Lake DSL

package «renewal-qec» where
  version := v!"1.0.0"
  description := "Lean 4 formalization of 'Temporal fault memory and the limits of local noise calibration in quantum error correction'"
  keywords := #["quantum-error-correction", "renewal-processes", "css-codes", "minimax-risk", "formalization"]
  license := "MIT"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib RenewalQEC where
  roots := #[`RenewalQEC]
