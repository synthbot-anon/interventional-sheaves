import Lake
open Lake DSL

package «interventional-sheaves» where
  version := v!"1.0.0"
  keywords := #["category-theory", "sheaf-theory", "causal-inference", "automatic-differentiation"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "26144eba0d"

@[default_target]
lean_lib Interventional where
  globs := #[`Interventional]

-- Examples (separate from core theory)
lean_lib Examples where
  globs := #[`Examples]

-- Test suite (separate from main library)  
lean_lib Test where
  globs := #[`Test]

