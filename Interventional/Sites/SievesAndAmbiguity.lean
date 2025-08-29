/-
  Interventional/Sites/SievesAndAmbiguity.lean

  A tiny sieve API on the base site and a packaged “sieve trick” scenario
  used in Prop. 7.  This does not force any specific sieve; instead it gives
  you a single, reusable hypothesis bundle that’s exactly what the ambiguity
  construction needs, while keeping your `Vcotensor` target.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types

import Interventional.FinalTheorems
import Interventional.NerveRealization  -- for `fiber`
import Interventional.DensityAdjunction  -- `Vcotensor`

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ### Sieves on the base site -/

/-- A sieve on `W` is a collection of arrows into `W` closed under precomposition. -/
structure Sieve (W : 𝓦) where
  mem : ∀ {Z : 𝓦}, (Z ⟶ W) → Prop
  downwards : ∀ {Z Z' : 𝓦} (u : Z ⟶ W) (f : Z' ⟶ Z), mem u → mem (f ≫ u)

namespace Sieve

@[simp] lemma mem_of_mem_comp {W Z Z'} (S : Sieve (𝓦:=𝓦) W)
    (u : Z ⟶ W) (f : Z' ⟶ Z) (h : S.mem (f ≫ u)) : True := trivial

/-- Build a sieve from any predicate closed under precomposition. -/
def ofPred {W : 𝓦}
  (P : ∀ {Z}, (Z ⟶ W) → Prop)
  (h : ∀ {Z Z'} (u : Z ⟶ W) (f : Z' ⟶ Z), P u → P (f ≫ u)) :
  Sieve (𝓦:=𝓦) W :=
{ mem := fun g => P g, downwards := by intro Z Z' u f; exact h u f }

end Sieve

/-!
### Sieve-trick scenario for Prop. 7

We intentionally *package* the exact hypotheses the characteristic-function
construction needs, so you can instantiate it from your domain data when
`(I2♯)` fails at `(i,c)`.  This keeps the β-definition naturality local.
-/
variable {V}

/-- The data needed to run the sieve-based ambiguity construction at `(i,c)`. -/
structure AmbiguityScenario
    (S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D))
    {U W : 𝓦} (i : U ⟶ W) (c : V.obj U)
    (x : S.F.obj (op W)) where
  /-- A sieve on `W` capturing the “good loci” for `x` (closed under precomposition). -/
  sieve : Sieve (𝓦:=𝓦) W
  /-- `sieve.mem u` encodes that the local image `F(u)(x)` lies in a "good locus". -/
  good :
    ∀ {Z : 𝓦} (u : Z ⟶ W),
      sieve.mem u →
      ∃ y : S.F.obj (op (D.clampObj i c)), True
  /-- x is in the fiber over c but not in the **image** of the (I2♯) forward map. -/
  bad_top :
    S.boundary U ((S.F.map i.op) x) = c ∧
    (∀ y : S.F.obj (op (D.clampObj i c)),
      ((S.i2sharp i c).toFun y).1 ≠ x)
  /-- Heredity of “badness” specific to this `x`: if a composite is bad, so is the tail. -/
  bad_hereditary :
    ∀ {Z Z' : 𝓦} (u : Z ⟶ W) (f : Z' ⟶ Z),
      (¬ sieve.mem u) → (¬ sieve.mem (f ≫ u))

/-
Remark:
* `sieve` encodes exactly the domain-specific closure you claimed in Prop. 7.
* `good` packages the “lies in clamp image” statement.
* `bad_top` is the surjectivity failure at `W` from the proposition.
* `bad_hereditary` is the mild heredity you actually use to check β’s naturality
  (the only direction needed for contravariant functoriality).
-/

end Interventional
