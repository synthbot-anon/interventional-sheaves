/-
  Interventional/DoSite.lean
  Minimal "do-site" data for interventional sheaves.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Iso   -- for `≅`

open CategoryTheory

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- All “do-site” data, parameterized by the site `𝓦 : Type u` (with morphisms in `Sort w`)
    and a valuation functor `V : 𝓦 ⥤ Type v`.  The *order* `u` (site), then `v` (values), then `w`
    (morphism universe) is the one used by mathlib `Category.{w} (Type u)` conventions. -/
structure DoSystem (𝓦 : Type u) [Category.{w} 𝓦] (V : 𝓦 ⥤ Type v) : Type (max u v w) where
  sum        : 𝓦 → 𝓦 → 𝓦
  inl        : ∀ {X Y : 𝓦}, X ⟶ sum X Y
  inr        : ∀ {X Y : 𝓦}, Y ⟶ sum X Y
  empty      : 𝓦
  clampObj   : ∀ {U W : 𝓦}, (U ⟶ W) → (V.obj U) → 𝓦
  clampIncl  : ∀ {U W : 𝓦} (i : U ⟶ W) (c : V.obj U), clampObj i c ⟶ W
  separable  : ∀ {U K W : 𝓦} (_ : U ⟶ W) (_ : K ⟶ W), Prop
  clamp2Obj  : ∀ {U K W : 𝓦} (_ : U ⟶ W) (_ : K ⟶ W) (_ : V.obj U) (_ : V.obj K), 𝓦
  clamp2Incl : ∀ {U K W : 𝓦} (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K),
                 clamp2Obj i k c d ⟶ W
  clamp2SymmIso :
    ∀ {U K W : 𝓦} (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K),
      separable i k →
      (clamp2Obj i k c d ≅ clamp2Obj k i d c)

-- … rest of DoSite API
end Interventional
