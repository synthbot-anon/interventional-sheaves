import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Iso

import Interventional.DoSite

noncomputable section
universe u v w
open CategoryTheory Opposite

namespace Interventional
variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ## Interventional sheaves (I1) + (I2♯) -/

structure InterventionalSheaf
    (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  F : 𝓦ᵒᵖ ⥤ Type v
  boundary : ∀ W : 𝓦, F.obj (op W) → V.obj W
  boundary_naturality :
    ∀ {U W : 𝓦} (u : U ⟶ W) (x : F.obj (op W)),
      V.map u (boundary U ((F.map u.op) x)) = boundary W x
  i1_prod : ∀ (W W' : 𝓦),
    (F.obj (op (D.sum W W')) ≃ (F.obj (op W) × F.obj (op W')))
  i2sharp : ∀ {U W : 𝓦} (i : U ⟶ W) (c : V.obj U),
    F.obj (op (D.clampObj i c)) ≃
      { x : F.obj (op W) // boundary U ((F.map i.op) x) = c }

end Interventional