/-
  Interventional/Sites/OverV.lean

  A tiny “slice over V” wrapper. Objects are presheaves F with a hetero‑natural
  boundary into V (covariant), i.e. exactly the (F, boundary, boundary_naturality)
  triple you already use. Morphisms are natural maps commuting with boundary.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- Objects of the “slice” over V: a presheaf F with a hetero‑natural boundary into V. -/
structure OverVObj where
  F : 𝓦ᵒᵖ ⥤ Type v
  boundary : ∀ W : 𝓦, F.obj (op W) → V.obj W
  boundary_naturality :
    ∀ {U W : 𝓦} (u : U ⟶ W) (x : F.obj (op W)),
      V.map u (boundary U ((F.map u.op) x)) = boundary W x

namespace OverVObj
variable {V}

/-- A morphism in the slice: natural map that commutes with the boundary. -/
structure Hom (A B : OverVObj (𝓦:=_) (V:=V)) where
  η : A.F ⟶ B.F
  comm : ∀ W (x : A.F.obj (op W)),
    B.boundary W (η.app (op W) x) = A.boundary W x

@[simp] lemma Hom.comm_app {A B : OverVObj (𝓦:=_) (V:=V)}
    (h : Hom A B) {W} (x : A.F.obj (op W)) :
    B.boundary W (h.η.app (op W) x) = A.boundary W x := h.comm W x

/-- Identity morphism. -/
def id (A : OverVObj (𝓦:=_) (V:=V)) : Hom A A :=
{ η := 𝟙 A.F, comm := by intro W x; simp }

/-- Composition. -/
def comp {A B C : OverVObj (𝓦:=_) (V:=V)} (f : Hom A B) (g : Hom B C) : Hom A C :=
{ η := f.η ≫ g.η,
  comm := by
    intro W x
    -- goal: C.boundary W ((f.η ≫ g.η).app (op W) x) = A.boundary W x
    -- compute component of the composite on (op W)
    change
      C.boundary W (((g.η.app (op W)) ∘ (f.η.app (op W))) x) = A.boundary W x
    have h₁ :
      C.boundary W (g.η.app (op W) (f.η.app (op W) x))
        = B.boundary W (f.η.app (op W) x) := g.comm W ((f.η.app (op W)) x)
    have h₂ : B.boundary W (f.η.app (op W) x) = A.boundary W x := f.comm W x
    simp [h₁.trans h₂] }

end OverVObj

/-- Category structure on the tiny slice over V. -/
instance : Category (OverVObj (𝓦:=_) (V:=V)) where
  Hom A B := OverVObj.Hom (V:=V) A B
  id := OverVObj.id (V:=V)
  comp f g := OverVObj.comp (V:=V) f g
  id_comp := by intro A B f; cases f; rfl
  comp_id := by intro A B f; cases f; rfl
  assoc := by intro A B C D f g h; cases f; cases g; cases h; rfl

end Interventional
