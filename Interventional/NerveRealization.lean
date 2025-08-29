/-
  Interventional Sheaves (core) — Lean 4 + mathlib

  Site assumptions:
    • [Category 𝓦], [MonoidalCategory 𝓦], [SymmetricCategory 𝓦] (disjoint-union semantics)

  Packaging:
    • (I1) and the boundary split are **natural isomorphisms**.
    • (I2♯) with the inverse leg given by restriction along `j`.

  This file is independent of the coend/adjunction code (which lives in DensityAdjunction.lean).
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic  -- SymmetricCategory in this mathlib pin
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.EpiMono

import Interventional.FinalTheorems

open CategoryTheory
open Opposite
open scoped MonoidalCategory

universe u v w b

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ## Cuts and clamping -/

/-!
NOTE [VertexFull as a predicate class]
… (comment unchanged) …
-/
class VertexFull {𝓦 : Type u} [Category.{w} 𝓦] {U W : 𝓦} (i : U ⟶ W) : Prop

/-- A cut is a chosen mono `i : U ⟶ W` together with site-level vertex-fullness. -/
structure Cut (𝓦 : Type u) [Category.{w} 𝓦] where
  U : 𝓦
  W : 𝓦
  i : U ⟶ W
  mono_i : Mono i
  vertexFull_i : VertexFull i

-- Expose the witnesses as instances so they’re available via typeclass search.
instance instMonoCut {𝓦 : Type u} [Category.{w} 𝓦] (c : Cut 𝓦) : Mono c.i :=
  c.mono_i

instance instVertexFullCut {𝓦 : Type u} [Category.{w} 𝓦] (c : Cut 𝓦) : VertexFull c.i :=
  c.vertexFull_i

/-- Clamping data for a **presheaf** of boundary values `Vpsh : 𝓦ᵒᵖ ⥤ Type`. -/
class HasClamp (𝓦 : Type u) [Category.{w} 𝓦] (Vpsh : 𝓦ᵒᵖ ⥤ Type v) where
  /-- The clamped object `W[i↦c]`. -/
  ClampObj : (i : Cut 𝓦) → Vpsh.obj (op i.U) → 𝓦
  /-- The canonical map `j : W[i↦c] ⟶ W`. -/
  j        : (i : Cut 𝓦) → (c : Vpsh.obj (op i.U)) → ClampObj i c ⟶ i.W

/-- Helper to refer to the clamped object. -/
def clampObj {𝓦 : Type u} [Category.{w} 𝓦] {Vpsh : 𝓦ᵒᵖ ⥤ Type v} [HasClamp 𝓦 Vpsh]
  (i : Cut 𝓦) (c : Vpsh.obj (op i.U)) : 𝓦 :=
  (HasClamp.ClampObj (𝓦:=𝓦) (Vpsh:=Vpsh) i c)

/-- Fiber of a map at a point. -/
def fiber {α β : Sort _} (f : α → β) (b : β) : Sort _ := {a : α // f a = b}

/-! ## A lightweight covariant helper `(Vpsh⋆ B)` on `𝓦` (not the right adjoint) -/

def VpshStar {𝓦 : Type u} [Category.{w} 𝓦]
    (Vpsh : 𝓦ᵒᵖ ⥤ Type v) (B : Type b) : 𝓦 ⥤ Type (max v b) :=
{ obj := fun W => (Vpsh.obj (op W) → B),
  map := by
    intro W W' f h vW'
    exact h ((Vpsh.map f.op) vW'),
  map_id := by intro W; funext h v; simp,
  map_comp := by intro X Y Z f g; funext h v; simp }

/-! ## Genuine cotensor V^{!*} from a *covariant* boundary functor `V` -/

def Vcotensor (𝓦 : Type u) [Category.{w} 𝓦]
    (V : 𝓦 ⥤ Type v) : Type b ⥤ (𝓦ᵒᵖ ⥤ Type (max v b)) :=
{ obj := fun B =>
  { obj := fun Wop => (V.obj Wop.unop → B),
    map := by
      intro Wop Wop' f h vW'
      exact h (V.map f.unop vW'),
    map_id := by intro Wop; funext h v; simp,
    map_comp := by intro X Y Z f g; funext h v; simp },
  map := by
    intro B B' k
    refine { app := ?app, naturality := ?nat } ;
    · intro Wop h; exact fun x => k (h x)
    · intro Wop Wop' f; funext h x; rfl,
  map_id := by intro B; ext Wop h x; rfl,
  map_comp := by intro B B' B'' k₁ k₂; ext Wop h x; rfl }

@[simp] lemma Vcotensor_map_app_apply
    {𝓦 : Type u} [Category.{w} 𝓦] {V : 𝓦 ⥤ Type v}
    {B B' : Type b} (k : B → B') (Wop : 𝓦ᵒᵖ)
    (h : V.obj Wop.unop → B) (x : V.obj Wop.unop) :
    ((Vcotensor (𝓦:=𝓦) (V:=V)).map k).app Wop h x = k (h x) := rfl

/-! ### Level-pinned convenience for `ULift Bool` and its cotensor  -/
abbrev BoolAt {𝓦 : Type u} [Category.{w} 𝓦] (_ : 𝓦 ⥤ Type v) : Type v := ULift.{v} Bool

abbrev CotBool (𝓦 : Type u) [Category.{w} 𝓦] (V : 𝓦 ⥤ Type v) :
    (𝓦ᵒᵖ ⥤ Type v) :=
    (Vcotensor (𝓦:=𝓦) (V:=V)).obj (BoolAt V)


/-! ## Symmetric monoidal site helpers -/

variable {𝓦 : Type u} [Category.{w} 𝓦] [MonoidalCategory 𝓦] [SymmetricCategory 𝓦]

/-- `(W₁ᵒᵖ, W₂ᵒᵖ) ↦ (W₁ ⊗ W₂)ᵒᵖ`.

Uses the standard tensor-on-morphisms notation `⊗ₘ` (alias for `tensorHom`). -/
def TensorOnOpOp : (𝓦ᵒᵖ × 𝓦ᵒᵖ) ⥤ 𝓦ᵒᵖ :=
{ obj := fun X => op (X.1.unop ⊗ X.2.unop),
  map := by
    intro X Y f
    exact (f.1.unop ⊗ₘ f.2.unop).op,
  map_id := by
    intro X; cases X with
    | _ W1op W2op => simp,
  map_comp := by
    intro X Y Z f g
    simp }

/-- `FProd F (W₁ᵒᵖ, W₂ᵒᵖ) = F(W₁ᵒᵖ) × F(W₂ᵒᵖ)` as a functor. -/
def FProd (F : 𝓦ᵒᵖ ⥤ Type v) : (𝓦ᵒᵖ × 𝓦ᵒᵖ) ⥤ Type v :=
{ obj := fun X => F.obj X.1 × F.obj X.2,
  map := by
    intro X Y f ⟨x1, x2⟩
    exact ⟨F.map f.1 x1, F.map f.2 x2⟩,
  map_id := by intro X; funext p; (cases p; simp),
  map_comp := by intro X Y Z f g; funext p; (cases p; simp) }

/-- `VTensor Vpsh = TensorOnOpOp ⋙ Vpsh`. -/
def VTensor (Vpsh : 𝓦ᵒᵖ ⥤ Type v) : (𝓦ᵒᵖ × 𝓦ᵒᵖ) ⥤ Type v :=
  TensorOnOpOp (𝓦:=𝓦) ⋙ Vpsh

/-- `FTensor F = TensorOnOpOp ⋙ F`. -/
def FTensor (F : 𝓦ᵒᵖ ⥤ Type v) : (𝓦ᵒᵖ × 𝓦ᵒᵖ) ⥤ Type v :=
  TensorOnOpOp (𝓦:=𝓦) ⋙ F

/-! ### Two tiny `simp` helpers (object-level, purely definitional) -/
omit [SymmetricCategory 𝓦] in
@[simp] lemma VTensor_app (Vpsh : 𝓦ᵒᵖ ⥤ Type v) (W₁ W₂ : 𝓦) :
  (VTensor (𝓦:=𝓦) Vpsh).obj (op W₁, op W₂) = Vpsh.obj (op (W₁ ⊗ W₂)) := rfl

omit [SymmetricCategory 𝓦] in
@[simp] lemma FTensor_app (F : 𝓦ᵒᵖ ⥤ Type v) (W₁ W₂ : 𝓦) :
  (FTensor (𝓦:=𝓦) F).obj (op W₁, op W₂) = F.obj (op (W₁ ⊗ W₂)) := rfl

/-- `VProd Vpsh (W₁ᵒᵖ, W₂ᵒᵖ) = Vpsh(W₁ᵒᵖ) × Vpsh(W₂ᵒᵖ)`. -/
def VProd (Vpsh : 𝓦ᵒᵖ ⥤ Type v) : (𝓦ᵒᵖ × 𝓦ᵒᵖ) ⥤ Type v :=
{ obj := fun X => Vpsh.obj X.1 × Vpsh.obj X.2,
  map := by
    intro X Y f ⟨a,b⟩
    exact ⟨Vpsh.map f.1 a, Vpsh.map f.2 b⟩,
  map_id := by intro X; funext p; (cases p; simp),
  map_comp := by intro X Y Z f g; funext p; (cases p; simp) }

/-! ## Boundary product as a **natural isomorphism** -/

/-- The boundary splits over tensor as a **natural isomorphism**. -/
class HasVProd (Vpsh : 𝓦ᵒᵖ ⥤ Type v) : Type _ where
  prodIso : (VTensor (𝓦:=𝓦) Vpsh) ≅ (VProd (𝓦:=𝓦) Vpsh)

/-! ## Interventional presheaves (core version using `Vpsh : 𝓦ᵒᵖ ⥤ Type`) -/

structure PSheaf
    (Vpsh : 𝓦ᵒᵖ ⥤ Type v) [HasClamp 𝓦 Vpsh] [HasVProd (𝓦:=𝓦) Vpsh] where
  F     : 𝓦ᵒᵖ ⥤ Type v
  bdry  : F ⟶ Vpsh
  /-- (I1) tensor→product as a natural isomorphism. -/
  I1Iso : (FTensor (𝓦:=𝓦) F) ≅ (FProd (𝓦:=𝓦) F)
  /-- “∂ respects products”: the square commutes componentwise. -/
  I1_bdry :
    ∀ (W₁ W₂ : 𝓦) (x : F.obj (op (W₁ ⊗ W₂))),
      (((HasVProd.prodIso (𝓦:=𝓦) (Vpsh:=Vpsh)).app (op W₁, op W₂)).hom)
        ((bdry.app (op (W₁ ⊗ W₂))) x)
      =
      Prod.map (bdry.app (op W₁)) (bdry.app (op W₂))
        (((I1Iso.hom.app (op W₁, op W₂)) x))
  /-- (I2♯) clamping fiber law. -/
  I2sharp :
    ∀ (i : Cut 𝓦) (c : Vpsh.obj (op i.U)),
      F.obj (op (clampObj (𝓦:=𝓦) (Vpsh:=Vpsh) i c)) ≃
        fiber (fun (x : F.obj (op i.W)) =>
                 (bdry.app (op i.U)) ((F.map i.i.op) x))
              c
  /-- Faithfulness: the **inverse** of `I2sharp` is restriction along `j`. -/
  I2sharp_inv_uses_j :
    ∀ (i : Cut 𝓦) (c : Vpsh.obj (op i.U))
      (xh : fiber (fun (x : F.obj (op i.W)) =>
               (bdry.app (op i.U)) ((F.map i.i.op) x)) c),
      (I2sharp i c).invFun xh
        = (F.map (HasClamp.j (𝓦:=𝓦) (Vpsh:=Vpsh) i c).op) xh.1

/-- Minimal interface to register a nerve (SCM/TRS/AD) into the presheaf world. -/
structure NerveDataPsh
    (Vpsh : 𝓦ᵒᵖ ⥤ Type v) [HasClamp 𝓦 Vpsh] [HasVProd (𝓦:=𝓦) Vpsh] where
  F     : 𝓦ᵒᵖ ⥤ Type v
  bdry  : F ⟶ Vpsh
  I1Iso : (FTensor (𝓦:=𝓦) F) ≅ (FProd (𝓦:=𝓦) F)
  I1_bdry :
    ∀ (W₁ W₂ : 𝓦) (x : F.obj (op (W₁ ⊗ W₂))),
      (((HasVProd.prodIso (𝓦:=𝓦) (Vpsh:=Vpsh)).app (op W₁, op W₂)).hom)
        ((bdry.app (op (W₁ ⊗ W₂))) x)
      =
      Prod.map (bdry.app (op W₁)) (bdry.app (op W₂))
        (((I1Iso.hom.app (op W₁, op W₂)) x))
  I2sharp :
    ∀ (i : Cut 𝓦) (c : Vpsh.obj (op i.U)),
      F.obj (op (clampObj (𝓦:=𝓦) (Vpsh:=Vpsh) i c)) ≃
        fiber (fun (x : F.obj (op i.W)) =>
                 (bdry.app (op i.U)) ((F.map i.i.op) x))
              c
  I2sharp_inv_uses_j :
    ∀ (i : Cut 𝓦) (c : Vpsh.obj (op i.U))
      (xh : fiber (fun (x : F.obj (op i.W)) =>
               (bdry.app (op i.U)) ((F.map i.i.op) x)) c),
      (I2sharp i c).invFun xh
        = (F.map (HasClamp.j (𝓦:=𝓦) (Vpsh:=Vpsh) i c).op) xh.1

/-- Package a `NerveDataPsh` as a presheaf-level interventional structure. -/
def NerveDataPsh.toPSheaf
    {Vpsh : 𝓦ᵒᵖ ⥤ Type v} [HasClamp 𝓦 Vpsh] [HasVProd (𝓦:=𝓦) Vpsh]
    (N : NerveDataPsh (𝓦:=𝓦) (Vpsh:=Vpsh)) :
    PSheaf (𝓦:=𝓦) (Vpsh:=Vpsh) :=
{ F := N.F
, bdry := N.bdry
, I1Iso := N.I1Iso
, I1_bdry := N.I1_bdry
, I2sharp := N.I2sharp
, I2sharp_inv_uses_j := N.I2sharp_inv_uses_j }

end Interventional
