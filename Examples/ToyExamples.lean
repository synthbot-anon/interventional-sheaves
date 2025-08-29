/-
  Interventional/Examples/ToyExamples.lean

  Concrete toy instances to run the three semantic theorems:
   • AD uniqueness
   • TRS confluence
   • Back/Front-door descent equivalence + colimit statement
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.Logic.Equiv.Basic

import Interventional.DoSite
import Interventional.FinalTheorems
import Interventional.UniverseWrappers0

open CategoryTheory Opposite

universe v
namespace Examples

/-- One-point type in `Type 0` for the site. -/
inductive One0 : Type
| star : One0

/-- One-point type in `Type v` for values. -/
inductive OneV : Type v
| pt : OneV

abbrev W : Type 0 := One0
@[simp] def oneV : OneV := OneV.pt

instance : Category W where
  Hom _ _ := Unit
  id _ := ()
  comp := by intro _ _ _ _ _; exact ()
  id_comp := by intro _ _ f; cases f; rfl
  comp_id := by intro _ _ f; cases f; rfl
  assoc := by intro _ _ _ _ f g h; (cases f; cases g; cases h; rfl)

noncomputable def Vtoy : W ⥤ Type v :=
{ obj := fun _ => OneV, map := fun _ x => x,
  map_id := by intro; funext x; rfl,
  map_comp := by intros; funext x; rfl }

noncomputable def Ftoy : Wᵒᵖ ⥤ Type v :=
{ obj := fun _ => OneV, map := fun _ x => x,
  map_id := by intro; funext x; rfl,
  map_comp := by intros; funext x; rfl }

noncomputable def oneVEquivProd : OneV ≃ (OneV × OneV) :=
{ toFun := fun _ => (oneV, oneV),
  invFun := fun _ => oneV,
  left_inv := by intro u; cases u; rfl,
  right_inv := by intro p; cases p with | mk a b => cases a; cases b; rfl }

noncomputable def Dtoy : Interventional.DoSystem W Vtoy :=
{ sum := fun _ _ => One0.star,
  inl := @fun {X Y} => (), inr := @fun {X Y} => (),
  empty := One0.star,
  clampObj := fun _ _ => One0.star,
  clampIncl := fun _ _ => (),
  -- arity: {U K W} (i : U ⟶ W) (k : K ⟶ W) → Prop
  separable := by intro _ _ _ _ _; exact True,
  clamp2Obj := fun _ _ _ _ => One0.star,
  clamp2Incl := fun _ _ _ _ => (),
  clamp2SymmIso := by intro _ _ _ _ _ _ _ _; exact Iso.refl _ }

noncomputable def IshToy :
  Interventional.InterventionalSheaf Vtoy Dtoy :=
{ F := Ftoy,
  boundary := fun _ _ => oneV,
  boundary_naturality := by intro _ _ _ x; cases x; rfl,
  i1_prod := by intro _ _; exact oneVEquivProd,
  i2sharp := by
    intro _ _ _ c
    refine
    { toFun := fun _ => ⟨oneV, by cases c; rfl⟩,
      invFun := fun y => y.1,
      left_inv := by intro u; cases u; rfl,
      right_inv := by
        intro y; cases y with | mk x hx => cases x; rfl } }

/- --------------- AD uniqueness (concrete run) ---------------- -/

/-- Since `W : Type 0`, `max 0 v = v` definitionally; cotangent lives in `Type v`. -/
noncomputable def CotToy : W ⥤ Type v :=
{ obj := fun _ => OneV,
  map := fun _ x => x,
  map_id := by intro; funext x; rfl,
  map_comp := by intros; funext x; rfl }

noncomputable instance instADStructureToy :
  Interventional.ADStructure (V:=Vtoy) (D:=Dtoy) :=
{ N_AD := IshToy,
  Cot  := CotToy,
  Γ    := OneV,
  admissible := fun _ => True,
  Γ_rev := oneV,
  Γ_rev_admissible := trivial,
  Γ_unique := by intro Γ₁ Γ₂ _ _; cases Γ₁; cases Γ₂; rfl }

open Interventional

theorem AD_uniqueness_toy
  (Γ : ADStructure.Γ (V:=Vtoy) (D:=Dtoy)) :
  ADStructure.admissible (V:=Vtoy) (D:=Dtoy) Γ →
  Γ = ADStructure.Γ_rev (V:=Vtoy) (D:=Dtoy) :=
by intro h; simpa using
  (Interventional.reverse_mode_unique (V:=Vtoy) (D:=Dtoy) Γ h)

/- --------------- TRS confluence (exercise the abstract theorems) --------------- -/

noncomputable instance instTRSStructureToy :
  Interventional.TRSStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
{ N_TRS := IshToy
, VK := True
, terminates := True
, locallyConfluent := True
, confluent := True
, vk_implies_lc := by intro _; trivial
, newman := by intros _ _; trivial }

attribute [instance] instTRSStructureToy

/-- Local confluence from VK: apply the abstract theorem via the Type-0 wrapper. -/
theorem TRS_lc_from_VK_toy
  (_ : ULift.{v} PUnit := ⟨⟨⟩⟩) :
  Interventional.TRSStructure.locallyConfluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
by
  -- Pin the wrappers' single universe level to the file-level `v`
  refine Interventional.vk_implies_local_confluence₀'.{v}
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) ?hVK
  · change True; trivial

/-- Confluence from termination + local confluence: apply the Type-0 wrapper. -/
theorem TRS_confluent_toy
  (_ : ULift.{v} PUnit := ⟨⟨⟩⟩) :
  Interventional.TRSStructure.confluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
by
  refine Interventional.termination_and_local_confluence_implies_confluence₀'.{v}
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) ?hTerm ?hLC
  · change True; trivial
  · change True; trivial

/- --------------- Back/Front-door descent (exercise the abstract theorems) ------ -/

noncomputable instance instCoverDescentToy :
  Interventional.CoverDescentStructure
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
{ identifiableFromPieces := True
, effectiveDescentOnCover := True
, descent_equiv := Iff.intro (fun _ => trivial) (fun _ => trivial)
, obs_cech_colimit := True
, obs_cech_colimit_proof := trivial }

attribute [instance] instCoverDescentToy

/-- The necessary & sufficient equivalence holds (Type-0 wrapper). -/
theorem back_front_door_equiv_toy
  (_ : ULift.{v} PUnit := ⟨⟨⟩⟩) :
  Interventional.CoverDescentStructure.identifiableFromPieces
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)
  ↔
  Interventional.CoverDescentStructure.effectiveDescentOnCover
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
by
  exact Interventional.descent_equiv₀'.{v}
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

/-- Čech–colimit identification holds (Type-0 wrapper). -/
theorem obs_cech_colimit_toy
  (_ : ULift.{v} PUnit := ⟨⟨⟩⟩) :
  Interventional.CoverDescentStructure.obs_cech_colimit
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
by
  exact Interventional.obs_colimit_over_cech₀'.{v}
    (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

end Examples
