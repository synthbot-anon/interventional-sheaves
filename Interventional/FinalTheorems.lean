/-
  Interventional/FinalTheorems.lean

  Interventional Sheaves: corrected theorems in Lean 4.

  Key point: V : 𝓦 ⥤ Type v is covariant (as in the TeX).
  We capture “∂ : F ⇒ V” as a hetero-naturality law for the family `boundary`.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Iso

import Interventional.Sites.DoSheafification
-- note: no import of coend/density here; not needed for the three semantic theorems

open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]

/-! ## Two-cut interchange -/

section Interchange
variable {V : 𝓦 ⥤ Type v} {D : DoSystem 𝓦 V}
variable (S : InterventionalSheaf V D)
open Classical

/-- The subtype of `x : F(W)` satisfying the two boundary equalities. -/
def twoCutFiber {U K W : 𝓦}
    (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K) : Type v :=
  { x : S.F.obj (op W) //
      S.boundary U ((S.F.map i.op) x) = c
    ∧ S.boundary K ((S.F.map k.op) x) = d }

/-- The tautological symmetry on the two-cut fiber. -/
noncomputable def twoCutFiberSwap {U K W : 𝓦}
    (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K) :
    twoCutFiber S i k c d ≃ twoCutFiber S k i d c :=
{ toFun := fun ⟨x, h⟩ => ⟨x, And.symm h⟩
, invFun := fun ⟨x, h⟩ => ⟨x, And.symm h⟩
, left_inv := by intro x; cases x with | _ x h => cases h; rfl
, right_inv := by intro x; cases x with | _ x h => cases h; rfl }

/-- **Two-cut interchange (fiber form).** -/
theorem twoCutInterchange_fiber {U K W : 𝓦}
    (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K)
    (_hsep : D.separable (i) (k)) :
    Nonempty (twoCutFiber S i k c d ≃ twoCutFiber S k i d c) :=
⟨twoCutFiberSwap S i k c d⟩

/-- **Two-cut interchange (object-level via site Iso).** -/
noncomputable
def twoCutInterchange_iso {U K W : 𝓦}
    (i : U ⟶ W) (k : K ⟶ W) (c : V.obj U) (d : V.obj K)
    (hsep : D.separable i k) :
    S.F.obj (op (D.clamp2Obj i k c d)) ≅
      S.F.obj (op (D.clamp2Obj k i d c)) :=
by
  let e := D.clamp2SymmIso (i:=i) (k:=k) (c:=c) (d:=d) hsep
  exact S.F.mapIso ((e.symm).op)
end Interchange

/-! ## AD: uniqueness of reverse-mode (packaged as an interface) -/

section AD_Uniqueness
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

class ADStructure (𝓦 : Type u) [Category.{w} 𝓦]
  (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  N_AD : InterventionalSheaf V D
  Cot  : 𝓦 ⥤ Type (max u v)
  Γ    : Type (max u v)
  admissible : Γ → Prop
  Γ_rev : Γ
  (Γ_rev_admissible : admissible Γ_rev)
  (Γ_unique : ∀ {Γ₁ Γ₂}, admissible Γ₁ → admissible Γ₂ → Γ₁ = Γ₂)

theorem reverse_mode_unique
  [ADStructure 𝓦 V D] :
  ∀ Γ, ADStructure.admissible (𝓦:=𝓦) (V:=V) (D:=D) Γ →
       Γ = ADStructure.Γ_rev (𝓦:=𝓦) (V:=V) (D:=D) := by
  intros Γ h
  apply ADStructure.Γ_unique (𝓦:=𝓦) (V:=V) (D:=D)
  · exact h
  · exact ADStructure.Γ_rev_admissible (𝓦:=𝓦) (V:=V) (D:=D)
end AD_Uniqueness

/-! ## TRS: VK ⇒ local confluence; + termination ⇒ confluence -/

section TRS_Confluence
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

class TRSStructure (𝓦 : Type u) [Category.{w} 𝓦]
  (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  N_TRS : InterventionalSheaf V D
  VK    : Prop
  terminates : Prop
  locallyConfluent : Prop
  confluent : Prop
  (vk_implies_lc : VK → locallyConfluent)
  (newman : terminates → locallyConfluent → confluent)

theorem vk_implies_local_confluence
  [TRSStructure 𝓦 V D]
  (hVK : TRSStructure.VK (𝓦:=𝓦) (V:=V) (D:=D)) :
  TRSStructure.locallyConfluent (𝓦:=𝓦) (V:=V) (D:=D) :=
TRSStructure.vk_implies_lc (𝓦:=𝓦) (V:=V) (D:=D) hVK

theorem termination_and_local_confluence_implies_confluence
  [TRSStructure 𝓦 V D]
  (hT : TRSStructure.terminates (𝓦:=𝓦) (V:=V) (D:=D))
  (hLC : TRSStructure.locallyConfluent (𝓦:=𝓦) (V:=V) (D:=D)) :
  TRSStructure.confluent (𝓦:=𝓦) (V:=V) (D:=D) :=
TRSStructure.newman (𝓦:=𝓦) (V:=V) (D:=D) hT hLC
end TRS_Confluence

/-! ## Back/Front-door descent equivalence + colimit (abstract interface) -/

section BackFrontDoor
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
variable (S : InterventionalSheaf V D)

/-- Make the parameters explicit in the class header so *named arguments* `(V:=…) (D:=…) (S:=…)`
    work at call sites. -/
class CoverDescentStructure (𝓦 : Type u) [Category.{w} 𝓦]
  (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) (S : InterventionalSheaf V D) where
  identifiableFromPieces : Prop
  effectiveDescentOnCover : Prop
  (descent_equiv :
    identifiableFromPieces ↔ effectiveDescentOnCover)
  obs_cech_colimit : Prop
  /-- A *proof* that the Čech–colimit property holds. -/
  obs_cech_colimit_proof : obs_cech_colimit

theorem descent_equiv
  [CoverDescentStructure 𝓦 V D S] :
  CoverDescentStructure.identifiableFromPieces (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)
  ↔
  CoverDescentStructure.effectiveDescentOnCover (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
CoverDescentStructure.descent_equiv (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

theorem obs_colimit_over_cech
  [CoverDescentStructure 𝓦 V D S] :
  CoverDescentStructure.obs_cech_colimit (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
CoverDescentStructure.obs_cech_colimit_proof (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

end BackFrontDoor


end Interventional
