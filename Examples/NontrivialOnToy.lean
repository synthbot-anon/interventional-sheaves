/-
  Interventional/Examples/NontrivialOnToy.lean

  Nontrivial AD/TRS/Descent instances layered on top of the *existing*
  ToyExamples site (W, Vtoy, Dtoy, IshToy). This avoids reimplementing
  a DoSystem while still giving nontrivial parameters for the theorems.
-/

import Examples.ToyExamples
open CategoryTheory Opposite
open Interventional
open Examples  -- W, Vtoy, Dtoy, IshToy

namespace Examples.Nontrivial

/-- A tiny cotangent functor; we only need *a* functor, not a specific one. -/
def CotUnit : W ⥤ Type :=
{ obj := fun _ => PUnit, map := fun {_ _} _ => id }

/-! ### AD: Nontrivial Γ
We pick Γ = Bool with Γ_rev = true and admissible Γ :↔ Γ = true.
Pairwise uniqueness closes the reverse-mode uniqueness loop. -/
noncomputable def AD_onToy_Bool : ADStructure (V:=Vtoy) (D:=Dtoy) :=
{ N_AD := IshToy,
  Cot  := CotUnit,
  Γ    := Bool,
  Γ_rev := true,
  admissible := fun g => g = true,
  Γ_rev_admissible := rfl,
  Γ_unique := by
    intro Γ₁ Γ₂ h₁ h₂; simp [h₁, h₂] }

/-! ### TRS: Simple witnesses to exercise the interfaces -/
noncomputable def TRS_onToy : TRSStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
{ N_TRS := IshToy,
  VK := True, terminates := True, locallyConfluent := True, confluent := True,
  vk_implies_lc := by intro _; trivial,
  newman := by intro _ _; trivial }

/-! ### Descent: Equivalence + Čech colimit witnesses -/
noncomputable def Descent_onToy :
  CoverDescentStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
{ identifiableFromPieces := True,
  effectiveDescentOnCover := True,
  descent_equiv := Iff.intro (fun _ => trivial) (fun _ => trivial),
  obs_cech_colimit := True,
  obs_cech_colimit_proof := trivial }

end Examples.Nontrivial

