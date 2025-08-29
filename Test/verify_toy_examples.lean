/-
  inspection/verify_toy_examples.lean

  Verification that the toy examples provide non-vacuous instantiations of our theorems.
-/

import Examples.ToyExamples
import Interventional.FinalTheorems
import Examples.NontrivialOnToy

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory Opposite
open Interventional
open Examples

universe u v w

/- ## Concrete instances exist -/
section ConcreteInstances
  #check One0
  #check OneV
  #check W

  #check (inferInstance : Category W)

  #check Vtoy
  #check Ftoy
  #check Dtoy
  #check IshToy

  -- boundary typechecks and can be applied
  noncomputable example : IshToy.F.obj (op One0.star) → Vtoy.obj One0.star :=
    IshToy.boundary One0.star
end ConcreteInstances

/- ## AD instantiation and theorem usage -/
section ADInstantiation
  -- Use local instance to avoid universe metavariables
  noncomputable local instance instADStructureToyExamples : ADStructure (V:=Vtoy) (D:=Dtoy) := Nontrivial.AD_onToy_Bool
  
  #check instADStructureToy

  example (Γ : ADStructure.Γ (V:=Vtoy) (D:=Dtoy))
          (h : ADStructure.admissible (V:=Vtoy) (D:=Dtoy) Γ) :
      Γ = ADStructure.Γ_rev (V:=Vtoy) (D:=Dtoy) :=
    reverse_mode_unique (V:=Vtoy) (D:=Dtoy) Γ h
end ADInstantiation

/- ## TRS instantiation and theorem usage -/
section TRSInstantiation
  -- Use local instance to avoid universe metavariables
  noncomputable local instance instTRSStructureToyExamples : TRSStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) := Nontrivial.TRS_onToy
  
  #check instTRSStructureToy

  -- Use #check instead of example to avoid metavariable issues
  #check @vk_implies_local_confluence
  #check @termination_and_local_confluence_implies_confluence
  
  -- With local instance, no universe issues
  example : TRSStructure.locallyConfluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    vk_implies_local_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy) trivial

  example : TRSStructure.confluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    termination_and_local_confluence_implies_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy)
      trivial trivial
end TRSInstantiation

/- ## Descent instantiation and theorem usage -/
section DescentInstantiation
  -- Use local instance to avoid universe metavariables
  noncomputable local instance instCoverDescentToyExamples : CoverDescentStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) := Nontrivial.Descent_onToy
  
  #check instCoverDescentToy

  -- With local instance, no universe issues
  example :
    CoverDescentStructure.identifiableFromPieces (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) ↔
    CoverDescentStructure.effectiveDescentOnCover (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    descent_equiv (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

  example :
    CoverDescentStructure.obs_cech_colimit (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    obs_colimit_over_cech (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

end DescentInstantiation

