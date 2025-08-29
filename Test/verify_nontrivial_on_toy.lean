/-
  inspection/verify_nontrivial_on_toy.lean

  Closes the loops for reverse-mode uniqueness (AD),
  VK/local confluence + Newman (TRS), and descent equivalence,
  using nontrivial instances layered on the ToyExamples site.
-/

import Interventional.FinalTheorems
import Examples.ToyExamples
import Examples.NontrivialOnToy

set_option pp.all false
set_option pp.universes false
set_option pp.explicit false
set_option pp.notation true

open Interventional
open Examples
open Examples.Nontrivial

section WithNontrivialInstances
  -- Use the nontrivial instances *locally* to avoid conflicting with the toy defaults.
  noncomputable local instance instADStructureNontrivialToy : ADStructure (V:=Vtoy) (D:=Dtoy) := AD_onToy_Bool
  noncomputable local instance instTRSStructureNontrivialToy : TRSStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) := TRS_onToy
  noncomputable local instance instCoverDescentNontrivialToy : CoverDescentStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) := Descent_onToy

  /- AD: reverse-mode uniqueness with Γ = Bool (nontrivial) -/
  #check reverse_mode_unique (V:=Vtoy) (D:=Dtoy)
  example (Γ : ADStructure.Γ (V:=Vtoy) (D:=Dtoy))
          (h : ADStructure.admissible (V:=Vtoy) (D:=Dtoy) Γ) :
      Γ = ADStructure.Γ_rev (V:=Vtoy) (D:=Dtoy) :=
    reverse_mode_unique (V:=Vtoy) (D:=Dtoy) Γ h

  /- TRS: VK ⇒ LC and (termination ∧ LC) ⇒ confluence -/
  #check vk_implies_local_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy)
  #check termination_and_local_confluence_implies_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy)

  example : TRSStructure.locallyConfluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    vk_implies_local_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy) trivial

  example : TRSStructure.confluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    termination_and_local_confluence_implies_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy) trivial trivial

  /- Descent: equivalence + Čech colimit -/
  #check descent_equiv (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)
  #check obs_colimit_over_cech (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

  example :
    CoverDescentStructure.identifiableFromPieces (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) ↔
    CoverDescentStructure.effectiveDescentOnCover (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    descent_equiv (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

  example :
    CoverDescentStructure.obs_cech_colimit (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    obs_colimit_over_cech (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

end WithNontrivialInstances

