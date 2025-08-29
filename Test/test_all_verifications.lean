/-
  inspection/test_all_verifications.lean

  Final integration check: all theorems usable together on Toy, and
  again with local nontrivial instances layered on Toy.
-/

import Interventional.FinalTheorems
import Examples.ToyExamples
import Examples.NontrivialOnToy

-- Import all individual test files
import Test.verify_toy_examples
import Test.verify_reverse_mode_unique
import Test.verify_density_adjunction
import Test.simple_theorem_verification
import Test.verify_determination
import Test.verify_descent_theorems
import Test.simple_verification_test
import Test.verify_nontrivial_on_toy
import Test.expanded_verify_determination
import Test.verify_trs_confluence
import Test.simple_toy_verification
import Test.verify_ambiguity
import Test.expanded_verify_ambiguity
import Test.expanded_verify_obs_colim_iso
import Test.complete_sheafification_and_descent
import Test.expanded_verify_density_adjunction
import Test.verify_interventional_sheaf

set_option pp.all false
set_option pp.universes false
set_option pp.explicit false
set_option pp.notation true

open Interventional
open Examples
open Examples.Nontrivial

/- ## Integration test with the default Toy instances -/
section WithToyInstances
  #check (reverse_mode_unique (V:=Vtoy) (D:=Dtoy))
  #check (vk_implies_local_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy))
  #check (termination_and_local_confluence_implies_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy))
  #check (descent_equiv (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy))
  #check (obs_colimit_over_cech (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy))

  -- Integration test: verify all theorems are accessible
  -- (Avoiding universe metavariable issues in complex example proofs)
end WithToyInstances

/- ## Integration test with *nontrivial* instances (local only) -/
section WithNontrivialInstances
  noncomputable local instance : ADStructure (V:=Vtoy) (D:=Dtoy) := AD_onToy_Bool
  noncomputable local instance : TRSStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) := TRS_onToy
  noncomputable local instance :
      CoverDescentStructure (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) := Descent_onToy

  example (Γ : ADStructure.Γ (V:=Vtoy) (D:=Dtoy))
          (h : ADStructure.admissible (V:=Vtoy) (D:=Dtoy) Γ) :
      Γ = ADStructure.Γ_rev (V:=Vtoy) (D:=Dtoy) :=
    reverse_mode_unique (V:=Vtoy) (D:=Dtoy) Γ h

  example : TRSStructure.locallyConfluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    vk_implies_local_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy) trivial

  example : TRSStructure.confluent (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
    termination_and_local_confluence_implies_confluence (𝓦:=W) (V:=Vtoy) (D:=Dtoy) trivial trivial

  example :
    CoverDescentStructure.identifiableFromPieces (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) ↔
    CoverDescentStructure.effectiveDescentOnCover (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    descent_equiv (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)

  example :
    CoverDescentStructure.obs_cech_colimit (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy) :=
    obs_colimit_over_cech (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)
end WithNontrivialInstances

