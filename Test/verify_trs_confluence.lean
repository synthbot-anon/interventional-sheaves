/-
  inspection/verify_trs_confluence.lean

  Verification of VK ⇒ local confluence and Newman’s lemma.
-/

import Interventional.FinalTheorems

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory
open Interventional

universe u v w

#print vk_implies_local_confluence
#print termination_and_local_confluence_implies_confluence

section Verify
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
  variable [TRSStructure (V:=V) (D:=D)]

  def ExpectedVK : Prop :=
    TRSStructure.VK (V:=V) (D:=D) → TRSStructure.locallyConfluent (V:=V) (D:=D)

  def ExpectedNewman : Prop :=
    TRSStructure.terminates (V:=V) (D:=D) →
    TRSStructure.locallyConfluent (V:=V) (D:=D) →
    TRSStructure.confluent (V:=V) (D:=D)

  #check (vk_implies_local_confluence (V:=V) (D:=D) : ExpectedVK (V:=V) (D:=D))
  #check (termination_and_local_confluence_implies_confluence (V:=V) (D:=D) :
          ExpectedNewman (V:=V) (D:=D))
end Verify

