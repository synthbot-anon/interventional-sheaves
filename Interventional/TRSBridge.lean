/-
  Interventional/TRSBridge.lean
  
  Bridge convenience functions for connecting VKCriticalPairs to TRSStructure.
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic

import Interventional.DoSite
import Interventional.FinalTheorems
import Interventional.Sites.TRSAndCovers

noncomputable section
open CategoryTheory

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- **TRS bridge convenience (no circularity)**
If you often work with a `TRSStructure` where the field `VK` *is literally* the site‑level 
`VKCriticalPairs.holds`, this helper constructs the TRSStructure instance directly. -/
noncomputable def TRSStructure.ofVKEqualsSite
  (N_TRS : InterventionalSheaf V D)
  [VKCriticalPairs (𝓦:=𝓦) (V:=V) (D:=D)]
  (terminates locallyConfluent confluent : Prop)
  (newman : terminates → locallyConfluent → confluent)
  (vk_implies_lc_site :
     (VKCriticalPairs.holds (𝓦:=𝓦) (V:=V) (D:=D)) → locallyConfluent) :
  TRSStructure (V:=V) (D:=D) :=
{ N_TRS := N_TRS
, VK := VKCriticalPairs.holds (𝓦:=𝓦) (V:=V) (D:=D)
, terminates := terminates
, locallyConfluent := locallyConfluent
, confluent := confluent
, vk_implies_lc := vk_implies_lc_site
, newman := newman }

end Interventional