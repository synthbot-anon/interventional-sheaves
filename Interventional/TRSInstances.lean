/-
  Interventional/TRSInstances.lean

  TRS landing: assumptions → `TRSStructure` instance and confluence theorems.
-/
import Interventional.FinalTheorems

noncomputable section
open CategoryTheory

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- Assumptions that deliver the TRS theorems. -/
class TRSAssumptions (𝓦 : Type u) [Category.{w} 𝓦]
  (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  N_TRS : InterventionalSheaf V D
  VK : Prop
  terminates : Prop
  locallyConfluent : Prop
  confluent : Prop
  vk_implies_lc : VK → locallyConfluent
  newman : terminates → locallyConfluent → confluent

/-- Package the assumptions as a `TRSStructure`. -/
noncomputable def TRSAssumptions.toStructure
    (T : TRSAssumptions 𝓦 V D) :
    TRSStructure 𝓦 V D :=
{ N_TRS := T.N_TRS
, VK := T.VK
, terminates := T.terminates
, locallyConfluent := T.locallyConfluent
, confluent := T.confluent
, vk_implies_lc := T.vk_implies_lc
, newman := T.newman }

noncomputable instance (priority := 100)
  {𝓦 : Type u} [Category.{w} 𝓦]
  {V : 𝓦 ⥤ Type v} {D : DoSystem 𝓦 V}
  [T : TRSAssumptions 𝓦 V D] :
  TRSStructure 𝓦 V D :=
T.toStructure

end Interventional
