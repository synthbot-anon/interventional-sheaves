/-
  Interventional/UniverseWrappers0.lean
-/
import Interventional.FinalTheorems
open CategoryTheory

namespace Interventional

universe v

section
variable {𝓦 : Type} [Category.{0} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ## TRS, site level = 0 -/
variable [TRSStructure 𝓦 V D]

theorem vk_implies_local_confluence₀'
  (h : TRSStructure.VK (𝓦:=𝓦) (V:=V) (D:=D)) :
  TRSStructure.locallyConfluent (𝓦:=𝓦) (V:=V) (D:=D) :=
  vk_implies_local_confluence (𝓦:=𝓦) (V:=V) (D:=D) h

theorem termination_and_local_confluence_implies_confluence₀'
  (h₁ : TRSStructure.terminates (𝓦:=𝓦) (V:=V) (D:=D))
  (h₂ : TRSStructure.locallyConfluent (𝓦:=𝓦) (V:=V) (D:=D)) :
  TRSStructure.confluent (𝓦:=𝓦) (V:=V) (D:=D) :=
  termination_and_local_confluence_implies_confluence
    (𝓦:=𝓦) (V:=V) (D:=D) h₁ h₂

/-! ## Cover/Descent, site level = 0 -/
variable (S : Interventional.InterventionalSheaf V D)
variable [CoverDescentStructure 𝓦 V D S]

omit [TRSStructure 𝓦 V D] in
theorem descent_equiv₀' :
  CoverDescentStructure.identifiableFromPieces (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)
  ↔ CoverDescentStructure.effectiveDescentOnCover (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
  descent_equiv (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

omit [TRSStructure 𝓦 V D] in
theorem obs_colimit_over_cech₀' :
  CoverDescentStructure.obs_cech_colimit (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
  obs_colimit_over_cech (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

end
end Interventional
