/-
  Consequences of the packaged adjunction for descent/Čech arguments.
-/
import Interventional.DensityAdjunction
import Interventional.FinalTheorems

noncomputable section
open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace Interventional
variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- `V^{!*}` preserves all (small) limits as a right adjoint. -/
-- Use the exact type that densityAdjunction provides
def Vcotensor_preserves_limitsOfSize
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :=
(densityAdjunction (𝓦:=𝓦) (V:=V)).rightAdjoint_preservesLimits

/-- `Obs = LanAlongYoneda V` preserves all (small) colimits as a left adjoint. -/
-- Use the exact type that densityAdjunction provides
def Obs_preserves_colimitsOfSize
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :=
(densityAdjunction (𝓦:=𝓦) (V:=V)).leftAdjoint_preservesColimits

variable (D : DoSystem 𝓦 V)
variable (S : Interventional.InterventionalSheaf V D)

theorem back_front_door_equiv
  [CoverDescentStructure (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)] :
  CoverDescentStructure.identifiableFromPieces (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)
  ↔
  CoverDescentStructure.effectiveDescentOnCover (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
Interventional.descent_equiv (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

theorem obs_cech_colimit
  [CoverDescentStructure (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)] :
  CoverDescentStructure.obs_cech_colimit (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
Interventional.obs_colimit_over_cech (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)

end Interventional
