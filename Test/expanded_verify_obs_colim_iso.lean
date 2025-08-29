/-
  inspection/expanded_verify_obs_colim_iso.lean

  Comprehensive verification of the colimit isomorphism according to the inspection guide.
  This verifies that Obs = LanAlongYoneda preserves colimits as a left adjoint.
-/

import Interventional.ObsColimitIso
import Interventional.DensityAdjunction

-- Use full elaboration options
set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory CategoryTheory.Limits Interventional
universe u v w

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/- ## Surface checks with correct assumptions -/

#print Obs_colim_iso

section Verify
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  variable {J : Type u} [SmallCategory J]
  variable (K : J ⥤ (𝓦ᵒᵖ ⥤ Type v))
  variable [HasColimit K] [PreservesColimit K (LanAlongYoneda V)]
  #check Obs_colim_iso (𝓦:=𝓦) (V:=V) K
end Verify

#print axioms Obs_colim_iso

section Preservation
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  -- LanAlongYoneda is a left adjoint, so it preserves all colimits
  example : PreservesColimitsOfSize.{v, u} (LanAlongYoneda V) :=
    (densityAdjunction (𝓦:=𝓦) (V:=V)).leftAdjoint_preservesColimits
end Preservation

