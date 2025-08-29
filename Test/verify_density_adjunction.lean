/-
  inspection/verify_density_adjunction.lean

  Verifies the density adjunction claims used in the TeX:
  - explicit hom-equivalence
  - naturality on both sides
  - adjunction object exists
  - unit = eta_N
  - functor laws for LanAlongYoneda (map_id, map_comp)

  NOTE: The corresponding expanded_verify_density_adjunction.lean file has complex
  type class synthesis issues due to variable scoping problems with universe 
  parameters and HasCoend instances failing synthesis in general contexts.
  This simpler version works correctly.
-/
import Interventional.DensityAdjunction
import Interventional.DescentProps  -- for the “preserves” shorthands

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory
open CategoryTheory.Limits
open Interventional

section
  universe u v w
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v)
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  variable (N : 𝓦ᵒᵖ ⥤ Type v) (B : Type v)

  -- The raw hom-equivalence
  #check densityHomEquiv (𝓦:=𝓦) (V:=V) N B

  -- Naturality lemmas
  #check densityHomEquiv_natural_left  (𝓦:=𝓦) (V:=V)
  #check densityHomEquiv_natural_right (𝓦:=𝓦) (V:=V)

  -- The adjunction object
  #check densityAdjunction (𝓦:=𝓦) (V:=V)

  -- The unit identification η_N = (adjunction unit).app N
  #check eta_N_is_unit (𝓦:=𝓦) (V:=V) (N:=N)

  -- Functor laws for LanAlongYoneda via LanMap_id / LanMap_comp
  #check LanAlongYoneda_map (𝓦:=𝓦) (V:=V)
  #check LanMap_id  (𝓦:=𝓦) (V:=V)
  #check LanMap_comp (𝓦:=𝓦) (V:=V)

  -- "Preserves" shorthands derived from the adjunction (not instances, but exact types)
  #check Vcotensor_preserves_limitsOfSize (𝓦:=𝓦) (V:=V)
  #check Obs_preserves_colimitsOfSize     (𝓦:=𝓦) (V:=V)
end

