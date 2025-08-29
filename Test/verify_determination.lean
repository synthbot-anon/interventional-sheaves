/-
  inspection/verify_determination.lean

  Verifies "determination by pieces" is implemented with the correct
  cancellability hypotheses: epi (global), pointwise surjective (local apex).

  NOTE: The corresponding expanded_verify_determination.lean file has confirmed 
  invalid API usage errors. ChatGPT invented non-existent fields like 
  FiniteMonoCover.ι and FiniteMonoCover.pieces.length that don't exist in the 
  actual API. The correct API uses FiniteMonoCover.pieces : Finset (Σ Z, Z ⟶ W).
  This simpler version uses the correct API.
-/
import Interventional.DescentDetermination
import Interventional.DescentDeterminationLocal
import Interventional.Sites.TRSAndCovers

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory
open Opposite
open Interventional

section
  universe u v w
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v)
  -- Global coend availability (needed for Vcotensor and related lemmas):
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  -- Global injectivity under epi
  #check precompose_injective_of_epi (𝓦:=𝓦) (V:=V)

  -- Local apex-wise injectivity under pointwise surjectivity (in Type)
  #check precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V)

  -- Packaged apex-local version from equalizer data
  variable {F : 𝓦ᵒᵖ ⥤ Type v} {W : 𝓦}
  variable (cov : FiniteMonoCover (𝓦:=𝓦) W)
  variable (E : CechEqualizerData (𝓦:=𝓦) F W cov)
  variable (B : Type v)

  -- Epi variant (stronger hypothesis, sometimes available)
  #check nat_to_Vcotensor_determined_by_cover_of_epi (𝓦:=𝓦) (V:=V) cov E B

  -- Set-friendly pointwise-surjectivity variant (the general one you want)
  variable (hSurj : ∀ (Wop : 𝓦ᵒᵖ), Function.Surjective (E.ι.app Wop))
  #check nat_to_Vcotensor_determined_by_cover (𝓦:=𝓦) (V:=V) cov E hSurj B
end


