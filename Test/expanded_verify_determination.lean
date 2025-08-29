/-
  inspection/expanded_verify_determination.lean

  Robust, API‑correct surface checks for the determination lemmas used in the text.
  We intentionally avoid poking at internal fields of covers; we use the packaged lemmas only.
 
-/

import Interventional.DescentDetermination
import Interventional.DescentDeterminationLocal
import Interventional.Sites.TRSAndCovers

-- Use full elaboration options  
set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory Opposite Interventional
universe u v

/- ## Surface checks -/

#print precompose_injective_of_epi
#print precompose_injective_pointwise_surj
#print nat_to_Vcotensor_determined_by_cover

section Surface
  universe u1 v1 w1
  variable {𝓦 : Type u1} [Category.{w1} 𝓦] (V : 𝓦 ⥤ Type v1)
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v1), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  #check precompose_injective_of_epi (𝓦:=𝓦) (V:=V)
  #check precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V)
  variable {F : 𝓦ᵒᵖ ⥤ Type v1} {W : 𝓦}
  variable (cov : FiniteMonoCover (𝓦:=𝓦) W)
  variable (E : CechEqualizerData F W cov)
  variable (B : Type v1)
  -- New API: requires a pointwise-surjectivity witness for E.ι
  variable (hSurj : ∀ (Wop : 𝓦ᵒᵖ), Function.Surjective (E.ι.app Wop))
  #check nat_to_Vcotensor_determined_by_cover (𝓦:=𝓦) (V:=V) cov E hSurj B
end Surface

/- ## Axioms -/

#print axioms precompose_injective_of_epi
#print axioms precompose_injective_pointwise_surj
#print axioms nat_to_Vcotensor_determined_by_cover

-- Test the statement forms
section VerifyStatements
  universe u2 v2 w2
  variable {𝓦 : Type u2} [Category.{w2} 𝓦] (V : 𝓦 ⥤ Type v2)
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v2), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  example {E F : 𝓦ᵒᵖ ⥤ Type v2} (ι : E ⟶ F) [Epi ι] {B : Type v2} :
    Function.Injective (fun (α : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B) => ι ≫ α) :=
  precompose_injective_of_epi (𝓦:=𝓦) (V:=V) ι

  example {E F : 𝓦ᵒᵖ ⥤ Type v2} (ι : E ⟶ F)
    (hSurj : ∀ (W : 𝓦ᵒᵖ), Function.Surjective (ι.app W)) {B : Type v2} :
    Function.Injective (fun (α : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B) => ι ≫ α) :=
  precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V) ι hSurj
end VerifyStatements

/- ## Statement forms that match the library -/

section CancellationCheck
  universe u3 v3 w3
  variable {𝓦 : Type u3} [Category.{w3} 𝓦] (V : 𝓦 ⥤ Type v3)
  -- Needed by Vcotensor:
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v3), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  -- Epi-based left-cancellation (precomposition)
  example {E F : 𝓦ᵒᵖ ⥤ Type v3} (ι : E ⟶ F) [Epi ι]
      {B : Type v3} {φ ψ : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B}
      (h : ι ≫ φ = ι ≫ ψ) : φ = ψ :=
    (precompose_injective_of_epi (𝓦:=𝓦) (V:=V) ι) h

  -- Pointwise-surjectivity-based left-cancellation (precomposition)
  example {E F : 𝓦ᵒᵖ ⥤ Type v3} (ι : E ⟶ F)
      (hSurj : ∀ (W : 𝓦ᵒᵖ), Function.Surjective (ι.app W))
      {B : Type v3} {φ ψ : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B}
      (h : ι ≫ φ = ι ≫ ψ) : φ = ψ :=
    (precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V) ι hSurj) h
end CancellationCheck


/- ## Packaged cover determination only (no internal fields) -/

section CoverDetermination
  universe u4 v4 w4
  variable {𝓦 : Type u4} [Category.{w4} 𝓦] (V : 𝓦 ⥤ Type v4)
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v4), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  variable {F : 𝓦ᵒᵖ ⥤ Type v4} {W : 𝓦}
  variable (cov : FiniteMonoCover (𝓦:=𝓦) W)
  variable (E : CechEqualizerData F W cov)
  variable (B : Type v4)

  -- General (surjectivity) packaged cover determination (new signature):
  variable (hSurj : ∀ (Wop : 𝓦ᵒᵖ), Function.Surjective (E.ι.app Wop))
  #check nat_to_Vcotensor_determined_by_cover (𝓦:=𝓦) (V:=V) cov E hSurj B
end CoverDetermination


/- ## Universe sanity -/

section UniverseCheck
  universe u5 v5 w5
  variable {𝓦 : Type u5} [Category.{w5} 𝓦] (V : 𝓦 ⥤ Type v5)
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v5), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  #check precompose_injective_of_epi (𝓦:=𝓦) (V:=V)
  #check precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V)
end UniverseCheck


-- (No access to internal cover fields here on purpose.)

