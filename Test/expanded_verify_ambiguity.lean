/-
  inspection/expanded_verify_ambiguity.lean

  Robust surface checks for the ambiguity witness theorem.
  We keep only safe, universe‑disciplined statements that match the library.
-/

import Interventional.Sites.AmbiguityWitness

-- Use full elaboration options
set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory Opposite Interventional
universe u v w

/- ## Inspect exact statement -/

#print ambiguity_exists_bool
 
section Verify
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
  variable (S : InterventionalSheaf V D)
  variable {U W : 𝓦} (i : U ⟶ W) (c : V.obj U) (x : S.F.obj (op W))
  variable (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)
  variable (hVW : Nonempty (V.obj W))
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  -- Expected statement type (existence of two different maps into ULift Bool)
  def Expected : Prop :=
    ∃ φ ψ : (LanAlongYoneda (𝓦:=𝓦) (V:=V)).obj S.F ⟶ ULift.{v} Bool, φ ≠ ψ

  -- Check the theorem type 
  #check ambiguity_exists_bool (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) (U:=U) (W:=W) i c x A hVW

  -- Example showing the theorem matches our expected type
  example : ∃ φ ψ : (LanAlongYoneda (𝓦:=𝓦) (V:=V)).obj S.F ⟶ ULift.{v} Bool, φ ≠ ψ :=
    ambiguity_exists_bool (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) (U:=U) (W:=W) i c x A hVW
end Verify

#print axioms ambiguity_exists_bool

-- end file

