/-
  inspection/verify_ambiguity.lean

  Verifies the global ambiguity theorem (Prop. 7 in the TeX)
  from the strengthened sieve scenario.
-/
import Interventional.Sites.AmbiguityWitness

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
  variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
  variable (S : InterventionalSheaf V D)
  variable {U W : 𝓦}
  variable (i : U ⟶ W) (c : V.obj U) (x : S.F.obj (op W))
  variable (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)
  variable (hVW : Nonempty (V.obj W))
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]

  #check ambiguity_exists_bool (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) (U:=U) (W:=W) (i:=i) (c:=c) (x:=x) A hVW
end

