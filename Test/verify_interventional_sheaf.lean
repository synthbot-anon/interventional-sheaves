/-
  inspection/verify_interventional_sheaf.lean

  Verification of the InterventionalSheaf structure against the LaTeX spec.
-/

import Interventional.FinalTheorems

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory Opposite
open Interventional

universe u v w

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/- ## Inspect structure -/
#print InterventionalSheaf
#check InterventionalSheaf

section VerifyShape

  variable (S : InterventionalSheaf V D)
  #check S.F
  #check S.boundary
  #check S.boundary_naturality
  #check S.i1_prod
  #check S.i2sharp
end VerifyShape

/- ## Compare with LaTeX specification -/
section Spec

  /-- LaTeX spec expressed as a `Prop`: we assert the *existence* of the
      expected equivalences (`Nonempty (α ≃ β)`), plus the naturality equation. -/
  def LatexSpecification (S : InterventionalSheaf V D) : Prop :=
    (∀ (W W' : 𝓦),
      Nonempty (S.F.obj (op (D.sum W W')) ≃ (S.F.obj (op W) × S.F.obj (op W')))) ∧
    (∀ {U W : 𝓦} (i : U ⟶ W) (c : V.obj U),
      Nonempty (S.F.obj (op (D.clampObj i c)) ≃
        { x : S.F.obj (op W) // S.boundary U ((S.F.map i.op) x) = c })) ∧
    (∀ {U W : 𝓦} (u : U ⟶ W) (x : S.F.obj (op W)),
      V.map u (S.boundary U ((S.F.map u.op) x)) = S.boundary W x)

  theorem InterventionalSheaf_satisfies_LaTeX
      {S : InterventionalSheaf V D} :
      LatexSpecification (V:=V) (D:=D) S :=
  by
    refine ⟨?i1, ?i2, S.boundary_naturality⟩
    · intro W W'
      exact ⟨S.i1_prod W W'⟩
    · intro U W i c
      exact ⟨S.i2sharp i c⟩
end Spec

