/-
  inspection/verify_reverse_mode_unique.lean

  Verification of the reverse-mode uniqueness theorem according to the inspection guide.
  This corresponds to LaTeX Theorem 3 (thm:rev-unique):
  "Uniqueness of reverse-mode as a do-coherent cotangent lift"
-/

import Interventional.FinalTheorems

set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory
open Interventional

universe u v w

/- ## Step 1: Inspect the exact statement Lean proved -/

#print reverse_mode_unique
#check reverse_mode_unique

section VerifyStatement
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
  variable [ADStructure (V:=V) (D:=D)]

  /-- The shape we expect from the LaTeX statement. -/
  def ExpectedStatement (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) [ADStructure (V:=V) (D:=D)] : Prop :=
    ∀ (Γ : ADStructure.Γ (V:=V) (D:=D)),
      ADStructure.admissible (V:=V) (D:=D) Γ →
      Γ = ADStructure.Γ_rev (V:=V) (D:=D)

  #check (reverse_mode_unique (V:=V) (D:=D) : ExpectedStatement V D)

  example (Γ : ADStructure.Γ (V:=V) (D:=D))
          (h : ADStructure.admissible (V:=V) (D:=D) Γ) :
      Γ = ADStructure.Γ_rev (V:=V) (D:=D) :=
    reverse_mode_unique (V:=V) (D:=D) Γ h
end VerifyStatement

/- ## Step 2: Axiom report -/
#print axioms reverse_mode_unique

/- ## Step 3: Prop vs Type and equivalence with “at most one” -/
section MechanicalDiff
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
  variable [ADStructure (V:=V) (D:=D)]

  def LatexVersion : Prop :=
    ∀ (Γ₁ Γ₂ : ADStructure.Γ (V:=V) (D:=D)),
      ADStructure.admissible (V:=V) (D:=D) Γ₁ →
      ADStructure.admissible (V:=V) (D:=D) Γ₂ →
      Γ₁ = Γ₂

  def LeanVersion : Prop :=
    ∀ (Γ : ADStructure.Γ (V:=V) (D:=D)),
      ADStructure.admissible (V:=V) (D:=D) Γ →
      Γ = ADStructure.Γ_rev (V:=V) (D:=D)

  theorem versions_equivalent :
      LatexVersion (V:=V) (D:=D) ↔ LeanVersion (V:=V) (D:=D) := by
    constructor
    · intro h Γ hΓ
      exact h Γ (ADStructure.Γ_rev (V:=V) (D:=D)) hΓ
        (ADStructure.Γ_rev_admissible (V:=V) (D:=D))
    · intro h Γ₁ Γ₂ h₁ h₂
      simp [h Γ₁ h₁, h Γ₂ h₂]
end MechanicalDiff

