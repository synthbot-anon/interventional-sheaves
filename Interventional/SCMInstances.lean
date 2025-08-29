/-
  SCM landing: package the interventional-sheaf nerve and the master factorization.
-/
import Interventional.FinalTheorems
import Interventional.DensityAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.End

noncomputable section
open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- Minimal interface: supply the SCM nerve as an interventional sheaf. -/
structure SCMAssumptions where
  N_SCM : InterventionalSheaf V D

namespace SCMAssumptions

/-- The “master factorization” equivalence for SCM. -/
noncomputable def master_factorization
    (S : SCMAssumptions (𝓦:=𝓦) (V:=V) (D:=D))
    (B : Type v)
    [HasCoend (H (𝓦:=𝓦) (V:=V) S.N_SCM.F)] :
    ((coend (H (𝓦:=𝓦) (V:=V) S.N_SCM.F)) ⟶ B)
      ≃ (S.N_SCM.F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B) :=
  Interventional.master_factorization (𝓦:=𝓦) (V:=V) S.N_SCM.F B

/-- The adjunction unit at the SCM nerve. -/
noncomputable abbrev unit_at_SCM
    (S : SCMAssumptions (𝓦:=𝓦) (V:=V) (D:=D))
    [HasCoend (H (𝓦:=𝓦) (V:=V) S.N_SCM.F)] :
  S.N_SCM.F ⟶
    (Vcotensor (𝓦:=𝓦) (V:=V)).obj
      (coend (H (𝓦:=𝓦) (V:=V) S.N_SCM.F)) :=
  Interventional.eta_N (𝓦:=𝓦) (V:=V) S.N_SCM.F

end SCMAssumptions
end Interventional
