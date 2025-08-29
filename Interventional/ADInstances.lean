/-
  AD landing: expose η_N as the canonical reverse-mode candidate,
  and a thin wrapper to make `ADStructure` from domain axioms.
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

class ADAssumptions (𝓦 : Type u) [Category.{w} 𝓦]
  (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  N_AD : InterventionalSheaf V D
  Cot  : 𝓦 ⥤ Type (max u v)
  Γ    : Type (max u v)
  admissible : Γ → Prop
  Γ_rev : Γ
  Γ_rev_admissible : admissible Γ_rev
  Γ_unique : ∀ {Γ₁ Γ₂}, admissible Γ₁ → admissible Γ₂ → Γ₁ = Γ₂

noncomputable def ADAssumptions.toStructure
    (A : ADAssumptions 𝓦 V D) :
    ADStructure 𝓦 V D :=
{ N_AD := A.N_AD
, Cot := A.Cot
, Γ := A.Γ
, admissible := A.admissible
, Γ_rev := A.Γ_rev
, Γ_rev_admissible := A.Γ_rev_admissible
, Γ_unique := A.Γ_unique }

-- NOTE: no `{u v w}` here; universes are declared above.
noncomputable instance (priority := 100)
  {𝓦 : Type u} [Category.{w} 𝓦]
  {V : 𝓦 ⥤ Type v} {D : DoSystem 𝓦 V}
  [A : ADAssumptions 𝓦 V D] :
  ADStructure 𝓦 V D :=
A.toStructure

namespace AD

/-- The type of reverse-mode candidates `N.F ⟶ V^{!*}(coend(H F))`. -/
@[simp] def RevHom
    (N : InterventionalSheaf V D)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N.F)] :
    Type (max u v) :=
  N.F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj
          (coend (H (𝓦:=𝓦) (V:=V) N.F))

/-- The canonical candidate `η_N`. -/
noncomputable abbrev eta
    (N : InterventionalSheaf V D)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N.F)] :
    RevHom (𝓦:=𝓦) (V:=V) (D:=D) N :=
  Interventional.eta_N (𝓦:=𝓦) (V:=V) N.F

/--
Build a *concrete* `ADStructure` whose candidate space is `RevHom N`.
Supply:
* an admissibility predicate on candidates;
* a proof `eta` is admissible; and
* a uniqueness proof for admissible candidates.
-/
noncomputable def of_eta
    (N : InterventionalSheaf V D)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N.F)]
    (Admissible : RevHom (𝓦:=𝓦) (V:=V) (D:=D) N → Prop)
    (eta_adm : Admissible (eta (𝓦:=𝓦) (V:=V) (D:=D) N))
    (uniq :
      ∀ {g₁ g₂ : RevHom (𝓦:=𝓦) (V:=V) (D:=D) N},
        Admissible g₁ → Admissible g₂ → g₁ = g₂) :
    ADStructure 𝓦 V D :=
{ N_AD := N,
  -- any cotensor functor will do for the AD interface; use a constant one
  Cot := { obj := fun _ => ULift.{max u v} PUnit, map := fun {_ _} _ => id },
  Γ := RevHom (𝓦:=𝓦) (V:=V) (D:=D) N,
  admissible := Admissible,
  Γ_rev := eta (𝓦:=𝓦) (V:=V) (D:=D) N,
  Γ_rev_admissible := eta_adm,
  Γ_unique := by
    intro g₁ g₂ h₁ h₂
    exact uniq h₁ h₂ }

end AD

/-- Your earlier convenience alias is still fine. -/
noncomputable abbrev eta_AD
    (A : ADAssumptions (𝓦:=𝓦) (V:=V) (D:=D))
    [HasCoend (H (𝓦:=𝓦) (V:=V) A.N_AD.F)] :
  A.N_AD.F ⟶
    (Vcotensor (𝓦:=𝓦) (V:=V)).obj
      (coend (H (𝓦:=𝓦) (V:=V) A.N_AD.F)) :=
  Interventional.eta_N (𝓦:=𝓦) (V:=V) A.N_AD.F

end Interventional
