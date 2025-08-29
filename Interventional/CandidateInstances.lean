/-
  Interventional/CandidateInstances.lean

  Minimal candidate instances for AD / TRS / SCM (and optional descent),
  good for smoke tests and non-vacuity demonstrations.
-/
import Interventional.FinalTheorems
import Interventional.DensityAdjunction
import Interventional.ADInstances
import Interventional.SCMInstances
import Interventional.TRSInstances
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Functor.Const

noncomputable section
open CategoryTheory

universe u v w

namespace Interventional
variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ############################
     AD (reverse-mode) candidates
    ############################ -/
namespace ADCandidates

/-- A trivial constant cotensor functor. -/
def UnitCot : 𝓦 ⥤ Type (max u v) :=
{ obj := fun _ => ULift.{max u v} PUnit, map := fun {_ _} _ => id }

/-- Trivial but sound ADStructure: take Γ = PUnit and a constant cotensor. -/
noncomputable def unitStructure (N : InterventionalSheaf V D) :
    ADStructure 𝓦 V D :=
{ N_AD := N
, Cot  := UnitCot (𝓦:=𝓦)
, Γ    := ULift.{max u v} PUnit
, admissible := fun _ => True
, Γ_rev := ULift.up PUnit.unit
, Γ_rev_admissible := trivial
, Γ_unique := by intro Γ₁ Γ₂ _ _; cases Γ₁ with | up u₁ => cases Γ₂ with | up u₂ => cases u₁; cases u₂; rfl }

/-- Same data as ADAssumptions in case you prefer to use your adapter. -/
noncomputable def unitAssumptions (N : InterventionalSheaf V D) :
    ADAssumptions (𝓦:=𝓦) (V:=V) (D:=D) :=
{ N_AD := N
, Cot  := UnitCot (𝓦:=𝓦)
, Γ    := ULift.{max u v} PUnit
, admissible := fun _ => True
, Γ_rev := ULift.up PUnit.unit
, Γ_rev_admissible := trivial
, Γ_unique := by intro Γ₁ Γ₂ _ _; cases Γ₁ with | up u₁ => cases Γ₂ with | up u₂ => cases u₁; cases u₂; rfl }

/-- Handy witness: from any `N` you get a structure. -/
theorem nonempty :
    ∀ (N : InterventionalSheaf V D), Nonempty (ADStructure (𝓦:=𝓦) (V:=V) (D:=D)) :=
  fun N => ⟨unitStructure (𝓦:=𝓦) (V:=V) (D:=D) N⟩

end ADCandidates

/-! ############################
     TRS (term rewriting) candidates
    ############################ -/
namespace TRSCandidates

/-- Maximal-truth TRS instance: all flags are `True`.
    Useful to check plumbing; replace with real VK/Newman witnesses later. -/
noncomputable def trivial (N : InterventionalSheaf V D) :
    TRSStructure 𝓦 V D  :=
{ N_TRS := N
, VK := True
, terminates := True
, locallyConfluent := True
, confluent := True
, vk_implies_lc := by intro _; trivial
, newman := by intro _ _; trivial }

/-- Same, but as TRSAssumptions (so you can go through your bridge). -/
noncomputable def trivialAssumptions (N : InterventionalSheaf V D) :
    TRSAssumptions (𝓦:=𝓦) (V:=V) (D:=D) :=
{ N_TRS := N
, VK := True
, terminates := True
, locallyConfluent := True
, confluent := True
, vk_implies_lc := by intro _; trivial
, newman := by intro _ _; trivial }

theorem nonempty :
    ∀ (N : InterventionalSheaf V D), Nonempty (TRSStructure (𝓦:=𝓦) (V:=V) (D:=D)) :=
  fun N => ⟨trivial (𝓦:=𝓦) (V:=V) (D:=D) N⟩

end TRSCandidates

/-! ############################
     SCM (structural causal models) candidates
    ############################ -/
namespace SCMCandidates

/-- Minimal SCM assumptions: just package your interventional-sheaf nerve. -/
def ofNerve (N : InterventionalSheaf V D) :
    SCMAssumptions (𝓦:=𝓦) (V:=V) (D:=D) :=
{ N_SCM := N }

end SCMCandidates

/-! ########################################
     (Optional) Back/Front-door descent stub
    ######################################## -/
namespace DescentCandidates

/-- Trivial “always true” descent instance:
    good for end-to-end compilation, replace with real proofs later. -/
def trivial (S : InterventionalSheaf V D) :
    CoverDescentStructure (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
{ identifiableFromPieces := True
, effectiveDescentOnCover := True
, descent_equiv := Iff.intro (fun _ => True.intro) (fun _ => True.intro)
, obs_cech_colimit := True
, obs_cech_colimit_proof := True.intro }

end DescentCandidates

end Interventional
