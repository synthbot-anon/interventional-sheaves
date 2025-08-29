/-
  Examples/SmokeTests.lean
-/
import Interventional.FinalTheorems
import Interventional.CandidateInstances  -- your file with UnitCot + candidates
import Interventional.ADInstances  -- Import the bridge instances
import Interventional.TRSInstances

noncomputable section
open CategoryTheory Interventional


universe u v w
namespace Examples

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : Interventional.DoSystem 𝓦 V)
variable (N : Interventional.InterventionalSheaf V D)

section AD
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable {V : 𝓦 ⥤ Type v} {D : Interventional.DoSystem 𝓦 V}
  variable {N : Interventional.InterventionalSheaf V D}
  
  -- Create ADAssumptions instance as a def (need to specify all parameters)
  noncomputable def adAssumptions : Interventional.ADAssumptions 𝓦 V D :=
    @Interventional.ADCandidates.unitAssumptions 𝓦 _ V D N
  
  -- Manually apply the bridge to get ADStructure
  noncomputable def adStructure : Interventional.ADStructure 𝓦 V D :=
    @Interventional.ADAssumptions.toStructure 𝓦 _ V D (@adAssumptions 𝓦 _ V D N)
  
  -- Check that it works
  #check (adStructure : Interventional.ADStructure 𝓦 V D)
  #check @Interventional.reverse_mode_unique 𝓦 _ V D adStructure
end AD

section AD_from_eta
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable {V : 𝓦 ⥤ Type v} {D : Interventional.DoSystem 𝓦 V}
  variable {N : Interventional.InterventionalSheaf V D}
  -- η requires this coend to exist:
  variable [Limits.HasCoend (Interventional.H (𝓦:=𝓦) (V:=V) N.F)]

  -- Build the concrete ADStructure from η + (trivial) uniqueness
  noncomputable def adStructure_eta_eq : Interventional.ADStructure 𝓦 V D :=
    @Interventional.AD.of_eta 𝓦 _ V D N _ 
      (fun g => g = @Interventional.AD.eta 𝓦 _ V D N _)
      rfl
      (by intro g₁ g₂ h₁ h₂; exact h₁.trans h₂.symm)

  -- Sanity checks:
  #check (adStructure_eta_eq : Interventional.ADStructure 𝓦 V D)
  #check @Interventional.reverse_mode_unique 𝓦 _ V D adStructure_eta_eq
end AD_from_eta

section TRS
  variable {𝓦 : Type u} [Category.{w} 𝓦]
  variable {V : 𝓦 ⥤ Type v} {D : Interventional.DoSystem 𝓦 V}
  variable {N : Interventional.InterventionalSheaf V D}
  
  -- Create TRSAssumptions instance as a def (need to specify all parameters)
  noncomputable def trsAssumptions : Interventional.TRSAssumptions 𝓦 V D :=
    @Interventional.TRSCandidates.trivialAssumptions 𝓦 _ V D N
  
  -- Manually apply the bridge to get TRSStructure
  noncomputable def trsStructure : Interventional.TRSStructure 𝓦 V D :=
    @Interventional.TRSAssumptions.toStructure 𝓦 _ V D (@trsAssumptions 𝓦 _ V D N)
  
  -- Check that it works
  #check (trsStructure : Interventional.TRSStructure 𝓦 V D)
  #check @Interventional.vk_implies_local_confluence 𝓦 _ V D trsStructure
  #check @Interventional.termination_and_local_confluence_implies_confluence 𝓦 _ V D trsStructure
end TRS


section Descent
  -- this one is a structure class, so install it directly
  local instance : Interventional.CoverDescentStructure (𝓦:=𝓦) (V:=V) (D:=D) (S:=N) :=
    Interventional.DescentCandidates.trivial (𝓦:=𝓦) (V:=V) (D:=D) N
  #check Interventional.descent_equiv (V:=V) (D:=D) (S:=N)
  #check Interventional.obs_colimit_over_cech (V:=V) (D:=D) (S:=N)
end Descent

section SCM
  #check Interventional.SCMAssumptions.master_factorization (𝓦:=𝓦) (V:=V) (D:=D)
  #check Interventional.SCMAssumptions.unit_at_SCM (𝓦:=𝓦) (V:=V) (D:=D)
end SCM

end Examples