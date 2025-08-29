/-
  inspection/verify_descent_theorems.lean

  Verification of the back/front door descent theorems.
-/

import Interventional.FinalTheorems
import Interventional.CandidateInstances

noncomputable section
open CategoryTheory Interventional

universe u v w
namespace Test

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)
variable (S : InterventionalSheaf V D)

#print descent_equiv
#print obs_colimit_over_cech

section
  -- Install a concrete (trivial) instance so type-class search can find it:
  local instance : CoverDescentStructure (𝓦:=𝓦) (V:=V) (D:=D) (S:=S) :=
    DescentCandidates.trivial (𝓦:=𝓦) (V:=V) (D:=D) S

  -- Now the theorems check cleanly:
  #check descent_equiv (V:=V) (D:=D) (S:=S)
  #check obs_colimit_over_cech (V:=V) (D:=D) (S:=S)

  -- Shape checks
  #check (descent_equiv (V:=V) (D:=D) (S:=S) :
          CoverDescentStructure.identifiableFromPieces (V:=V) (D:=D) (S:=S) ↔
          CoverDescentStructure.effectiveDescentOnCover (V:=V) (D:=D) (S:=S))
  #check (obs_colimit_over_cech (V:=V) (D:=D) (S:=S) :
          CoverDescentStructure.obs_cech_colimit (V:=V) (D:=D) (S:=S))

  -- Usability
  example :
    CoverDescentStructure.identifiableFromPieces (V:=V) (D:=D) (S:=S) ↔
    CoverDescentStructure.effectiveDescentOnCover (V:=V) (D:=D) (S:=S) :=
    descent_equiv (V:=V) (D:=D) (S:=S)

  example :
    CoverDescentStructure.obs_cech_colimit (V:=V) (D:=D) (S:=S) :=
    obs_colimit_over_cech (V:=V) (D:=D) (S:=S)

  -- Axioms
  #print axioms descent_equiv
  #print axioms obs_colimit_over_cech
end

end Test

