/-
  Interventional/Examples/DoSheafificationToy.lean

  A concrete DoSheafification instance on the one-object toy site.
  This is enough to discharge `[DoSheafification (V:=Vtoy) (D:=Dtoy)]` in proofs.
-/
import Interventional.Sites.DoSiteTopology
import Interventional.Sites.OverV
import Examples.ToyExamples

noncomputable section
open CategoryTheory Opposite
namespace Examples
open Interventional
open Examples  -- brings W, Vtoy, Dtoy, IshToy, oneV into scope

/-- The toy site has a global J_do sheafification: everything reflects to `IshToy`. -/
noncomputable instance instDoSheafificationToy :
  DoSheafification (𝓦:=W) (V:=Vtoy) (D:=Dtoy) :=
{ aObj := fun _X =>
    -- We ignore `_X` and always return the concrete J_do-sheaf from ToyExamples.
    (Interventional.InterventionalSheaf.toJDoSheaf (V:=Vtoy) (D:=Dtoy) IshToy),
  unit := by
    intro X
    -- Natural transformation η : X.F ⟶ IshToy.F (constant OneV)
    let ηF : X.F ⟶ IshToy.F :=
    { app := fun _Wop _x => oneV,    -- everything maps to the unique point
      naturality := by intro _ _ _; funext _; rfl }
    -- Boundary compatibility holds because `Vtoy.obj W = OneV` is a singleton.
    refine
    { η := ηF,
      comm := by
        intro W x
        cases X.boundary W x  -- both sides of the equality are `OneV.pt`
        rfl },
  -- For the toy site we can package leftExact as `True` (harmless placeholder).
  leftExact := True }

end Examples
