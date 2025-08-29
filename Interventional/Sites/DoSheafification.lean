import Interventional.Sites.OverV
import Interventional.Sites.DoSiteTopology

noncomputable section
universe u v w
open CategoryTheory Opposite
namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- *Interface* for J_do-sheafification: a reflector into `JDoSheaf` which is left exact. -/
class DoSheafification where
  /-- Object map of the reflector `(Ŵ/V) ⥤ JDoSheaf`. -/
  aObj :
    OverVObj V → JDoSheaf V D
  /-- Unit of the reflection (in the OverV slice). -/
  unit :
    ∀ (X : OverVObj V),
      OverVObj.Hom X
        { F := (aObj X).F, boundary := (aObj X).boundary,
          boundary_naturality := (aObj X).boundary_naturality }
  /-- Left exactness of the reflector (packaged as a Prop; clients can instantiate). -/
  leftExact : Prop

/-- If `X` is *already* a `JDoSheaf`, the "sheafification" can be the identity. -/
def identitySheafify (S : JDoSheaf V D) : JDoSheaf V D := S

/-- Identity unit (only meaningful when you already have a `JDoSheaf`). -/
def identityUnit
  (S : JDoSheaf V D) :
  OverVObj.Hom S.toOverVObj
    { F := S.F, boundary := S.boundary, boundary_naturality := S.boundary_naturality } :=
{ η := 𝟙 S.F,
  comm := by
    intro W x
    simpa }

end Interventional
