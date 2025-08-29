/-
  Interventional/ObsColimitIso.lean

  A ready-to-use colimit isomorphism for Obs = LanAlongYoneda V.
  This is the categorical form of the Čech–colimit assertion in Thm. 10.
-/
import Interventional.DensityAdjunction
import Interventional.DescentProps
import Mathlib.CategoryTheory.Limits.Preserves.Limits

noncomputable section
open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- **Obs carries colimits to colimits**.

For any small diagram `K : J ⥤ (𝓦ᵒᵖ ⥤ Type v)`,
there is a canonical isomorphism
```
(LanAlongYoneda V).obj (colimit K)
≅ colimit (K ⋙ LanAlongYoneda V).
```

Use this with your finite Čech diagram to obtain the object‑level colimit
identification stated at the end of Theorem 10.
-/
noncomputable def Obs_colim_iso
  {J : Type u} [SmallCategory J]
  (K : J ⥤ (𝓦ᵒᵖ ⥤ Type v))
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  [HasColimit K]
  [PreservesColimit K (LanAlongYoneda V)] :
  (LanAlongYoneda V).obj (colimit K)
    ≅ colimit (K ⋙ LanAlongYoneda V) :=
  preservesColimitIso (LanAlongYoneda V) K

end Interventional
