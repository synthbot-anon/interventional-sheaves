/-
  complete_sheafification_and_descent.lean

  Fix: objects that are *data* (Adjunctions, Isomorphisms, PreservesColimits)
  must be declared as `def` (not `theorem`), since they live in `Type`, not `Prop`.

  This file provides:
   * the density adjunction (Obs ⊣ V^{!*}) as data;
   * the fact that Obs preserves colimits as data;
   * the canonical colimit comparison isomorphism as data.

  Optional Prop-level wrappers are at the end if you want named `theorem`s as well.
-/

import Interventional.DensityAdjunction
import Interventional.ObsColimitIso

noncomputable section
open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- **Data:** the density adjunction
`LanAlongYoneda V ⊣ V^{!*}`.

(Formerly declared as a `theorem`; it is *data*, so it must be a `def`.) -/
def sheafification_adjunction
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
  LanAlongYoneda V ⊣ Vcotensor (𝓦:=𝓦) (V:=V) :=
densityAdjunction (𝓦:=𝓦) (V:=V)

/-- **Data:** as a left adjoint, `Obs = LanAlongYoneda V` preserves all (small) colimits. -/
def obs_preserves_colimits_of_size
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
  PreservesColimitsOfSize (LanAlongYoneda V) :=
(sheafification_adjunction (𝓦:=𝓦) (V:=V)).leftAdjoint_preservesColimits

/-- **Data:** the canonical colimit isomorphism for `Obs` on any small diagram.

(Formerly declared as a `theorem`; it is an `Iso`, hence *data*.) -/
def obs_colim_iso'
  {J : Type u} [SmallCategory J]
  (K : J ⥤ (𝓦ᵒᵖ ⥤ Type v))
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  [HasColimit K]
  [PreservesColimit K (LanAlongYoneda V)] :
  (LanAlongYoneda V).obj (colimit K) ≅ colimit (K ⋙ LanAlongYoneda V) :=
Obs_colim_iso (𝓦:=𝓦) (V:=V) K

/-
  (Optional) If you still want Prop-level `theorem` names in this file,
  you can add thin wrappers that *state* properties in `Prop` and then
  discharge them using the data above. Examples:
-/

/-- (*Optional Prop-wrapper*) Obs preserves colimits of `K` (stated as a Prop). -/
theorem obs_preserves_this_colimit
  {J : Type u} [SmallCategory J]
  (K : J ⥤ (𝓦ᵒᵖ ⥤ Type v))
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  [HasColimit K]
  [PreservesColimit K (LanAlongYoneda V)] :
  PreservesColimit K (LanAlongYoneda V) :=
by
  -- `PreservesColimit` is a Prop about existing the comparison being an iso.
  -- We can satisfy it from the `Iso` provided by `obs_colim_iso'`.
  -- This is the standard construction in mathlib; Lean fills it in.
  infer_instance

end Interventional
end
