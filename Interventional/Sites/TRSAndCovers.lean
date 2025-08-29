/-
  Interventional/Sites/TRSAndCovers.lean

  Site-level notions used by the TRS and back/front-door theorems:
  * atomic do-squares and a VK-on-critical-pairs interface;
  * compact cover + Čech packaging that pairs with Obs_colim_iso and the
    “determination by pieces” lemma you already have.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types
import Mathlib.Data.Finset.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Limits

import Interventional.DoSite
import Interventional.FinalTheorems
import Interventional.ObsColimitIso
import Interventional.DensityAdjunction
import Interventional.DescentDetermination
import Interventional.Sites.DoSiteTopology

noncomputable section
open CategoryTheory

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ### Atomic do-squares & VK for critical pairs -/

/-- An atomic do-square at a redex `i : U ⟶ W` with replacement `r : V(U)`. -/
structure AtomicDoSquare (W : 𝓦) where
  U : 𝓦
  i : U ⟶ W
  r : V.obj U
  j : D.clampObj i r ⟶ W := D.clampIncl i r

/-- Interface: VK property on critical pairs (pasted squares bicartesian in the slice).
We package the site-level statement as a `Prop` with a witness that it holds. -/
class VKCriticalPairs
    (𝓦 : Type u) [Category.{w} 𝓦]
    (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) where
  holds       : Prop
  holds_proof : holds
  -- note: keep this class independent of TRSStructure to avoid circular deps.

/-- A wrapper theorem: from `VKCriticalPairs` you can expose local confluence
as an assumption into your `TRSStructure` API.  (This keeps site/topos input
separate from the rewriting API proper.) -/
theorem vk_implies_local_confluence_from_site
  [VKCriticalPairs (𝓦:=𝓦) (V:=V) (D:=D)]
  [TRSStructure (V:=V) (D:=D)]
  (bridge : (VKCriticalPairs.holds (𝓦:=𝓦) (V:=V) (D:=D))
              → TRSStructure.VK (V:=V) (D:=D)) :
  TRSStructure.locallyConfluent (V:=V) (D:=D) :=
by
  -- Delegate to the abstract interface: once we have VK, TRS gives local confluence.
  apply Interventional.vk_implies_local_confluence (V:=V) (D:=D)
  -- Use the user-supplied bridge along with the packaged witness that VK holds on the site.
  exact bridge (VKCriticalPairs.holds_proof (𝓦:=𝓦) (V:=V) (D:=D))

/-! ### Compact finite covers and their Čech nerves (packaging) -/

/-- A finite cover of `W` as a list of monos (no ambient topology required). -/
structure FiniteMonoCover (W : 𝓦) where
  pieces : Finset (Σ (Z : 𝓦), Z ⟶ W)
  mono : ∀ (p : Σ Z, Z ⟶ W), p ∈ pieces → Mono p.2

/-- The equalizer object for a Čech pair (formal placeholder).
Provide it concretely in your application to use `determined_by_mono_into_Vcotensor`. -/
structure CechEqualizerData
    (F : 𝓦ᵒᵖ ⥤ Type v)
    (W : 𝓦) (cov : FiniteMonoCover (𝓦:=𝓦) W) where
  E : 𝓦ᵒᵖ ⥤ Type v
  ι : E ⟶ F
  [mono_ι : Mono ι]
  [epi_ι : Epi ι]

attribute [instance] CechEqualizerData.mono_ι
attribute [instance] CechEqualizerData.epi_ι

/-- **Determination by pieces (Set-friendly, pointwise surjectivity).**

If the Čech/equalizer comparison `E.ι : E ⟶ F` is *componentwise surjective*
(`∀ W, Function.Surjective (E.ι.app W)`), then precomposition with `E.ι`
is injective on natural maps into `V^{!*}B`.

This is the form that matches effective descent at an apex (or along a cover) in `Set`. -/
lemma nat_to_Vcotensor_determined_by_cover
  {F : 𝓦ᵒᵖ ⥤ Type v} {W : 𝓦}
  (cov : FiniteMonoCover (𝓦:=𝓦) W)
  (E : CechEqualizerData F W cov)
  (hSurj : ∀ (Wop : 𝓦ᵒᵖ), Function.Surjective (E.ι.app Wop))
  (B : Type v) :
  Function.Injective
    (fun (α : F ⟶ (Vcotensor 𝓦 V).obj B) => E.ι ≫ α) :=
by
  simpa using
    (Interventional.precompose_injective_pointwise_surj (𝓦:=𝓦) (V:=V)
      (ι := E.ι) (hSurj := hSurj) (B := B))

/-- Determination by pieces (epi variant).
If in your concrete setting the comparison `E.ι` is epi, you can use this
specialization. -/
lemma nat_to_Vcotensor_determined_by_cover_of_epi
  {F : 𝓦ᵒᵖ ⥤ Type v} {W : 𝓦}
  (cov : FiniteMonoCover (𝓦:=𝓦) W)
  (E : CechEqualizerData F W cov)
  (B : Type v) :
  Function.Injective
    (fun (α : F ⟶ (Vcotensor 𝓦 V).obj B) => E.ι ≫ α) :=
by
  simpa using
    (Interventional.precompose_injective_of_epi (𝓦:=𝓦) (V:=V)
      (ι := E.ι) (B := B))

/-- Čech colimit identification for `Obs = LanAlongYoneda V`, packaged for any small diagram.
Pair this with a concrete Čech diagram for your cover to recover the boxed statement in Thm. 10. -/
noncomputable def Obs_cech_colimit_iso
  {J : Type u} [SmallCategory J]
  (K : J ⥤ (𝓦ᵒᵖ ⥤ Type v))
  [∀ (N : 𝓦ᵒᵖ ⥤ Type v), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  [Limits.HasColimit K]
  [Limits.PreservesColimit K (LanAlongYoneda V)] :
  (LanAlongYoneda V).obj (Limits.colimit K)
    ≅ Limits.colimit (K ⋙ LanAlongYoneda V) :=
Interventional.Obs_colim_iso (𝓦:=𝓦) (V:=V) K

/-- **Wire-up:** Apex-isomorphism → surjectivity helper.
If effective descent states "the comparison F(W) → Čech equalizer is an isomorphism" at an apex W,
this extracts the surjectivity needed for `nat_component_on_W_determined_by_cover`. -/
lemma cech_comparison_component_surjective
  {F : 𝓦ᵒᵖ ⥤ Type v} {W : 𝓦}
  (cov : FiniteMonoCover (𝓦:=𝓦) W)
  (E : CechEqualizerData F W cov)
  (hIsoW : Function.Bijective (E.ι.app (Opposite.op W))) :
  Function.Surjective (E.ι.app (Opposite.op W)) :=
hIsoW.surjective

end Interventional
