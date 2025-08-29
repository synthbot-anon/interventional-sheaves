/-
  Interventional/DescentDeterminationLocal.lean

  Componentwise (at a chosen apex W) injectivity for
  α,β : F ⟶ V^{!*}B from a Čech/equalizer comparison at W.

  This is the exact shape used in the PDFs (Prop. 6): after applying the
  right adjoint V^{!*}, agreement on pieces forces agreement at W.

  Key point: we do *not* require Epi ι globally.  It suffices that the apex
  component ι.app (op W) is surjective (e.g. an isomorphism at W), which is
  exactly what “effective descent” gives at W in Set.  Cf. Prop. 6 in the PDFs.
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Interventional.NerveRealization   -- for Vcotensor
import Interventional.Sites.TRSAndCovers -- for FiniteMonoCover & CechEqualizerData

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional
variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- **Componentwise precomposition injectivity at an apex.**

If the Čech/equalizer comparison `ι : E ⟶ F` is *surjective at a chosen apex* `W`,
then two natural maps `α, β : F ⟶ V^{!*}B` that agree after precomposition with `ι`
at the apex W must agree *at component `W`*.  

This is a weaker but more useful version of global injectivity. -/
lemma precompose_component_injective_of_surj_at
  {E F : 𝓦ᵒᵖ ⥤ Type v} (ι : E ⟶ F) (W : 𝓦)
  (hSurjW : Function.Surjective (ι.app (Opposite.op W)))
  {B : Type v} (α β : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B)
  (hEq : (ι ≫ α).app (Opposite.op W) = (ι ≫ β).app (Opposite.op W)) :
  α.app (Opposite.op W) = β.app (Opposite.op W) :=
by
  -- We need to show: α.app (Opposite.op W) = β.app (Opposite.op W)
  funext x
  -- For any x : F.obj (Opposite.op W), find a preimage e : E.obj (Opposite.op W) with ι.app (Opposite.op W) e = x
  rcases hSurjW x with ⟨e, he⟩
  -- Use the equality assumption: (ι ≫ α).app (Opposite.op W) = (ι ≫ β).app (Opposite.op W)
  have h_comp := congrArg (· e) hEq
  -- Unfold composition and use he: ι.app (Opposite.op W) e = x
  simpa [NatTrans.comp_app, he] using h_comp

/-- **Determination-on-`W` from packaged Čech data.**

If a `CechEqualizerData` package is given for the apex `W`, and the comparison
component `ι.app (op W)` is surjective (e.g. an isomorphism at `W`, as in effective
descent in `Set`), then α|₍W₎ is determined by its composite with `ι` (i.e. by its
values on the Čech pieces). -/
lemma nat_component_on_W_determined_by_cover
  {F : 𝓦ᵒᵖ ⥤ Type v} {W : 𝓦}
  (cov : FiniteMonoCover (𝓦:=𝓦) W)
  (E : CechEqualizerData F W cov)
  (hSurjW : Function.Surjective (E.ι.app (Opposite.op W)))  -- holds e.g. if ι.app is an iso
  {B : Type v} (α β : F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B)
  (hEq : (E.ι ≫ α).app (Opposite.op W) = (E.ι ≫ β).app (Opposite.op W)) :
  α.app (Opposite.op W) = β.app (Opposite.op W) :=
precompose_component_injective_of_surj_at (V:=V) E.ι W hSurjW α β hEq

end Interventional
