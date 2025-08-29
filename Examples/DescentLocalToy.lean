/-
  Interventional/Examples/DescentLocalToy.lean

  Demo: apply the componentwise determination lemma at the unique apex W
  in the one-object toy site.  We take the identity comparison ι : F ⟶ F,
  so the “surjectivity at W” hypothesis is immediate.
-/

import Examples.ToyExamples
import Interventional.Sites.TRSAndCovers
import Interventional.DescentDeterminationLocal

noncomputable section
open CategoryTheory Opposite

universe v

namespace Examples
open Interventional

-- In this namespace, ToyExamples already declares:
--   W     : Type := One0
--   Vtoy  : W ⥤ Type v
--   Dtoy  : DoSystem W Vtoy
--   IshToy: InterventionalSheaf Vtoy Dtoy
-- and a Category instance on W.

notation "⋆" => Examples.One0.star

/-- A trivial finite cover of the apex (empty set of pieces). -/
def covToy : Interventional.FiniteMonoCover (𝓦:=W) ⋆ :=
{ pieces := (∅ : Finset (Σ (Z : W), Z ⟶ ⋆)),
  mono := by intro p hp; cases hp }

/-- Identity Čech comparison packaged as `CechEqualizerData` at the apex. -/
def Ecmp :
  Interventional.CechEqualizerData (IshToy.F) ⋆ covToy :=
{ E := IshToy.F,
  ι := 𝟙 _ }

/-- Surjectivity of the identity component at the apex. -/
lemma surj_id_at_apex :
  Function.Surjective ((Ecmp).ι.app (op ⋆)) :=
by intro x; exact ⟨x, rfl⟩

/-- **Toy local determination at W.**

If two natural maps α,β agree after precomposition with the identity comparison
(at component W), then they agree at W.  This is just
`nat_component_on_W_determined_by_cover` specialized. -/
theorem toy_component_determined_at_W
  {B : Type v}
  (α β : IshToy.F ⟶ (Vcotensor (𝓦:=W) (V:=Vtoy)).obj B)
  (hW : ((Ecmp).ι ≫ α).app (op ⋆) = ((Ecmp).ι ≫ β).app (op ⋆)) :
  α.app (op ⋆) = β.app (op ⋆) :=
by
  -- In the toy site, Ecmp.ι is literally the identity.
  -- So `((Ecmp).ι ≫ α).app = α.app` and same for β.
  -- The hypothesis `hW` is precisely the desired equality.
  simpa [Ecmp, NatTrans.comp_app] using hW

end Examples
