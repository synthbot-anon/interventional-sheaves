/-
  Interventional/DescentDetermination.lean

  Correct injectivity lemmas for "restriction along ι" on Nat(–, V^{!*}B).
  IMPORTANT: precomposition is injective when ι is an EPI (left-cancellable),
  or, in `Type`, pointwise SURJECTIVE — not when ι is merely mono.

  These lemmas match how determination-by-pieces is used in the PDFs:
  apply the right adjoint `V^{!*}` to descent equalizers and then use
  the appropriate cancellability.  (See Props. 6 & Thm. 10.)
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Interventional.NerveRealization  -- for Vcotensor

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v)

/-- If `ι` is epi (hence left-cancellable), then
    precomposition with `ι` is injective on `Nat(F, V^{!*}B)`. -/
lemma precompose_injective_of_epi
  {E F : 𝓦ᵒᵖ ⥤ Type v} (ι : E ⟶ F) [Epi ι]
  {B : Type v} :
  Function.Injective
    (fun (α : F ⟶ (Vcotensor 𝓦 V).obj B) => ι ≫ α) :=
by
  intro α β h
  -- `cancel_epi` is the correct direction for epis (left-cancellable).
  simpa using (cancel_epi ι).1 h

/-- Pointwise (componentwise) surjectivity also suffices in `Type`. -/
lemma precompose_injective_pointwise_surj
  {E F : 𝓦ᵒᵖ ⥤ Type v} (ι : E ⟶ F)
  (hSurj : ∀ (W : 𝓦ᵒᵖ), Function.Surjective (ι.app W))
  {B : Type v} :
  Function.Injective
    (fun (α : F ⟶ (Vcotensor 𝓦 V).obj B) => ι ≫ α) :=
by
  intro α β h
  ext W x
  -- Evaluate the equality componentwise and then at a preimage of `x`.
  have hW :=
    congrArg (fun (η : E ⟶ (Vcotensor 𝓦 V).obj B) => η.app W) h
  obtain ⟨y, rfl⟩ := hSurj W x
  -- Now evaluate both sides at `y` and unfold the composite component.
  have eval := congrArg (fun (f : E.obj W → ((Vcotensor 𝓦 V).obj B).obj W) => f y) hW
  simpa [NatTrans.comp_app] using eval

end Interventional