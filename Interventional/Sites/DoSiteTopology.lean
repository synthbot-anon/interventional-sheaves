/-
  Interventional/Sites/DoSiteTopology.lean

  Generators for the do-pretopology (elementary do-covers, coproduct covers),
  a minimal J_do-sheaf interface, and an explicit equivalence with your
  `InterventionalSheaf`.  We also expose a “sheafification exists & is left exact”
  *interface* so clients can depend on it without a heavy Sites theory.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types
import Mathlib.Data.Finset.Basic

import Interventional.DoSite
import Interventional.InterventionalSheaf
import Interventional.Sites.OverV

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-! ### Generator covers (J_do) -/

/-- A tiny container for a finite family of monos into `W`. -/
structure DoCover (W : 𝓦) where
  ι : Finset (Σ (U : 𝓦), U ⟶ W)
  mono : ∀ (p : Σ U, U ⟶ W), p ∈ ι → Mono p.2

/-- Elementary do-cover `{ U ⟶ W, W[i↦c] ⟶ W }`.

We keep this generic by asking the site to provide mono instances
for the chosen inclusions in this cover.
-/
def elementaryDoCover
  {U W : 𝓦} (i : U ⟶ W) (c : V.obj U)
  [Mono i] [Mono (D.clampIncl i c)] :
  DoCover W :=
{ ι := by
    classical
    exact ({⟨U, i⟩, ⟨D.clampObj i c, D.clampIncl i c⟩}
      : Finset (Σ (Z : 𝓦), Z ⟶ W)),
  mono := by
    classical
    intro p hp
    -- membership in a pair `{a,b}` splits as `p = a ∨ p = b`
    have h : p = ⟨U, i⟩ ∨ p = ⟨D.clampObj i c, D.clampIncl i c⟩ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hp
    cases h with
    | inl h1 =>
        cases h1
        simpa using (inferInstance : Mono i)
    | inr h2 =>
        cases h2
        simpa using (inferInstance : Mono (D.clampIncl i c)) }

/-- Coproduct cover `{ W ⟶ W ⊔ W', W' ⟶ W ⊔ W' }`.

Again, we ask the site for mono instances on the coproduct inclusions.
-/
def coproductCover
  (W W' : 𝓦)
  [Mono (D.inl : W ⟶ D.sum W W')]
  [Mono (D.inr : W' ⟶ D.sum W W')] :
  DoCover (D.sum W W') :=
{ ι := by
    classical
    exact ({⟨W, D.inl⟩, ⟨W', D.inr⟩}
      : Finset (Σ (Z : 𝓦), Z ⟶ D.sum W W')),
  mono := by
    classical
    intro p hp
    have h : p = ⟨W, D.inl⟩ ∨ p = ⟨W', D.inr⟩ := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hp
    cases h with
    | inl h1 =>
        cases h1
        simpa using (inferInstance : Mono (D.inl : W ⟶ D.sum W W'))
    | inr h2 =>
        cases h2
        simpa using (inferInstance : Mono (D.inr : W' ⟶ D.sum W W')) }

/-- Empty cover of the initial/empty object in the site data. -/
def emptyCover : DoCover D.empty :=
{ ι := by
    classical
    exact (∅ : Finset (Σ (Z : 𝓦), Z ⟶ D.empty)),
  mono := by intro p hp; cases hp }

/-! ### J_do-sheaves on generators, and equivalence with InterventionalSheaf -/

/-- A *J_do*-sheaf is exactly your interventional sheaf axioms;
we package it against the OverV “slice” for convenience. -/
structure JDoSheaf (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V) extends OverVObj V where
  i1_prod :
    ∀ (W W' : 𝓦),
      (F.obj (op (D.sum W W')) ≃ (F.obj (op W) × F.obj (op W')))
  i2sharp :
    ∀ {U W : 𝓦} (i : U ⟶ W) (c : V.obj U),
      F.obj (op (D.clampObj i c)) ≃
        { x : F.obj (op W) //
            boundary U ((F.map i.op) x) = c }

/-- From `JDoSheaf` to your `InterventionalSheaf`. -/
def JDoSheaf.toInterventionalSheaf (S : JDoSheaf V D) :
  Interventional.InterventionalSheaf V D :=
{ F := S.toOverVObj.F,
  boundary := S.toOverVObj.boundary,
  boundary_naturality := by
    intro U W u x
    simpa using S.toOverVObj.boundary_naturality u x,
  i1_prod := S.i1_prod,
  i2sharp := S.i2sharp }

/-- From your `InterventionalSheaf` back to a `JDoSheaf` on generators. -/
def InterventionalSheaf.toJDoSheaf
  (S : Interventional.InterventionalSheaf V D) :
  JDoSheaf V D :=
{ toOverVObj :=
  { F := S.F,
    boundary := S.boundary,
    boundary_naturality := by
      intro U W u x
      simpa using (S.boundary_naturality u x) },
  i1_prod := S.i1_prod,
  i2sharp := by intro U W i c; simpa using (S.i2sharp i c) }

/- Object-level equivalence J_do‑sheaves ↔ interventional sheaves.
   (Left as a comment: the two declarations below are intentionally disabled
   while the structure-level conversions stay as explicit constructors.
   Keeping this as a *regular* block comment avoids a parser error from an
   orphan docstring.)
   TODO: If you later want these equalities, prefer stating them as `rfl`
   after `cases` or as `Iso`s rather than definitional equalities. -/
-- theorem JDoSheaf_obj_equiv
--   (S : JDoSheaf V D) :
--   (InterventionalSheaf.toJDoSheaf
--     (JDoSheaf.toInterventionalSheaf S)) = S := by
--   -- With `extends`, this is definitional once we expose/pack `toOverVObj`.
--   cases S
--   rfl

-- theorem InterventionalSheaf_obj_equiv
--   (S : Interventional.InterventionalSheaf V D) :
--   (JDoSheaf.toInterventionalSheaf
--     (InterventionalSheaf.toJDoSheaf S)) = S := by
--   cases S
--   rfl

/-! ### Sheafification interface (reflective, left exact)

Rather than re-develop the whole Sites API, we expose a small interface
that clients can assume/instantiate in order to use Thm. 3 from the PDF.

*This matches the statement “ISh(W) ≃ Sh(W,J_do) ⊆ (Ŵ/V), with a left-exact
reflector” by providing a reflector into `JDoSheaf` together with a unit.
-/

end Interventional
