/-
  Interventional/Sites/AmbiguityWitness.lean

  Refines the sieve trick to a strengthened scenario for Prop. 7.
  Provides α,β natural transformations and global ambiguity theorem.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Interventional.FinalTheorems
import Interventional.NerveRealization  -- for `fiber`
import Interventional.DensityAdjunction  -- `Vcotensor`
import Interventional.Sites.SievesAndAmbiguity
import Interventional.DensityAdjunction

noncomputable section
open CategoryTheory Opposite Classical

universe u v w

namespace Interventional

@[simp] lemma Vcotensor_obj_map_apply'
    {𝓦 : Type u} [Category 𝓦] {V : 𝓦 ⥤ Type v}
    {B : Type v} {Zop Zop' : 𝓦ᵒᵖ} (f : Zop ⟶ Zop')
    (h : V.obj Zop.unop → B) (x : V.obj Zop'.unop) :
  (((Vcotensor (𝓦:=𝓦) (V:=V)).obj B).map f) h x
    = h (V.map f.unop x) := rfl


variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- A strengthened scenario for Prop. 7.

Compared to `AmbiguityScenario` (which encoded the *shape* of the sieve trick),
this packages the exact assumptions we need to construct characteristic-function
maps `α, β : F ⇒ V^{!*}(ULift Bool)` that disagree at the anchor `(i,c,x)`.

This strengthened version explicitly includes the "not_mem_id" requirement. -/
structure StrongAmbiguityScenario
    (S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D))
    {U W : 𝓦} (i : U ⟶ W) (c : V.obj U)
    (x : S.F.obj (op W))
    extends AmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x where
  /-- The identity arrow is not in the sieve (strengthening). -/
  not_mem_id : ¬ sieve.mem (𝟙 W)
  /-- Exact transport of “badness” along precomposition:
      `Bad` at `Z` for `z` iff `Bad` at `Z'` for `F(f)(z)`. -/
  pullback_exact :
    ∀ {Z Z' : 𝓦} (f : Z' ⟶ Z) (z : S.F.obj (op Z)),
      (∃ u : Z ⟶ W,    S.F.map u.op x = z               ∧ ¬ sieve.mem u) ↔
      (∃ u' : Z' ⟶ W,  S.F.map u'.op x = (S.F.map (f.op) z) ∧ ¬ sieve.mem u')


namespace StrongAmbiguityScenario

variable {V D}
variable {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
variable {U W : 𝓦} {i : U ⟶ W} {c : V.obj U}
variable {x : S.F.obj (op W)}
variable (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)

/-- "Bad" objects: those that witness the lack of goodness.

This is the same encoding as in the basic `AmbiguityScenario`. We have
`Bad A Z z` iff there exists `u : Z ⟶ W` such that `S.F.map u.op x = z`
but `u ∉ A.sieve`. -/
def Bad (Z : 𝓦) (z : S.F.obj (op Z)) : Prop :=
  ∃ u : Z ⟶ W, S.F.map u.op x = z ∧ ¬ A.sieve.mem u

/-- α : F ⇒ V^{!*}(ULift Bool) is constantly false. -/
def alpha
    {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
    {U W : 𝓦} {i : U ⟶ W} {c : V.obj U}
    (x : S.F.obj (op W))
    (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x) :
  S.F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj (ULift.{v} Bool) :=
{ app := fun Zop z => fun _ => ⟨false⟩,
  naturality := by intro Zop Zop' f; funext z v; rfl }

/-- β : F ⇒ V^{!*}(ULift Bool) indicates "badness" of z by a constant Bool. -/
def beta
    {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
    {U W : 𝓦} {i : U ⟶ W} {c : V.obj U}
    (x : S.F.obj (op W))
    (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x) :
  S.F ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj (ULift.{v} Bool) :=
by
  classical
  refine
  { app := ?app, naturality := ?nat } ;
  · intro Zop z
    exact fun _ =>
      if h : ∃ u : Zop.unop ⟶ W,
                S.F.map u.op x = z ∧ ¬ A.sieve.mem u
      then ⟨true⟩ else ⟨false⟩
  · intro Zop Zop' f
    funext z v
    -- packaged equivalence: Bad_Z z ↔ Bad_{Z'} (F(f) z)
    have hiff :=
      A.pullback_exact (f.unop) z   -- (f.unop).op = f
    -- dispatch on Bad at Z
    by_cases hZ :
      ∃ u : Zop.unop ⟶ W,
          S.F.map u.op x = z ∧ ¬ A.sieve.mem u
    · have hZ' :
        ∃ u' : Zop'.unop ⟶ W,
            S.F.map u'.op x = (S.F.map f z) ∧ ¬ A.sieve.mem u' :=
        hiff.mp hZ
      simp [hZ, hZ']
    · have hZ' :
        ¬ (∃ u' : Zop'.unop ⟶ W,
              S.F.map u'.op x = (S.F.map f z) ∧ ¬ A.sieve.mem u') :=
        by intro hb; exact hZ (hiff.mpr hb)
      simp [hZ, hZ']


/-- β computes as expected at an object and element when given a witness. -/
lemma beta_app_apply
    {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
    {U W : 𝓦} {i : U ⟶ W} {c : V.obj U}
    (x : S.F.obj (op W))
    (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)
    {Z : 𝓦} (z : S.F.obj (op Z)) (vz : V.obj Z)
    (hbad : Bad (V:=V) (D:=D) (S:=S) (i:=i) (c:=c) (x:=x) A Z z) :
  (beta (V:=V) (D:=D) x A).app (op Z) z vz = ⟨true⟩ := by
  -- Convert hbad to the existential form expected by beta definition
  have h : ∃ u, S.F.map u.op x = z ∧ ¬ A.sieve.mem u := hbad
  simp [beta, h]


/-- α and β disagree at (W, x) when V(W) is nonempty. -/
lemma alpha_beta_disagree_at_W
    {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
    {U W : 𝓦} {i : U ⟶ W} {c : V.obj U}
    (x : S.F.obj (op W))
    (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)
    (hVW : Nonempty (V.obj W)) :
  (alpha (V:=V) (D:=D) x A).app (op W) x ≠ (beta (V:=V) (D:=D) x A).app (op W) x := by
  classical
  -- Identity not in sieve ⇒ (W,x) is bad.
  have h_not_mem_id : ¬ A.sieve.mem (𝟙 W) := A.not_mem_id
  have p :
    Bad (V:=V) (D:=D) (S:=S) (i:=i) (c:=c) (x:=x) A W x :=
    ⟨𝟙 W, by simp, h_not_mem_id⟩
  intro h
  rcases hVW with ⟨vW⟩
  have hval :
    (alpha (V:=V) (D:=D) x A).app (op W) x vW =
    (beta (V:=V) (D:=D) x A).app (op W) x vW :=
    congrArg (fun (f : V.obj W → ULift.{v} Bool) => f vW) h
  have hx :
    (alpha (V:=V) (D:=D) x A).app (op W) x vW = (⟨false⟩ : ULift.{v} Bool) := by
    simp [alpha]
  have hy :
    (beta (V:=V) (D:=D) x A).app (op W) x vW = (⟨true⟩ : ULift.{v} Bool) := by
    exact beta_app_apply _ _ _ _ p
  have : false = true := by
    have : (⟨false⟩ : ULift.{v} Bool) = ⟨true⟩ := by simpa [hx, hy] using hval
    exact congrArg ULift.down this
  exact Bool.false_ne_true this

end StrongAmbiguityScenario

/-- **Global ambiguity (Prop. 7, parameterized).**

Given a strengthened ambiguity scenario at `(i,c,x)` and a nonempty `V(W)`,
there exist two distinct maps
`φ, ψ : (LanAlongYoneda V).obj S.F ⟶ ULift Bool`.

This is exactly the "characteristic-function" construction in the PDFs. -/
theorem ambiguity_exists_bool
    {S : Interventional.InterventionalSheaf (𝓦:=𝓦) (V:=V) (D:=D)}
    {U W : 𝓦} (i : U ⟶ W) (c : V.obj U)
    (x : S.F.obj (op W))
    (A : StrongAmbiguityScenario (𝓦:=𝓦) (V:=V) (D:=D) S i c x)
    (hVW : Nonempty (V.obj W))
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), Limits.HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
  ∃ φ ψ :
      (LanAlongYoneda (𝓦:=𝓦) (V:=V)).obj S.F ⟶ (ULift.{v} Bool),
    φ ≠ ψ :=
by
  classical
  -- transpose α, β via the density adjunction
  let α := StrongAmbiguityScenario.alpha (V:=V) (D:=D) x A
  let β := StrongAmbiguityScenario.beta  (V:=V) (D:=D) x A
  let φ := (densityHomEquiv (𝓦:=𝓦) (V:=V) S.F (ULift Bool)).symm α
  let ψ := (densityHomEquiv (𝓦:=𝓦) (V:=V) S.F (ULift Bool)).symm β
  refine ⟨φ, ψ, ?neq⟩
  intro h
  -- Apply the equivalence to both sides; we get α = β
  have hαβ : α = β := by
    have := congrArg (densityHomEquiv (𝓦:=𝓦) (V:=V) S.F (ULift Bool)) h
    simpa [φ, ψ] using this
  -- But α and β disagree at (W, x)
  have hneq :=
    StrongAmbiguityScenario.alpha_beta_disagree_at_W
      (𝓦:=𝓦) (V:=V) (D:=D) (S:=S)
      (U:=U) (W:=W) (i:=i) (c:=c) (x:=x) A hVW
  exact hneq (by simp [α, β, hαβ])

end Interventional
