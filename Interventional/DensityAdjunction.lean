/-
  Density adjunction along Yoneda — Lean 4 + mathlib (2025‑08‑19 API)
  Lean: 4.23.0-rc2
  mathlib: 26144eba0d
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Types
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Interventional.NerveRealization

noncomputable section
open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]

/-! ## The curried bifunctor for the coend: `H V N : 𝓦ᵒᵖ ⥤ 𝓦 ⥤ Type v` -/

noncomputable def H (V : 𝓦 ⥤ Type v)
    (N : 𝓦ᵒᵖ ⥤ Type v) : 𝓦ᵒᵖ ⥤ 𝓦 ⥤ Type v :=
{ obj := fun Wop =>
  { obj := fun W => N.obj Wop × V.obj W,
    map := by
      intro W W' f p
      exact (p.1, V.map f p.2),
    map_id := by
      intro W; funext p; cases p; simp,
    map_comp := by
      intro X Y Z f g; funext p; cases p; simp },
  map := by
    intro Wop Wop' g
    exact
    { app := (fun W p => (N.map g p.1, p.2)),
      naturality := by
        intro W W' f; funext p; cases p; simp },
  map_id := by
    intro Wop; ext W p <;> simp,
  map_comp := by
    intro Wop Wop' Wop'' g h; ext W p <;> simp }

/-! ## A name for the object `(Lan_y V)N` and the cotensor right adjoint -/

noncomputable abbrev Obs
    (V : 𝓦 ⥤ Type v) (N : 𝓦ᵒᵖ ⥤ Type v)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N)] : Type v :=
  coend (H (𝓦:=𝓦) (V:=V) N)

/-! ## Density Hom‑equivalence: `Lan_y V ⊣ V^{!*}` (as an explicit equivalence) -/

noncomputable def densityHomEquiv
    (V : 𝓦 ⥤ Type v)
    (N : 𝓦ᵒᵖ ⥤ Type v) (B : Type v)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
    ((Obs (𝓦:=𝓦) (V:=V) N) ⟶ B) ≃
      (N ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B) :=
by
  classical
  refine ⟨?toFun, ?invFun, ?left_inv, ?right_inv⟩
  · -- toFun : φ ↦ α
    intro φ
    exact
    { app := fun Wop x =>
        fun v => φ ((coend.ι (H V N) (Wop.unop)) (x, v)),
      naturality := by
        intro Wop Wop' g
        funext x v
        have := congrArg (fun k => φ (k (x, v)))
          (coend.condition (H V N) g.unop)
        simpa using this }
  · -- invFun : α ↦ φ using `coend.desc`
    intro α
    refine
      coend.desc
        (fun W p => (α.app (op W)) p.1 p.2)
        ?_
    intro W W' f
    funext p
    rcases p with ⟨x, v⟩
    have h := α.naturality f.op
    have h' :=
      congrArg (fun (k : N.obj (op W') → (V.obj W → B)) => k x) h
    have h'' := congrArg (fun (k : V.obj W → B) => k v) h'
    simpa using h''
  · -- left inverse
    intro φ
    apply coend.hom_ext
    intro W
    funext p
    rcases p with ⟨x, v⟩
    let f :
        ∀ W, (N.obj (op W) × V.obj W) → B :=
      fun W q => φ ((coend.ι (H V N) W) q)
    have hf :
      ∀ ⦃i j : 𝓦⦄ (g : i ⟶ j),
        ((H V N).map g.op).app i ≫ f i
          =
        ((H V N).obj (op j)).map g ≫ f j :=
    by
      intro i j g
      funext q
      rcases q with ⟨xi, vi⟩
      have hcond :
          ((H V N).map g.op).app i ≫ coend.ι (H V N) i
            =
          ((H V N).obj (op j)).map g ≫ coend.ι (H V N) j :=
        by simpa using (coend.condition (H V N) g)
      have hcond' := congrArg (fun k => (φ ∘ k) (xi, vi)) hcond
      simpa [f, Function.comp] using hcond'
    have h :=
      congrArg (fun k => k (x, v))
        (coend.ι_desc
          (F := H V N)
          (f := f)
          (hf := hf)
          (j := W))
    simpa [f] using h
  · -- right inverse
    intro α
    ext Wop x
    funext v
    let f :
        ∀ W, (N.obj (op W) × V.obj W) → B :=
      fun W p => α.app (op W) p.1 p.2
    have hf :
      ∀ ⦃i j : 𝓦⦄ (g : i ⟶ j),
        ((H V N).map g.op).app i ≫ f i
          =
        ((H V N).obj (op j)).map g ≫ f j :=
    by
      intro i j g
      funext p
      rcases p with ⟨x', v'⟩
      have h := α.naturality g.op
      have h' := congrArg (fun (k : N.obj (op j) → (V.obj i → B)) => k x') h
      have h'' := congrArg (fun (k : V.obj i → B) => k v') h'
      simpa [Vcotensor, f] using h''
    have h :=
      congrArg (fun k => k (x, v))
        (coend.ι_desc
          (F := H V N)
          (f := f)
          (hf := hf)
          (j := Wop.unop))
    simpa [f] using h

/-! ## Handy abbreviation and the unit used in AD corollaries -/

noncomputable def master_factorization
    (V : 𝓦 ⥤ Type v) (N : 𝓦ᵒᵖ ⥤ Type v) (B : Type v)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
    ((Obs (𝓦:=𝓦) (V:=V) N) ⟶ B) ≃
      (N ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj B) :=
  densityHomEquiv (𝓦:=𝓦) (V:=V) N B

noncomputable def eta_N
    (V : 𝓦 ⥤ Type v) (N : 𝓦ᵒᵖ ⥤ Type v)
    [HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
    N ⟶ (Vcotensor (𝓦:=𝓦) (V:=V)).obj (Obs (𝓦:=𝓦) (V:=V) N) :=
  (densityHomEquiv (𝓦:=𝓦) (V:=V) N (Obs (𝓦:=𝓦) (V:=V) N)) id

/-! ### Functoriality in `N`: `LanAlongYoneda V` -/

noncomputable def Hmap (V : 𝓦 ⥤ Type v)
    {N N' : 𝓦ᵒᵖ ⥤ Type v} (α : N ⟶ N') :
    H (𝓦:=𝓦) (V:=V) N ⟶ H (𝓦:=𝓦) (V:=V) N' :=
{ app := fun Wop =>
  { app := fun W (p : N.obj Wop × V.obj W) =>
      (α.app Wop p.1, p.2),
    naturality := by
      intro W W' f; funext p; cases p with | mk x v =>
      simp [H] },
  naturality := by
    intro Wop Wop' g
    ext W p
    rcases p with ⟨x, v⟩
    have hx :
      α.app Wop' ((N.map g) x) = (N'.map g) (α.app Wop x) := by
      simpa using congrArg (fun k => k x) (α.naturality g)
    simpa [H] using congrArg (fun a => (a, v)) hx }

/-- The map for the coend-based left Kan extension along Yoneda. -/
noncomputable def LanMap
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    {N N' : 𝓦ᵒᵖ ⥤ Type v} (α : N ⟶ N') :
  coend (H (𝓦:=𝓦) (V:=V) N) ⟶ coend (H (𝓦:=𝓦) (V:=V) N') :=
coend.desc
  (fun W (p : N.obj (op W) × V.obj W) =>
    coend.ι (H (𝓦:=𝓦) (V:=V) N') W ((α.app (op W)) p.1, p.2))
  (by
    intro i j f; funext p; rcases p with ⟨x, v⟩
    have hα :
      α.app (op i) ((N.map f.op) x)
        = (N'.map f.op) ((α.app (op j)) x) := by
      simpa using
        congrArg (fun (k : N.obj (op j) → N'.obj (op i)) => k x)
                 (α.naturality f.op)
    have hcond :
      coend.ι (H (𝓦:=𝓦) (V:=V) N') i
          ((N'.map f.op) ((α.app (op j)) x), v)
        =
      coend.ι (H (𝓦:=𝓦) (V:=V) N') j
          ((α.app (op j)) x, V.map f v) := by
      simpa [H] using
        congrArg (fun k => k ((α.app (op j)) x, v))
                 (coend.condition (H (𝓦:=𝓦) (V:=V) N') f)
    simpa [H, hα] using hcond)

/-- `LanMap` respects identities. -/
@[simp] lemma LanMap_id
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    (N : 𝓦ᵒᵖ ⥤ Type v) :
  LanMap (𝓦:=𝓦) (V:=V) (α := 𝟙 N) = 𝟙 (coend (H (𝓦:=𝓦) (V:=V) N)) :=
by
  classical
  apply coend.hom_ext
  intro W; funext p; rcases p with ⟨x, v⟩
  -- Evaluate the composite on generators via `ι_desc`.
  have h :=
    coend.ι_desc
      (F := H (𝓦:=𝓦) (V:=V) N)
      (f := fun W (q : N.obj (op W) × V.obj W) =>
        coend.ι (H (𝓦:=𝓦) (V:=V) N) W (q.1, q.2))
      (hf := by
        intro i j f; funext q; rcases q with ⟨xi, vi⟩
        -- This is just the coend condition with `N` and `V`.
        have hcond :=
          coend.condition (H (𝓦:=𝓦) (V:=V) N) f
        -- Rewrite to the explicit pair form:
        simpa [H] using congrArg (fun k => k (xi, vi)) hcond)
      (j := W)
  -- Left side uses `LanMap (α := 𝟙 N)`; right side is the generator inclusion.
  -- Both sides are functions in `Type`, so we evaluate at `(x,v)`.
  have := congrArg (fun k => k (x, v)) h
  -- And `LanMap (α := 𝟙 N)` was defined with `(𝟙 N).app = id`, so it reduces to `coend.ι`.
  simpa [LanMap] using this

/-- `LanMap` respects composition. -/
lemma LanMap_comp
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    {N N' N'' : 𝓦ᵒᵖ ⥤ Type v}
    (α : N ⟶ N') (β : N' ⟶ N'') :
  LanMap (𝓦:=𝓦) (V:=V) (α := α ≫ β)
    =
  LanMap (𝓦:=𝓦) (V:=V) (α := α) ≫ LanMap (𝓦:=𝓦) (V:=V) (α := β) :=
by
  classical
  apply coend.hom_ext
  intro W; funext p; rcases p with ⟨x, v⟩

  -- Evaluate `ι ≫ LanMap α`
  have eval_map_α :
    ((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫ LanMap (𝓦:=𝓦) (V:=V) (α := α)) (x, v)
      =
    coend.ι (H (𝓦:=𝓦) (V:=V) N') W ((α.app (op W)) x, v) :=
  by
    -- Expand the definition via `ι_desc`.
    have h :=
      coend.ι_desc
        (F := H (𝓦:=𝓦) (V:=V) N)
        (f := fun W (q : N.obj (op W) × V.obj W) =>
          coend.ι (H (𝓦:=𝓦) (V:=V) N') W ((α.app (op W)) q.1, q.2))
        (hf := by
          intro i j f; funext q; rcases q with ⟨xi, vi⟩
          have hα :
            α.app (op i) ((N.map f.op) xi)
              = (N'.map f.op) ((α.app (op j)) xi) := by
            simpa using
              congrArg (fun (k : N.obj (op j) → N'.obj (op i)) => k xi)
                       (α.naturality f.op)
          have hcond :
            coend.ι (H (𝓦:=𝓦) (V:=V) N') i
                ((N'.map f.op) ((α.app (op j)) xi), vi)
              =
            coend.ι (H (𝓦:=𝓦) (V:=V) N') j
                ((α.app (op j)) xi, V.map f vi) := by
            simpa [H] using
              congrArg (fun k => k ((α.app (op j)) xi, vi))
                       (coend.condition (H (𝓦:=𝓦) (V:=V) N') f)
          simpa [H, hα] using hcond)
        (j := W)
    simpa [LanMap] using congrArg (fun k => k (x, v)) h

  -- Evaluate `ι ≫ LanMap β` at the intermediate generator
  have eval_map_β :
    ((coend.ι (H (𝓦:=𝓦) (V:=V) N') W) ≫ LanMap (𝓦:=𝓦) (V:=V) (α := β))
      ((α.app (op W)) x, v)
      =
    coend.ι (H (𝓦:=𝓦) (V:=V) N'') W
      ((β.app (op W)) ((α.app (op W)) x), v) :=
  by
    have h :=
      coend.ι_desc
        (F := H (𝓦:=𝓦) (V:=V) N')
        (f := fun W (q : N'.obj (op W) × V.obj W) =>
          coend.ι (H (𝓦:=𝓦) (V:=V) N'') W ((β.app (op W)) q.1, q.2))
        (hf := by
          intro i j f; funext q; rcases q with ⟨xi, vi⟩
          have hβ :
            β.app (op i) ((N'.map f.op) xi)
              = (N''.map f.op) ((β.app (op j)) xi) := by
            simpa using
              congrArg (fun (k : N'.obj (op j) → N''.obj (op i)) => k xi)
                       (β.naturality f.op)
          have hcond :
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') i
                ((N''.map f.op) ((β.app (op j)) xi), vi)
              =
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') j
                ((β.app (op j)) xi, V.map f vi) := by
            simpa [H] using
              congrArg (fun k => k ((β.app (op j)) xi, vi))
                       (coend.condition (H (𝓦:=𝓦) (V:=V) N'') f)
          simpa [H, hβ] using hcond)
        (j := W)
    simpa [LanMap] using congrArg (fun k => k ((α.app (op W)) x, v)) h

  -- Evaluate `ι ≫ LanMap (α ≫ β)` with robust naturality+coend sequencing
  have eval_map_αβ :
    ((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫ LanMap (𝓦:=𝓦) (V:=V) (α := α ≫ β))
      (x, v)
      =
    coend.ι (H (𝓦:=𝓦) (V:=V) N'') W
      (((α ≫ β).app (op W)) x, v) :=
  by
    -- We compute via `ι_desc`, providing the coherence `hf` carefully.
    have h :=
      coend.ι_desc
        (F := H (𝓦:=𝓦) (V:=V) N)
        (f := fun W (q : N.obj (op W) × V.obj W) =>
          coend.ι (H (𝓦:=𝓦) (V:=V) N'') W (((α ≫ β).app (op W)) q.1, q.2))
        (hf := by
          intro i j f; funext q; rcases q with ⟨xi, vi⟩
          -- Expand composition at both indices
          have hcomp_i :
            ((α ≫ β).app (op i)) ((N.map f.op) xi)
              =
            β.app (op i) (α.app (op i) ((N.map f.op) xi)) := by
            simp
          have hcomp_j :
            ((α ≫ β).app (op j)) xi
              =
            β.app (op j) (α.app (op j) xi) := by
            simp
          -- Naturality of α and β
          have hα :
            α.app (op i) ((N.map f.op) xi)
              = (N'.map f.op) ((α.app (op j)) xi) := by
            simpa using
              congrArg (fun (k : N.obj (op j) → N'.obj (op i)) => k xi)
                       (α.naturality f.op)
          have hβ :
            β.app (op i) ((N'.map f.op) ((α.app (op j)) xi))
              = (N''.map f.op) ((β.app (op j)) ((α.app (op j)) xi)) := by
            simpa using
              congrArg (fun (k : N'.obj (op j) → N''.obj (op i)) =>
                          k ((α.app (op j)) xi))
                       (β.naturality f.op)
          -- Combine α, β naturality:
          have hnat_expanded :
            β.app (op i) (α.app (op i) ((N.map f.op) xi))
              =
            (N''.map f.op) (β.app (op j) (α.app (op j) xi)) := by
            -- First rewrite inside β.app using hα, then apply hβ.
            have h1 := congrArg (fun t => β.app (op i) t) hα
            exact h1.trans hβ
          -- Coend condition, instantiated at the explicit "thing" on the j-side
          have hcond_expanded :
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') i
                ((N''.map f.op) (β.app (op j) (α.app (op j) xi)), vi)
              =
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') j
                (β.app (op j) (α.app (op j) xi), V.map f vi) := by
            simpa [H] using
              congrArg (fun k =>
                k (β.app (op j) (α.app (op j) xi), vi))
                (coend.condition (H (𝓦:=𝓦) (V:=V) N'') f)
          -- Rewrite the LHS of the coend condition using hnat_expanded,
          -- then expand back to (α ≫ β) at i and j.
          have hcond' :
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') i
                (β.app (op i) (α.app (op i) ((N.map f.op) xi)), vi)
              =
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') j
                (β.app (op j) (α.app (op j) xi), V.map f vi) := by
            simpa [hnat_expanded] using hcond_expanded
          -- Assemble the requested hf equality
          calc
            coend.ι (H (𝓦:=𝓦) (V:=V) N'') i
                (((α ≫ β).app (op i)) ((N.map f.op) xi), vi)
                =
              coend.ι (H (𝓦:=𝓦) (V:=V) N'') i
                (β.app (op i) (α.app (op i) ((N.map f.op) xi)), vi) := by
                simp [hcomp_i]
            _ = coend.ι (H (𝓦:=𝓦) (V:=V) N'') j
                (β.app (op j) (α.app (op j) xi), V.map f vi) := hcond'
            _ = coend.ι (H (𝓦:=𝓦) (V:=V) N'') j
                (((α ≫ β).app (op j)) xi, V.map f vi) := by
                simp [hcomp_j])
        (j := W)
    simpa [LanMap] using congrArg (fun k => k (x, v)) h

  -- Chain: start with LHS and end with RHS, using eval lemmas in the correct direction
  calc
    ((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫
      LanMap (𝓦:=𝓦) (V:=V) (α := α ≫ β)) (x, v)
        =
      coend.ι (H (𝓦:=𝓦) (V:=V) N'') W
        (((α ≫ β).app (op W)) x, v) := eval_map_αβ
    _ =
      coend.ι (H (𝓦:=𝓦) (V:=V) N'') W
        ((β.app (op W)) ((α.app (op W)) x), v) := by
          simp
    _ =
      ((coend.ι (H (𝓦:=𝓦) (V:=V) N') W) ≫
        LanMap (𝓦:=𝓦) (V:=V) (α := β))
        ((α.app (op W)) x, v) := (eval_map_β).symm
    _ =
      (LanMap (𝓦:=𝓦) (V:=V) (α := β))
        (((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫
          (LanMap (𝓦:=𝓦) (V:=V) (α := α))) (x, v)) := by
          simp [eval_map_α]
    _ =
      ((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫
        (LanMap (𝓦:=𝓦) (V:=V) (α := α)) ≫
        (LanMap (𝓦:=𝓦) (V:=V) (α := β))) (x, v) := rfl
    _ =
      ((coend.ι (H (𝓦:=𝓦) (V:=V) N) W) ≫
        ((LanMap (𝓦:=𝓦) (V:=V) (α := α)) ≫
          (LanMap (𝓦:=𝓦) (V:=V) (α := β)))) (x, v) := by
          -- Reassociate to match the RHS expected by `coend.hom_ext`.
          simp [Category.assoc]



/-- The left Kan extension along Yoneda, on the nose as a coend functor. -/
noncomputable def LanAlongYoneda
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
    (𝓦ᵒᵖ ⥤ Type v) ⥤ Type v :=
{ obj := fun N => coend (H (𝓦:=𝓦) (V:=V) N),
  map := by
    intro N N' α; exact LanMap (𝓦:=𝓦) (V:=V) (α := α),
  map_id := by
    intro N; exact LanMap_id (𝓦:=𝓦) (V:=V) N,
  map_comp := by
    intro N N' N'' α β
    simpa using LanMap_comp (𝓦:=𝓦) (V:=V) (α := α) (β := β) }



/-- Object-level definitional equality for `LanAlongYoneda`. -/
@[simp] lemma LanAlongYoneda_obj
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    (N : 𝓦ᵒᵖ ⥤ Type v) :
  (LanAlongYoneda V).obj N = coend (H (𝓦:=𝓦) (V:=V) N) := rfl

/-- Map-level definitional equality for `LanAlongYoneda`. -/
@[simp] lemma LanAlongYoneda_map
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    {N N' : 𝓦ᵒᵖ ⥤ Type v} (α : N ⟶ N') :
  (LanAlongYoneda V).map α = LanMap (𝓦:=𝓦) (V:=V) (α := α) := rfl





/-! ## Handy abbreviation and the unit used in AD corollaries -/

lemma densityHomEquiv_natural_left
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    {N N' : 𝓦ᵒᵖ ⥤ Type v} {B : Type v}
    (α : N ⟶ N') (φ : (coend (H (𝓦:=𝓦) (V:=V) N')) ⟶ B) :
    (densityHomEquiv (𝓦:=𝓦) (V:=V) N B)
      (((LanAlongYoneda V).map α) ≫ φ)
  =
    α ≫ (densityHomEquiv (𝓦:=𝓦) (V:=V) N' B) φ :=
by
  classical
  ext Wop x; funext v
  -- expand on generators
  have h :=
    coend.ι_desc
      (F := H (𝓦:=𝓦) (V:=V) N)
      (f := fun W (p : N.obj (op W) × V.obj W) =>
        coend.ι (H (𝓦:=𝓦) (V:=V) N') W ((α.app (op W)) p.1, p.2))
      (hf := by
        intro i j f; funext p; rcases p with ⟨x, v⟩
        have hα :
          α.app (op i) ((N.map f.op) x)
            = (N'.map f.op) ((α.app (op j)) x) := by
          simpa [Function.comp] using
            congrArg (fun (k : N.obj (op j) → N'.obj (op i)) => k x)
              (α.naturality f.op)
        have hcond :
          coend.ι (H (𝓦:=𝓦) (V:=V) N') i
              ((N'.map f.op) ((α.app (op j)) x), v)
            =
          coend.ι (H (𝓦:=𝓦) (V:=V) N') j
              ((α.app (op j)) x, V.map f v) := by
          simpa [H] using
            congrArg (fun k =>
              k ((α.app (op j)) x, v))
              (coend.condition (H (𝓦:=𝓦) (V:=V) N') f)
        simpa [H, hα] using hcond)
      (j := Wop.unop)
  have h' := congrArg (fun k => φ (k (x, v))) h
  simpa [densityHomEquiv] using h'

lemma densityHomEquiv_natural_right
    (V : 𝓦 ⥤ Type v)
    {N : 𝓦ᵒᵖ ⥤ Type v} {B B' : Type v}
    [HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    (k : B ⟶ B') (φ : (coend (H (𝓦:=𝓦) (V:=V) N)) ⟶ B) :
    (densityHomEquiv (𝓦:=𝓦) (V:=V) N B') (φ ≫ k)
  =
    (densityHomEquiv (𝓦:=𝓦) (V:=V) N B) φ
      ≫ ((Vcotensor (𝓦:=𝓦) (V:=V)).map k) :=
by
  classical
  ext Wop x; funext v
  simp [densityHomEquiv, Vcotensor_map_app_apply]

/-- **Density adjunction.**  `LanAlongYoneda V ⊣ V^{!*}`. -/
noncomputable def densityAdjunction
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)] :
    LanAlongYoneda V ⊣ Vcotensor (𝓦:=𝓦) (V:=V) :=
Adjunction.mkOfHomEquiv
  { homEquiv := fun N B => densityHomEquiv (𝓦:=𝓦) (V:=V) N B,
    homEquiv_naturality_left_symm := by
      intro N N' B α g
      -- Forward naturality at φ := (homEquiv N' B).symm g:
      --   (homEquiv N B) ((Lan.map α) ≫ (homEquiv N' B).symm g) = α ≫ g
      have F :=
        densityHomEquiv_natural_left (𝓦:=𝓦) (V:=V)
          (α := α) (φ := (densityHomEquiv (𝓦:=𝓦) (V:=V) N' B).symm g)
      -- Apply `symm` of the equivalence on both sides; this flips LHS into
      -- the desired composite on the right of the equation.
      have F' :=
        congrArg (fun t => (densityHomEquiv (𝓦:=𝓦) (V:=V) N B).symm t) F
      -- Now `F'` says:
      --   ((Lan.map α) ≫ (homEquiv N' B).symm g) = (homEquiv N B).symm (α ≫ g).
      -- Flip sides to match the field's expected orientation.
      simpa using F'.symm,
    homEquiv_naturality_right := by
      intro N B B' φ k
      simpa using
        densityHomEquiv_natural_right (𝓦:=𝓦) (V:=V) (k := k) (φ := φ) }

@[simp] lemma eta_N_is_unit
    (V : 𝓦 ⥤ Type v)
    [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
    (N : 𝓦ᵒᵖ ⥤ Type v) :
    eta_N (𝓦:=𝓦) (V:=V) N
      = (densityAdjunction (𝓦:=𝓦) (V:=V)).unit.app N := rfl

end Interventional
