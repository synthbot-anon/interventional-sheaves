/-
  Interventional/Nerves.lean

  A tiny “interface + packaging” layer for constructing nerves and
  proving they land in ISh(𝓦). Any domain-specific nerve that supplies
  these fields automatically yields an `InterventionalSheaf V D`.
-/

import Interventional.FinalTheorems

noncomputable section
open CategoryTheory Opposite

universe u v w

namespace Interventional

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/-- **Interface for a nerve.**

Supply exactly the data required by Def. `InterventionalSheaf`:
a presheaf `F`, a hetero‑natural boundary into the covariant `V`,
and the two axioms (I1) and (I2♯). -/
structure NerveInterface where
  /-- The underlying presheaf. -/
  F : 𝓦ᵒᵖ ⥤ Type v
  /-- Boundary exposure into the covariant functor `V`. -/
  boundary : ∀ W : 𝓦, F.obj (op W) → V.obj W
  /-- Hetero‑naturality of the boundary. -/
  boundary_naturality :
    ∀ {U W : 𝓦} (u : U ⟶ W) (x : F.obj (op W)),
      V.map u (boundary U ((F.map u.op) x)) = boundary W x
  /-- (I1) Product decomposition on disjoint sum (your site’s `sum`). -/
  i1_prod :
    ∀ (W W' : 𝓦),
      (F.obj (op (D.sum W W')) ≃ (F.obj (op W) × F.obj (op W')))
  /-- (I2♯) Interventional Beck–Chevalley (clamp fiber law). -/
  i2sharp :
    ∀ {U W : 𝓦} (i : U ⟶ W) (c : V.obj U),
      F.obj (op (D.clampObj i c)) ≃
        { x : F.obj (op W) // boundary U ((F.map i.op) x) = c }

/-- **Packaging:** any `NerveInterface` *lands in* `ISh(𝓦)`.

This is the formal “construction of the nerve” and constitutes the proof that
the nerve is an interventional sheaf. -/
def NerveInterface.toISh (N : NerveInterface (𝓦:=𝓦) (V:=V) (D:=D)) :
  InterventionalSheaf V D :=
{ F := N.F
, boundary := N.boundary
, boundary_naturality := N.boundary_naturality
, i1_prod := N.i1_prod
, i2sharp := N.i2sharp }

/-- **Sanity:** the construction is on-the-nose with `F`. -/
@[simp] lemma NerveInterface.toISh_F
  (N : NerveInterface (𝓦:=𝓦) (V:=V) (D:=D)) :
  (N.toISh).F = N.F := rfl

end Interventional
end
