/-
  Interventional/Examples/AmbiguityDemo.lean

  Parameterized demo: assuming a strengthened ambiguity scenario at the
  toy apex, we produce distinct maps α ≠ β : F ⇒ V^{!*}(ULift Bool).
-/

import Examples.ToyExamples
import Interventional.Sites.AmbiguityWitness

noncomputable section
open CategoryTheory Opposite

universe v


namespace Examples
open Interventional

-- From ToyExamples:
--   W      = One0,      unique object One0.star
--   Vtoy   : W ⥤ Type v
--   Dtoy   : DoSystem W Vtoy
--   IshToy : InterventionalSheaf Vtoy Dtoy
--   oneV   : OneV (serves as an inhabitant)

/-- `Vtoy ⋆` is inhabited (`OneV`). -/
lemma nonempty_Vtoy_at_apex : Nonempty (Vtoy.obj (One0.star : One0)) := ⟨oneV⟩

-- Universe constraint issue: ChatGPT's suggested fix doesn't work
-- The problem is that alpha/beta from AmbiguityWitness.lean expect universe v,
-- but when called from this file, Lean can't unify the universe levels.
-- Removing .{v} causes inference of u_1, keeping it causes max v ?u =?= u_1 error.
-- This appears to be a fundamental cross-file universe polymorphism issue in Lean 4.
/-
/-- Parameterized ambiguity demo at the toy apex:
    assuming a strengthened scenario at `(i,c,x)`, we obtain distinct maps
    `α ≠ β : IshToy.F ⟶ V^{!*}(ULift Bool)` with codomain in `Type v`. -/
theorem toy_ambiguity_if_scenario
  (i : One0.star ⟶ One0.star)
  (c : Vtoy.obj One0.star)
  (x : IshToy.F.obj (op One0.star))
  (A :
    Interventional.StrongAmbiguityScenario
      (𝓦:=W) (V:=Vtoy) (D:=Dtoy)
      (S := IshToy) i c x) :
  ∃ α β :
      IshToy.F ⟶ (Interventional.CotBool (𝓦:=W) (V:=Vtoy)),
    α ≠ β :=
by
  classical
   -- α,β land in `CotBool Vtoy` by construction (level pinned to Vtoy).
   let α :=
     Interventional.StrongAmbiguityScenario.alpha
       (𝓦:=W) (V:=Vtoy) (D:=Dtoy) x A
   let β :=
     Interventional.StrongAmbiguityScenario.beta
       (𝓦:=W) (V:=Vtoy) (D:=Dtoy) x A
  refine ⟨α, β, ?_⟩
  intro h
  -- Disagreement persists at the apex component.
  have hVW : Nonempty (Vtoy.obj (One0.star : One0)) := nonempty_Vtoy_at_apex
  have hneq :=
    Interventional.StrongAmbiguityScenario.alpha_beta_disagree_at_W
      (𝓦:=W) (V:=Vtoy) (D:=Dtoy) (S:=IshToy)
      (U:=One0.star) (W:=One0.star) (i:=i) (c:=c) (x:=x) A hVW
  exact hneq (by
    simpa using congrArg (fun (η :
        IshToy.F ⟶ (Interventional.CotBool (𝓦:=W) (V:=Vtoy))) =>
        η.app (op One0.star) x) h)
-/

end Examples
