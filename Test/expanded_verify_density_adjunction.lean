/-
  inspection/expanded_verify_density_adjunction.lean

  Comprehensive verification of the density adjunction according to the inspection guide.
  This corresponds to LaTeX Theorem 2 (thm:density): "Density adjunction"
-/

import Interventional.DensityAdjunction
import Interventional.DescentProps

-- Use full elaboration options
set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false

open CategoryTheory CategoryTheory.Limits Interventional
universe u v w

variable {𝓦 : Type u} [Category.{w} 𝓦]
variable (V : 𝓦 ⥤ Type v) (D : DoSystem 𝓦 V)

/- Minimal, robust surface checks with the **global** coend assumption. -/
/- Surface checks with the **global** coend assumption, scoped to sections. -/

section
  variable [∀ (N : 𝓦ᵒᵖ ⥤ Type v), HasCoend (H (𝓦:=𝓦) (V:=V) N)]
  variable (N : 𝓦ᵒᵖ ⥤ Type v) (B : Type v)

  /- ## Exact statements -/
  #print densityAdjunction
  #print densityHomEquiv
  #print LanAlongYoneda
  #print eta_N
  #check (densityAdjunction (𝓦:=𝓦) (V:=V) :
          LanAlongYoneda V ⊣ Vcotensor (𝓦:=𝓦) (V:=V))
  #check densityHomEquiv (𝓦:=𝓦) (V:=V) N B
  #check LanAlongYoneda V
  #check eta_N (𝓦:=𝓦) (V:=V) N

  /- ## Preservation consequences -/
  example : PreservesColimitsOfSize.{v, u} (LanAlongYoneda V) :=
    (densityAdjunction (𝓦:=𝓦) (V:=V)).leftAdjoint_preservesColimits
end

#print axioms densityAdjunction
#print axioms densityHomEquiv

