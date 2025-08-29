# Interventional Sheaves: Technical Overview

## Mathematical Framework

### Category-Theoretic Foundation

The theory is built on a **do-site** structure consisting of:
- A small category `𝓦` (the "world" category) 
- A covariant valuation functor `V : 𝓦 ⥤ Type v`
- A `DoSystem` providing intervention operations

### Do-System Operations

A `DoSystem 𝓦 V` equips the site with:

1. **Sum Operations**: 
   - `sum : 𝓦 → 𝓦 → 𝓦` (disjoint union)
   - `inl, inr` (coproduct injections)

2. **Clamp Operations**:
   - `clampObj : (U ⟶ W) → V.obj U → 𝓦` (intervention object)
   - `clampIncl : clampObj i c ⟶ W` (inclusion morphism)

3. **Two-Object Clamps**:
   - `clamp2Obj : (U ⟶ W) → (K ⟶ W) → V.obj U → V.obj K → 𝓦`
   - Symmetry isomorphism when interventions are separable

### Interventional Sheaves

An **interventional sheaf** `S` on a do-site consists of:

- **Presheaf**: `F : 𝓦ᵒᵖ ⥤ Type v`
- **Boundary**: Hetero-natural `boundary : F.obj (op W) → V.obj W`
- **Axiom I1**: `F(sum W W') ≃ F(W) × F(W')` (product decomposition)
- **Axiom I2♯**: Beck-Chevalley condition for clamps

The boundary satisfies hetero-naturality:
```lean
V.map u (boundary U ((F.map u.op) x)) = boundary W x
```

This captures the covariant nature of the valuation functor.

## Core Theoretical Results

### 1. Two-Cut Interchange (Theorem 1)

**Statement**: For separable interventions `i : U ⟶ W` and `k : K ⟶ W`:
```lean
S.F.obj (op (D.clamp2Obj i k c d)) ≅ S.F.obj (op (D.clamp2Obj k i d c))
```

**Significance**: Interventions commute when they don't interfere, formalizing Pearl's back-door criterion.

### 2. Descent Equivalence (Theorem 2) 

**Statement**: For any interventional sheaf with cover descent structure:
```lean
identifiableFromPieces ↔ effectiveDescentOnCover
```

**Significance**: Connects causal identifiability to sheaf-theoretic descent conditions.

### 3. Uniqueness Results (Theorem 3)

**AD Uniqueness**: Reverse-mode differentiation is essentially unique
**TRS Confluence**: Van Kampen property implies local confluence, termination implies full confluence

## Density Adjunction

The **observable functor** `Obs` is defined as the left Kan extension:
```lean
Obs N = LanAlongYoneda V N = coend (H V N)
```

where `H V N : 𝓦ᵒᵖ ⥤ 𝓦 ⥤ Type v` is the coend integrand.

This establishes the **density adjunction**:
```lean
LanAlongYoneda V ⊣ Vcotensor 𝓦 V
```

### Properties

1. **Colimit Preservation**: As a left adjoint, `Obs` preserves all colimits
2. **Sheafification**: The adjunction provides sheafification for the do-topology
3. **Nerve Construction**: Any presheaf embeds into an interventional sheaf via the unit

## Sites Theory Integration

### Do-Topology

The do-site generates a Grothendieck topology `J_do` where covers are:
- Elementary covers: `{U ⟶ W, clampObj i c ⟶ W}`
- Coproduct covers: `{W ⟶ sum W W', W' ⟶ sum W W'}`
- Empty cover of the initial object

### Sheafification Interface

The `DoSheafification` class provides:
- Reflector `(Ŵ/V) ⥤ JDoSheaf` 
- Unit natural transformation
- Left exactness property

This establishes the equivalence:
```
InterventionalSheaf V D ≃ Sheaf(𝓦, J_do)
```

## Implementation Architecture

### Module Organization

1. **Core Definitions** (`DoSite.lean`, `InterventionalSheaf.lean`)
2. **Density Theory** (`DensityAdjunction.lean`, `ObsColimitIso.lean`) 
3. **Sites Theory** (`Sites/DoSiteTopology.lean`, `Sites/OverV.lean`)
4. **Main Results** (`FinalTheorems.lean`)
5. **Nerve Construction** (`Nerves.lean`, `NerveRealization.lean`)

### Verification Strategy

The `Inspection/` directory provides comprehensive verification:
- **API Tests**: Verify interface compatibility
- **Integration Tests**: Check theorem interactions  
- **Example Tests**: Validate on concrete instances
- **Performance Tests**: Ensure compilation efficiency

### Universe Management

The formalization carefully manages universe levels:
- Site category: `𝓦 : Type u` with morphisms in `Type w`
- Values: `V : 𝓦 ⥤ Type v`
- Sheaves: Take values in appropriate universe levels

## Connections to Applications

### Causal Inference
- **Pearl's do-calculus**: Formalized via do-site operations
- **Back-door criterion**: Captured by two-cut interchange
- **Identifiability**: Connected to descent conditions

### Automatic Differentiation  
- **Reverse-mode AD**: Modeled as adjoint functor relationships
- **Computational graphs**: Represented as objects in the site
- **Gradient computation**: Realized through boundary maps

### Machine Learning
- **Neural networks**: Interventional sheaves on computational graphs
- **Optimization**: Descent procedures as sheafification
- **Regularization**: Controlled by site topology

This framework provides a unified mathematical foundation connecting these previously disparate areas through the lens of topos theory and categorical logic.