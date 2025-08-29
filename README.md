# Interventional Sheaves

A formalization in Lean 4 of the theory of interventional sheaves, providing a categorical foundation for causal inference and automatic differentiation.

## Overview

This project formalizes the mathematical foundations presented in the accompanying paper. Interventional sheaves provide a unified categorical framework that connects:

- **Causal Inference**: Pearl's do-calculus and intervention theory
- **Automatic Differentiation**: Reverse-mode differentiation and backpropagation  
- **Sheaf Theory**: Grothendieck topologies and descent conditions

## Key Results

The formalization establishes three main theoretical contributions:

1. **Two-Cut Interchange Theorem**: Commutativity of interventions under separability conditions
2. **Descent Equivalence**: Equivalence between identifiability and effective descent on covers
3. **Uniqueness Results**: Canonical reverse-mode differentiation and confluence properties

## Project Structure

### Core Theory (`Interventional/`)

- `DoSite.lean` - Do-site structure and basic operations (sum, clamp)
- `FinalTheorems.lean` - Main theoretical results and interfaces
- `DensityAdjunction.lean` - Density adjunction along Yoneda embedding
- `InterventionalSheaf.lean` - Definition of interventional sheaves
- `NerveRealization.lean` - Nerve construction and realization
- `ObsColimitIso.lean` - Observable functor and colimit preservation

### Sites Theory (`Interventional/Sites/`)

- `DoSiteTopology.lean` - Grothendieck topology for do-operations
- `OverV.lean` - Slice category over the valuation functor
- `DoSheafification.lean` - Sheafification interface
- `TRSAndCovers.lean` - Term rewriting system covers
- `AmbiguityWitness.lean` - Ambiguity resolution mechanisms

### Examples (`Examples/`)

- `ToyExamples.lean` - Simple illustrative examples
- `AmbiguityDemo.lean` - Demonstration of ambiguity resolution
- `DescentLocalToy.lean` - Local descent examples
- `NontrivialOnToy.lean` - Non-trivial examples on toy models
- `DoSheafificationToy.lean` - Concrete sheafification instances

### Test Suite (`Test/`)

Comprehensive verification of the theoretical framework:
- `test_all_verifications.lean` - Integration tests for all main theorems
- API compatibility tests
- Example verification
- Performance and correctness checks

## Dependencies

- **Lean 4**: Version 4.23.0-rc2
- **Mathlib**: Commit `26144eba0d` (category theory, limits, sheaf theory)

## Building

```bash
lake build
```

To run specific tests:

```bash
# Run all tests
lake build Test

# Run integration tests
lake build Test.test_all_verifications

# Run examples
lake build Examples
```

## Mathematical Background

The theory builds on:

- **Category Theory**: Grothendieck topologies, adjoint functors, Kan extensions
- **Sheaf Theory**: Descent conditions, Čech complexes, sheafification
- **Causal Inference**: Pearl's causal hierarchy, do-calculus, identifiability
- **Automatic Differentiation**: Reverse-mode AD, backpropagation, computational graphs

See `docs/theorems.pdf` for detailed mathematical exposition.

## Key Definitions

### Do-System
A **do-system** `D` on a category `𝓦` with valuation `V : 𝓦 ⥤ Type v` provides:
- Sum operations: `D.sum : 𝓦 → 𝓦 → 𝓦` with injections
- Clamp operations: `D.clampObj : (U ⟶ W) → V.obj U → 𝓦`
- Separability conditions for intervention compatibility

### Interventional Sheaf
An **interventional sheaf** `S` consists of:
- A presheaf `F : 𝓦ᵒᵖ ⥤ Type v`
- Boundary maps `boundary : F.obj (op W) → V.obj W` (hetero-natural)
- **Axiom I1**: Product decomposition on sums
- **Axiom I2♯**: Beck-Chevalley condition for clamps

### Density Adjunction
The **observable functor** `LanAlongYoneda V` (left Kan extension along Yoneda) is left adjoint to the **cotensor** `Vcotensor 𝓦 V`, establishing the fundamental adjunction:

```
LanAlongYoneda V ⊣ Vcotensor 𝓦 V
```

This adjunction drives the sheafification process and connects interventional sheaves to classical sheaf theory.

## Contributing

This is a research formalization accompanying an academic paper. The codebase is organized to facilitate:

- **Verification**: Extensive test suite in `Inspection/`
- **Examples**: Concrete illustrations in `Examples/`
- **Modularity**: Clean separation between theory and applications

When contributing:
- Maintain compatibility with existing API
- Add appropriate verification tests
- Document new theoretical concepts
- Follow Lean 4 style conventions

## License

This project is released under [appropriate license - please specify].

## Citation

If you use this formalization in your research, please cite:

```
@article{interventional-sheaves,
  title={Interventional Sheaves: A Categorical Foundation for Causal Inference},
  author={[Author Names]},
  journal={[Journal Name]},
  year={2025}
}
```

## Contact

For questions about the formalization or theoretical content, please [contact information].