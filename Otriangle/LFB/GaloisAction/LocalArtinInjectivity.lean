import Otriangle.LFB.GaloisAction.FiniteAbelianNormIntersectionTrivial

/-!
# Injectivity of the local Artin map

This file proves injectivity of the cohomological local Artin map for p-adic fields from the
finite-coordinate norm-kernel criterion and triviality of the finite abelian norm intersection.

## Main results

- `LocalFieldBasics.localArtinMap_injective`: the cohomological local Artin map of a p-adic field
  is injective.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The cohomological local Artin map of a p-adic field is injective.

Proved by the finite-coordinate norm-kernel criterion and triviality of the finite abelian norm
intersection. -/
theorem localArtinMap_injective
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Function.Injective (localArtinMap (k := k) p) :=
  localArtinMap_injective_of_finiteAbelianNormIntersection_eq_bot
    p (finiteAbelianNormIntersection_eq_bot (k := k) p)

end LocalFieldBasics
