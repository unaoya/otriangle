import Otriangle.LFB.GaloisAction.LocalArtinNormKernel

/-!
# The finite abelian norm intersection

This module packages the intersection of the norm ranges from all finite abelian layers in an
algebraic closure.  It also reformulates the finite-layer norm-separation criterion for the local
Artin map as triviality of this single subgroup.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection`: the intersection of all finite abelian norm
  ranges.
- `LocalFieldBasics.mem_finiteAbelianNormIntersection_iff`: membership in the intersection is
  membership in every finite-layer norm range.
- `LocalFieldBasics.localArtinMap_injective_of_finiteAbelianNormIntersection_eq_bot`: triviality
  of the intersection implies injectivity of the local Artin map.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The intersection of the norm ranges from all finite abelian layers in an algebraic closure. -/
noncomputable def finiteAbelianNormIntersection
    (k : Type u) [Field k] : Subgroup kˣ :=
  ⨅ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
    (fieldNormUnits (k := k) (L := E.1)).range

/-- An element belongs to the finite abelian norm intersection exactly when it belongs to the norm
range from every finite abelian layer. -/
theorem mem_finiteAbelianNormIntersection_iff
    (k : Type u) [Field k] (x : kˣ) :
    x ∈ finiteAbelianNormIntersection k ↔
      ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
        x ∈ (fieldNormUnits (k := k) (L := E.1)).range := by
  simp [finiteAbelianNormIntersection]

/-- If the finite abelian norm intersection is trivial, then the absolute local Artin map is
injective. -/
theorem localArtinMap_injective_of_finiteAbelianNormIntersection_eq_bot
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hbot : finiteAbelianNormIntersection k = ⊥) :
    Function.Injective (localArtinMap (k := k) p) := by
  apply localArtinMap_injective_of_finiteLayerNorm_separation (k := k) p
  intro x hx
  have hxD : x ∈ finiteAbelianNormIntersection k :=
    (mem_finiteAbelianNormIntersection_iff k x).2 hx
  rw [hbot] at hxD
  simpa using hxD

/-! ## Injectivity over an arbitrary integer coefficient ring

The criterion above pins the base field to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

/-- If the finite abelian norm intersection is trivial, then the absolute local Artin map is
injective. -/
theorem localArtinMapOfCoeff_injective_of_finiteAbelianNormIntersection_eq_bot
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hbot : finiteAbelianNormIntersection k = ⊥) :
    Function.Injective (localArtinMapOfCoeff R (k := k) p) := by
  apply localArtinMapOfCoeff_injective_of_finiteLayerNorm_separation R (k := k) p
  intro x hx
  have hxD : x ∈ finiteAbelianNormIntersection k :=
    (mem_finiteAbelianNormIntersection_iff k x).2 hx
  rw [hbot] at hxD
  simpa using hxD

end OfCoeff

end LocalFieldBasics
