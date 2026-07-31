import Otriangle.LFB.GaloisAction.LocalArtinUnitInertiaAssembly
import Otriangle.LFB.GaloisAction.LocalArtinUnitFiniteCoordinates

/-!
# Local Artin units and abelianized inertia

This file identifies the local Artin image of the integer units with the abelianized inertia
image by combining finite-coordinate equality with closed-coordinate assembly.
-/

open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The local Artin image of the integer units is exactly the abelianized inertia image. -/
theorem localArtinMap_integerUnits_image_eq_inertiaImage
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (localArtinMap (k := k) p) '' Set.range (integerUnitsHom k) =
      (inertiaImage (k := k) : Set _) := by
  apply Set.Subset.antisymm
  · exact localArtinMap_integerUnits_image_subset_inertiaImage (k := k) p
  · apply inertiaImage_subset_localArtinMap_integerUnits_image_of_finite
      (k := k) p
    intro E
    rw [Set.range_comp']
    exact finiteLayerArtin_integerUnits_image_eq_inertiaProjection_image
      (k := k) p E

/-! ## The unit-inertia equality over an arbitrary integer coefficient ring

The equality above pins the base field to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **The local Artin image of the integer units over an arbitrary integer coefficient ring is
exactly the abelianized inertia image.**  This is
`localArtinMap_integerUnits_image_eq_inertiaImage` for a base field in any universe. -/
theorem localArtinMapOfCoeff_integerUnits_image_eq_inertiaImage
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (localArtinMapOfCoeff R (k := k) p) '' Set.range (integerUnitsHom k) =
      (inertiaImage (k := k) : Set _) := by
  apply Set.Subset.antisymm
  · exact localArtinMapOfCoeff_integerUnits_image_subset_inertiaImage
      R (k := k) p
  · apply inertiaImage_subset_localArtinMapOfCoeff_integerUnits_image_of_finite
      R (k := k) p
    intro E
    rw [Set.range_comp']
    exact finiteLayerArtinOfCoeff_integerUnits_image_eq_inertiaProjection_image
      R (k := k) p E

end OfCoeff

end LocalFieldBasics
