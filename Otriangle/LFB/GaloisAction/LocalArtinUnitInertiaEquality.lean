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

end LocalFieldBasics
