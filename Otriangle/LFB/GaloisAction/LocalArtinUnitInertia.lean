import Otriangle.LFB.GaloisAction.LocalArtinFrobeniusProjection

/-!
# Integer units and abelianized inertia

The ambient Frobenius formula shows that the local Artin image of every integer unit lies in
the kernel of the Frobenius projection, hence in the abelianized inertia subgroup.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The local Artin image of the integer units is contained in the abelianized inertia image. -/
theorem localArtinMap_integerUnits_image_subset_inertiaImage
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (localArtinMap (k := k) p) '' Set.range (integerUnitsHom k) ⊆
      (inertiaImage (k := k) : Set _) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  rintro y ⟨x, ⟨u, rfl⟩, rfl⟩
  rw [← frobProj_ker]
  change frobProj (k := k)
      ((localArtinMap (k := k) p) (integerUnitsHom k u)) = 1
  rw [localArtinMap_frobProj_eq p]
  rw [integerUnits_mem_ker_ord]
  simp

/-! ## Integer units and abelianized inertia over an arbitrary integer coefficient ring

The containment above pins the base field to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **The local Artin image of the integer units over an arbitrary integer coefficient ring is
contained in the abelianized inertia image.**  This is
`localArtinMap_integerUnits_image_subset_inertiaImage` for a base field in any universe. -/
theorem localArtinMapOfCoeff_integerUnits_image_subset_inertiaImage
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (localArtinMapOfCoeff R (k := k) p) '' Set.range (integerUnitsHom k) ⊆
      (inertiaImage (k := k) : Set _) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  rintro y ⟨x, ⟨u, rfl⟩, rfl⟩
  rw [← frobProj_ker]
  change frobProj (k := k)
      ((localArtinMapOfCoeff R (k := k) p) (integerUnitsHom k u)) = 1
  rw [localArtinMapOfCoeff_frobProj_eq R p]
  rw [integerUnits_mem_ker_ord]
  simp

end OfCoeff

end LocalFieldBasics
