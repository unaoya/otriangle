import Otriangle.LFB.GaloisAction.LocalArtinMap

/-!
# Topology of the local Artin image of integer units

This file identifies the base-field integer units with the kernel of the normalized order map.
It then proves that their image under the local Artin map is compact and closed.  These facts are
independent of the later comparison with the inertia subgroup.
-/

open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The image of the integer-unit inclusion is exactly the kernel of the normalized order map. -/
theorem integerUnitsHom_range_eq_ordHom_ker
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    (integerUnitsHom k).range = (ordHom k).ker := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact MonoidHom.mem_ker.mpr (integerUnits_mem_ker_ord w)
  · intro hu
    obtain ⟨w, hw⟩ := (ordHom_eq_one_iff u).mp (MonoidHom.mem_ker.mp hu)
    exact ⟨w, hw⟩

/-- The image of the integer units under the local Artin map is compact. -/
theorem localArtinMap_integerUnits_image_isCompact
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    IsCompact
      ((localArtinMap (k := k) p) '' Set.range (integerUnitsHom k)) := by
  have hcomp : Continuous
      (fun u : 𝒪[k]ˣ => localArtinMap (k := k) p (integerUnitsHom k u)) :=
    (localArtinMap (k := k) p).continuous.comp
      (Continuous.units_map _ continuous_subtype_val)
  rw [← Set.image_univ]
  rw [Set.image_image]
  exact isCompact_univ.image hcomp

/-- The image of the integer units under the local Artin map is closed. -/
theorem localArtinMap_integerUnits_image_isClosed
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    IsClosed
      ((localArtinMap (k := k) p) '' Set.range (integerUnitsHom k)) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  letI : IsClosed ((commutator G).topologicalClosure : Set G) :=
    (commutator G).isClosed_topologicalClosure
  letI : CompactSpace (TopologicalAbelianization G) :=
    QuotientGroup.instCompactSpaceQuotientSubgroup
      (commutator G).topologicalClosure
  exact (localArtinMap_integerUnits_image_isCompact (k := k) p).isClosed

/-! ## Topology of the unit image over an arbitrary integer coefficient ring

The statements above pin the base field to `Type 0` through the local Artin map.  The companions
below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The image of the integer units under the local Artin map over an arbitrary integer
coefficient ring is compact.**  This is `localArtinMap_integerUnits_image_isCompact` for a base
field in any universe. -/
theorem localArtinMapOfCoeff_integerUnits_image_isCompact
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] :
    IsCompact
      ((localArtinMapOfCoeff R (k := K) p) ''
        Set.range (integerUnitsHom K)) := by
  have hcomp : Continuous
      (fun u : 𝒪[K]ˣ =>
        localArtinMapOfCoeff R (k := K) p (integerUnitsHom K u)) :=
    (localArtinMapOfCoeff R (k := K) p).continuous.comp
      (Continuous.units_map _ continuous_subtype_val)
  rw [← Set.image_univ]
  rw [Set.image_image]
  exact isCompact_univ.image hcomp

/-- **The image of the integer units under the local Artin map over an arbitrary integer
coefficient ring is closed.**  This is `localArtinMap_integerUnits_image_isClosed` for a base
field in any universe. -/
theorem localArtinMapOfCoeff_integerUnits_image_isClosed
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] :
    IsClosed
      ((localArtinMapOfCoeff R (k := K) p) ''
        Set.range (integerUnitsHom K)) := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
  letI : IsClosed ((commutator G).topologicalClosure : Set G) :=
    (commutator G).isClosed_topologicalClosure
  letI : CompactSpace (TopologicalAbelianization G) :=
    QuotientGroup.instCompactSpaceQuotientSubgroup
      (commutator G).topologicalClosure
  exact (localArtinMapOfCoeff_integerUnits_image_isCompact R (K := K) p).isClosed

end OfCoeff

end LocalFieldBasics
