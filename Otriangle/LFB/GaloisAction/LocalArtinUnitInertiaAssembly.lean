import Otriangle.LFB.GaloisAction.LocalArtinUnitTopology
import Otriangle.LFB.GaloisAction.LocalArtinUnitInertia
import Otriangle.LFB.Auxiliary.ProfiniteClosedCoordinates

/-!
# Finite-coordinate assembly for local Artin units

This module assembles coordinatewise representatives by integer units into a global representative
in the closed unit image of the local Artin map.

## Main results

- `inertiaImage_subset_localArtinMap_integerUnits_image_of_finite`: finite projected-inertia
  equalities imply the global reverse inclusion from abelianized inertia to the integer-unit image.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- If integer units represent the projected abelianized inertia at every finite abelian layer,
then every global abelianized inertia element lies in the local Artin image of the integer units.

Proved by combining:
- cofilteredness of finite abelian intermediate layers under compositum;
- compactness, hence closedness, of the local Artin unit image in the chosen profinite limit;
- finite-coordinate detection of membership in a closed subset of a profinite limit. -/
theorem inertiaImage_subset_localArtinMap_integerUnits_image_of_finite
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hfinite : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      Set.range (fun u : 𝒪[k]ˣ ↦
        finiteLayerArtinHom (k := k) p E (integerUnitsHom k u)) =
        (fun y : TopologicalAbelianization
            (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ↦
          (limit.π
            (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
              forget₂ FiniteGrp ProfiniteGrp)
            (Opposite.op E)).hom
              (absoluteAbelianizationToLimit (k := k) y)) ''
          (inertiaImage (k := k) : Set _)) :
    (inertiaImage (k := k) : Set _) ⊆
      (localArtinMap (k := k) p) '' Set.range (integerUnitsHom k) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let I := FiniteAbelianIntermediateField k (AlgebraicClosure k)
  letI : IsCofiltered Iᵒᵖ :=
    { nonempty := by
        let E₀ : FiniteGaloisIntermediateField k (AlgebraicClosure k) := ⊥
        have hE₀ : IsAbelianGalois k E₀.1 := by
          change IsAbelianGalois k
            (⊥ : IntermediateField k (AlgebraicClosure k))
          infer_instance
        exact ⟨Opposite.op ⟨E₀, hE₀⟩⟩
      cone_objs := fun E M ↦ by
        let N := (finiteAbelian_sup E.unop M.unop).1
        exact ⟨Opposite.op N,
          (homOfLE (finiteAbelian_sup E.unop M.unop).2.1).op,
          (homOfLE (finiteAbelian_sup E.unop M.unop).2.2.1).op,
          trivial⟩
      cone_maps := fun {X Y} f g ↦
        ⟨X, 𝟙 X, Subsingleton.elim _ _⟩ }
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let A : Set (TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
    (localArtinMap (k := k) p) '' Set.range (integerUnitsHom k)
  let C : Set ↥(limit D : ProfiniteGrp) :=
    absoluteAbelianizationToLimit (k := k) '' A
  have hC : IsCompact C :=
    (localArtinMap_integerUnits_image_isCompact (k := k) p).image
      (absoluteAbelianizationToLimit (k := k)).continuous
  intro y hy
  have hcoords : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      (limit.π D (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k) y) ∈
        (limit.π D (Opposite.op E)).hom '' C := by
    intro E
    have hyErange :
        (limit.π D (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y) ∈
          Set.range (fun u : 𝒪[k]ˣ ↦
            finiteLayerArtinHom (k := k) p E (integerUnitsHom k u)) := by
      rw [hfinite E]
      exact ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := hyErange
    let a := (localArtinMap (k := k) p) (integerUnitsHom k u)
    have haA : a ∈ A := ⟨integerUnitsHom k u, ⟨u, rfl⟩, rfl⟩
    have haC : absoluteAbelianizationToLimit (k := k) a ∈ C := ⟨a, haA, rfl⟩
    have hproj :
        (limit.π D (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) a) =
          finiteLayerArtinHom (k := k) p E (integerUnitsHom k u) := by
      rw [show absoluteAbelianizationToLimit (k := k) a =
          finiteArtinConeLift (k := k) p (integerUnitsHom k u) from
        DFunLike.congr_fun
          (absoluteAbelianizationToLimit_comp_localArtinMap
            (k := k) p) (integerUnitsHom k u)]
      rw [finiteArtinConeLift_π]
      rfl
    refine ⟨absoluteAbelianizationToLimit (k := k) a, haC, ?_⟩
    exact hproj.trans hu
  have hyC : absoluteAbelianizationToLimit (k := k) y ∈ C := by
    apply ProfiniteGrp.mem_closed_of_forall_mem_projection_image
      (limit.cone D) (limit.isLimit D) hC.isClosed
    intro E
    exact hcoords E.unop
  obtain ⟨a, haA, hay⟩ := hyC
  have hay' : a = y :=
    absoluteAbelianizationToLimit_injective (k := k) hay
  simpa [A, hay'] using haA

/-! ## Finite-coordinate assembly over an arbitrary integer coefficient ring

The assembly above pins the base field to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **If integer units represent the projected abelianized inertia at every finite abelian layer,
then every global abelianized inertia element lies in the local Artin image of the integer units
over an arbitrary integer coefficient ring.**  This is
`inertiaImage_subset_localArtinMap_integerUnits_image_of_finite` for a base field in any
universe. -/
theorem inertiaImage_subset_localArtinMapOfCoeff_integerUnits_image_of_finite
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hfinite : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      Set.range (fun u : 𝒪[k]ˣ ↦
        finiteLayerArtinHomOfCoeff R (k := k) p E (integerUnitsHom k u)) =
        (fun y : TopologicalAbelianization
            (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ↦
          (limit.π
            (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
              forget₂ FiniteGrp ProfiniteGrp)
            (Opposite.op E)).hom
              (absoluteAbelianizationToLimit (k := k) y)) ''
          (inertiaImage (k := k) : Set _)) :
    (inertiaImage (k := k) : Set _) ⊆
      (localArtinMapOfCoeff R (k := k) p) ''
        Set.range (integerUnitsHom k) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let I := FiniteAbelianIntermediateField k (AlgebraicClosure k)
  letI : IsCofiltered Iᵒᵖ :=
    { nonempty := by
        let E₀ : FiniteGaloisIntermediateField k (AlgebraicClosure k) := ⊥
        have hE₀ : IsAbelianGalois k E₀.1 := by
          change IsAbelianGalois k
            (⊥ : IntermediateField k (AlgebraicClosure k))
          infer_instance
        exact ⟨Opposite.op ⟨E₀, hE₀⟩⟩
      cone_objs := fun E M ↦ by
        let N := (finiteAbelian_sup E.unop M.unop).1
        exact ⟨Opposite.op N,
          (homOfLE (finiteAbelian_sup E.unop M.unop).2.1).op,
          (homOfLE (finiteAbelian_sup E.unop M.unop).2.2.1).op,
          trivial⟩
      cone_maps := fun {X Y} f g ↦
        ⟨X, 𝟙 X, Subsingleton.elim _ _⟩ }
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let A : Set (TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
    (localArtinMapOfCoeff R (k := k) p) '' Set.range (integerUnitsHom k)
  let C : Set ↥(limit D : ProfiniteGrp) :=
    absoluteAbelianizationToLimit (k := k) '' A
  have hC : IsCompact C :=
    (localArtinMapOfCoeff_integerUnits_image_isCompact R (K := k) p).image
      (absoluteAbelianizationToLimit (k := k)).continuous
  intro y hy
  have hcoords : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      (limit.π D (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k) y) ∈
        (limit.π D (Opposite.op E)).hom '' C := by
    intro E
    have hyErange :
        (limit.π D (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y) ∈
          Set.range (fun u : 𝒪[k]ˣ ↦
            finiteLayerArtinHomOfCoeff R (k := k) p E
              (integerUnitsHom k u)) := by
      rw [hfinite E]
      exact ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := hyErange
    let a := (localArtinMapOfCoeff R (k := k) p) (integerUnitsHom k u)
    have haA : a ∈ A := ⟨integerUnitsHom k u, ⟨u, rfl⟩, rfl⟩
    have haC : absoluteAbelianizationToLimit (k := k) a ∈ C := ⟨a, haA, rfl⟩
    have hproj :
        (limit.π D (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) a) =
          finiteLayerArtinHomOfCoeff R (k := k) p E
            (integerUnitsHom k u) := by
      rw [show absoluteAbelianizationToLimit (k := k) a =
          finiteArtinConeLiftOfCoeff R (k := k) p (integerUnitsHom k u) from
        DFunLike.congr_fun
          (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff
            R (k := k) p) (integerUnitsHom k u)]
      rw [finiteArtinConeLiftOfCoeff_π]
      rfl
    refine ⟨absoluteAbelianizationToLimit (k := k) a, haC, ?_⟩
    exact hproj.trans hu
  have hyC : absoluteAbelianizationToLimit (k := k) y ∈ C := by
    apply ProfiniteGrp.mem_closed_of_forall_mem_projection_image
      (limit.cone D) (limit.isLimit D) hC.isClosed
    intro E
    exact hcoords E.unop
  obtain ⟨a, haA, hay⟩ := hyC
  have hay' : a = y :=
    absoluteAbelianizationToLimit_injective (k := k) hay
  simpa [A, hay'] using haA

end OfCoeff

end LocalFieldBasics
