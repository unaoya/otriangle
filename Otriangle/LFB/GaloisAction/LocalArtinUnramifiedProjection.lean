import Otriangle.LFB.GaloisAction.LocalArtinMap
import Otriangle.LFB.GaloisAction.FiniteArtinConeUnramified

/-!
# Finite unramified projections of the local Artin map

This file computes each canonically packaged finite unramified projection of the production local
Artin map.  The result combines the existing chosen-limit projection law with the arithmetic
Frobenius formula for the corresponding finite Artin cone component.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The projection of the local Artin map to a canonically packaged finite unramified layer sends
an element to arithmetic Frobenius raised to its base-field order. -/
theorem localArtinMap_finiteProjection_eq_arithFrobenius_zpow
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    let P := finiteExtensionLocalPackage k E.1
    letI : ValuativeRel E.1 := P.valuativeRelE
    letI : TopologicalSpace E.1 := P.topologicalSpaceE
    letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
    letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
    letI : IsAbelianGalois k E.1 := E.2
    letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
    letI : FiniteDimensional ℚ_[p] E.1 :=
      FiniteDimensional.trans ℚ_[p] k E.1
    letI : ValuativeExtension ℚ_[p] E.1 :=
      valuativeExtension_trans_of_tower
        (A := ℚ_[p]) (K := k) (E := E.1)
    ∀ (hE : IsUnramifiedLocalExt k E.1) (x : kˣ),
      (limit.π
        (finiteAbelianGalFunctor
          (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (localArtinMap (k := k) p x)) =
        arithFrobenius k E.1 hE ^
          Multiplicative.toAdd (ordHom k x) := by
  dsimp only
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower
      (A := ℚ_[p]) (K := k) (E := E.1)
  intro hE x
  calc
    _ = (finiteArtinCone (k := k) p).hom E x := by
      rw [show absoluteAbelianizationToLimit (k := k)
          (localArtinMap (k := k) p x) =
            finiteArtinConeLift (k := k) p x from
        DFunLike.congr_fun
          (absoluteAbelianizationToLimit_comp_localArtinMap
            (k := k) p) x]
      exact finiteArtinConeLift_π (k := k) p E x
    _ = _ :=
      finiteArtinCone_apply_eq_arithFrobenius_zpow p E hE x

/-! ## Finite unramified projections over an arbitrary integer coefficient ring

The computation above pins the base field to `Type 0` through the finite Artin cone.  The
companion below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a
base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **The projection of the local Artin map over an arbitrary integer coefficient ring to a
canonically packaged finite unramified layer sends an element to arithmetic Frobenius raised to
its base-field order.**  This is `localArtinMap_finiteProjection_eq_arithFrobenius_zpow` for a
base field in any universe. -/
theorem localArtinMapOfCoeff_finiteProjection_eq_arithFrobenius_zpow
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    let P := finiteExtensionLocalPackage k E.1
    letI : ValuativeRel E.1 := P.valuativeRelE
    letI : TopologicalSpace E.1 := P.topologicalSpaceE
    letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
    letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
    letI : IsAbelianGalois k E.1 := E.2
    letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
    letI : FiniteDimensional ℚ_[p] E.1 :=
      FiniteDimensional.trans ℚ_[p] k E.1
    letI : ValuativeExtension ℚ_[p] E.1 :=
      valuativeExtension_trans_of_tower
        (A := ℚ_[p]) (K := k) (E := E.1)
    ∀ (hE : IsUnramifiedLocalExt k E.1) (x : kˣ),
      (limit.π
        (finiteAbelianGalFunctor
          (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (localArtinMapOfCoeff R (k := k) p x)) =
        arithFrobenius k E.1 hE ^
          Multiplicative.toAdd (ordHom k x) := by
  dsimp only
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower
      (A := ℚ_[p]) (K := k) (E := E.1)
  intro hE x
  calc
    _ = (finiteArtinConeOfCoeff R (k := k) p).hom E x := by
      rw [show absoluteAbelianizationToLimit (k := k)
          (localArtinMapOfCoeff R (k := k) p x) =
            finiteArtinConeLiftOfCoeff R (k := k) p x from
        DFunLike.congr_fun
          (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff
            R (k := k) p) x]
      exact finiteArtinConeLiftOfCoeff_π R (k := k) p E x
    _ = _ :=
      finiteArtinConeOfCoeff_apply_eq_arithFrobenius_zpow R p E hE x

end OfCoeff

end LocalFieldBasics
