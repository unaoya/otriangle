import Otriangle.LFB.GaloisAction.FiniteArtinCone
import Otriangle.LFB.GaloisAction.FiniteArtinUnramifiedFrobenius

/-!
# The finite Artin cone on an unramified layer

This module identifies the component of the finite Artin cone at a canonically packaged finite
unramified layer with the corresponding integral power of arithmetic Frobenius.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- On a canonically packaged finite unramified layer, the finite Artin cone component sends an
element to arithmetic Frobenius raised to its base-field order. -/
theorem finiteArtinCone_apply_eq_arithFrobenius_zpow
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
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
    ∀ (hE : IsUnramifiedLocalExt k E.1) (x : kˣ),
      (finiteArtinCone (k := k) p).hom E x =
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
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  intro hE x
  change finiteArtinHom (K := k) (E := E.1) p x = _
  exact finiteArtinHom_eq_arithFrobenius_zpow p hE x

/-! ## The unramified cone component over an arbitrary integer coefficient ring

The identification above pins the base field to `Type 0`.  The companion below runs the same
argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **On a canonically packaged finite unramified layer, the component of the finite Artin cone
over an arbitrary integer coefficient ring sends an element to arithmetic Frobenius raised to its
base-field order.**  This is `finiteArtinCone_apply_eq_arithFrobenius_zpow` for a base field in
any universe. -/
theorem finiteArtinConeOfCoeff_apply_eq_arithFrobenius_zpow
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
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
    ∀ (hE : IsUnramifiedLocalExt k E.1) (x : kˣ),
      (finiteArtinConeOfCoeff R (k := k) p).hom E x =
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
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  intro hE x
  change finiteArtinHomOfCoeff R (K := k) (E := E.1) p x = _
  exact finiteArtinHomOfCoeff_eq_arithFrobenius_zpow R p hE x

end OfCoeff

end LocalFieldBasics
