import Otriangle.LFB.GaloisAction.LocalArtinUnramifiedProjection
import Otriangle.LFB.GaloisAction.CanonicalUnramifiedFiniteAbelian

/-!
# Residue exponents of local Artin representatives

This module computes the residue Frobenius exponent of any absolute-Galois representative of a
local Artin class.  The proof compares restriction to a canonical unramified layer with the finite
local Artin projection, then uses the normalized finite-residue Frobenius coordinate.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel IsMulCommutative

noncomputable section

namespace LocalFieldBasics

universe u

/-- Install the finite-extension package while retaining canonical unramifiedness. -/
private theorem canonicalLayer_finiteExtensionPackage_unramified
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
    let P := finiteExtensionLocalPackage k U
    letI : ValuativeRel U := P.valuativeRelE
    letI : TopologicalSpace U := P.topologicalSpaceE
    letI : IsNonarchimedeanLocalField U := P.localFieldE
    letI : ValuativeExtension k U := P.valuativeExtensionKE
    IsUnramifiedLocalExt k U := by
  dsimp only
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let P := finiteExtensionLocalPackage k U
  letI : ValuativeRel U := P.valuativeRelE
  letI : TopologicalSpace U := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField U := P.localFieldE
  letI : ValuativeExtension k U := P.valuativeExtensionKE
  exact (canonicalUnramifiedLayer_package (k := k) d).unramified

/-- The normalized cyclic coordinate on the Galois group of a canonical unramified layer. -/
private noncomputable def canonicalUnramifiedGalCoordinate
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    (↥(canonicalUnramifiedLayer (k := k) d.val) ≃ₐ[k]
        ↥(canonicalUnramifiedLayer (k := k) d.val)) ≃*
      Multiplicative (ZMod d.val) := by
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let Q := canonicalUnramifiedLayer_package (k := k) d
  let hdeg : Module.finrank 𝓀[k] 𝓀[U] = d.val :=
    Q.unramified.trans Q.finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let transport : Multiplicative (ZMod (Module.finrank 𝓀[k] 𝓀[U])) ≃*
      Multiplicative (ZMod d.val) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hdeg).toAddEquiv
  exact (residueGalEquiv k U Q.unramified).trans
    ((finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])).trans transport)

/-- The public residue exponent is the canonical-layer restriction coordinate. -/
private theorem residueExponentMap_eq_canonicalUnramifiedGalCoordinate
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    residueExponentMap (k := k) ⟨d.val, d.ne_zero⟩ σ =
      canonicalUnramifiedGalCoordinate (k := k) d
        ((AlgEquiv.restrictNormalHom
          ↥(canonicalUnramifiedLayer (k := k) d.val)) σ) := by
  rfl

/-- The canonical-layer coordinate sends arithmetic Frobenius to one. -/
private theorem canonicalUnramifiedGalCoordinate_arithFrobenius
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
    canonicalUnramifiedGalCoordinate (k := k) d
        (arithFrobenius k U
          (canonicalUnramifiedLayer_package (k := k) d).unramified) =
      Multiplicative.ofAdd (1 : ZMod d.val) := by
  dsimp only
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let Q := canonicalUnramifiedLayer_package (k := k) d
  let hdeg : Module.finrank 𝓀[k] 𝓀[U] = d.val :=
    Q.unramified.trans Q.finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  change (AddEquiv.toMultiplicative
      (ZMod.ringEquivCongr hdeg).toAddEquiv)
        (finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])
          (residueGalEquiv k U Q.unramified
            (arithFrobenius k U Q.unramified))) = _
  rw [residueGalEquiv_arithFrobenius, finiteResidueGalZMod_frobenius]
  simp

/-- Restriction of a local Artin representative is the prescribed arithmetic Frobenius power. -/
private theorem canonicalRestriction_eq_arithFrobenius_zpow_of_mk_eq_localArtinMap
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ)
    (hσ : topologicalAbelianizationMk σ = localArtinMap (k := k) p x) :
    let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
    (AlgEquiv.restrictNormalHom U) σ =
      arithFrobenius k U
          (canonicalUnramifiedLayer_package (k := k) d).unramified ^
        Multiplicative.toAdd (ordHom k x) := by
  dsimp only
  let A := canonicalUnramifiedFiniteAbelian (k := k) d
  let P := finiteExtensionLocalPackage k A.1
  letI : ValuativeRel A.1 := P.valuativeRelE
  letI : TopologicalSpace A.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField A.1 := P.localFieldE
  letI : ValuativeExtension k A.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k A.1 := A.2
  letI : IsScalarTower ℚ_[p] k A.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] A.1 :=
    FiniteDimensional.trans ℚ_[p] k A.1
  letI : ValuativeExtension ℚ_[p] A.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := A.1)
  let hA : IsUnramifiedLocalExt k A.1 := by
    change IsUnramifiedLocalExt k
      ↥(canonicalUnramifiedLayer (k := k) d.val)
    exact canonicalLayer_finiteExtensionPackage_unramified (k := k) d
  have hproj := absoluteAbelianizationToLimit_proj_mk A σ
  rw [hσ] at hproj
  have hfinite :=
    localArtinMap_finiteProjection_eq_arithFrobenius_zpow p A hA x
  change (AlgEquiv.restrictNormalHom A.1) σ =
    arithFrobenius k A.1 hA ^ Multiplicative.toAdd (ordHom k x)
  exact hproj.symm.trans hfinite

/-- Convert the canonical restriction formula into the normalized residue exponent. -/
private theorem residueExponentMap_eq_of_canonicalRestriction
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (m : ℤ)
    (hrestrict :
      let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
      (AlgEquiv.restrictNormalHom U) σ =
        arithFrobenius k U
            (canonicalUnramifiedLayer_package (k := k) d).unramified ^ m) :
    residueExponentMap (k := k) ⟨d.val, d.ne_zero⟩ σ =
      Multiplicative.ofAdd ((m : ℤ) : ZMod d.val) := by
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  dsimp only at hrestrict
  rw [residueExponentMap_eq_canonicalUnramifiedGalCoordinate,
    hrestrict, map_zpow,
    canonicalUnramifiedGalCoordinate_arithFrobenius]
  apply Multiplicative.toAdd.injective
  simp

/-- Any absolute-Galois representative of a local Artin class has residue exponent equal to the
base-field order modulo the prescribed positive degree. -/
theorem residueExponentMap_eq_ord_of_mk_eq_localArtinMap
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ)
    (hσ : topologicalAbelianizationMk σ = localArtinMap (k := k) p x) :
    residueExponentMap (k := k) ⟨d.val, d.ne_zero⟩ σ =
      Multiplicative.ofAdd
        ((Multiplicative.toAdd (ordHom k x) : ℤ) : ZMod d.val) := by
  apply residueExponentMap_eq_of_canonicalRestriction
  exact canonicalRestriction_eq_arithFrobenius_zpow_of_mk_eq_localArtinMap
    p d σ x hσ

/-! ## Residue exponents over an arbitrary integer coefficient ring

The computations above pin the base field to `Type 0` through the local Artin map.  The companions
below run the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Restriction of a local Artin representative over an arbitrary integer coefficient ring is the
prescribed arithmetic Frobenius power. -/
private theorem canonicalRestriction_eq_arithFrobenius_zpow_of_mk_eq_localArtinMapOfCoeff
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ)
    (hσ : topologicalAbelianizationMk σ =
      localArtinMapOfCoeff R (k := k) p x) :
    let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
    (AlgEquiv.restrictNormalHom U) σ =
      arithFrobenius k U
          (canonicalUnramifiedLayer_package (k := k) d).unramified ^
        Multiplicative.toAdd (ordHom k x) := by
  dsimp only
  let A := canonicalUnramifiedFiniteAbelian (k := k) d
  let P := finiteExtensionLocalPackage k A.1
  letI : ValuativeRel A.1 := P.valuativeRelE
  letI : TopologicalSpace A.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField A.1 := P.localFieldE
  letI : ValuativeExtension k A.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k A.1 := A.2
  letI : IsScalarTower ℚ_[p] k A.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] A.1 :=
    FiniteDimensional.trans ℚ_[p] k A.1
  letI : ValuativeExtension ℚ_[p] A.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := A.1)
  let hA : IsUnramifiedLocalExt k A.1 := by
    change IsUnramifiedLocalExt k
      ↥(canonicalUnramifiedLayer (k := k) d.val)
    exact canonicalLayer_finiteExtensionPackage_unramified (k := k) d
  have hproj := absoluteAbelianizationToLimit_proj_mk A σ
  rw [hσ] at hproj
  have hfinite :=
    localArtinMapOfCoeff_finiteProjection_eq_arithFrobenius_zpow R p A hA x
  change (AlgEquiv.restrictNormalHom A.1) σ =
    arithFrobenius k A.1 hA ^ Multiplicative.toAdd (ordHom k x)
  exact hproj.symm.trans hfinite

/-- **Any absolute-Galois representative of a local Artin class over an arbitrary integer
coefficient ring has residue exponent equal to the base-field order modulo the prescribed positive
degree.**  This is `residueExponentMap_eq_ord_of_mk_eq_localArtinMap` for a base field in any
universe. -/
theorem residueExponentMap_eq_ord_of_mk_eq_localArtinMapOfCoeff
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ)
    (hσ : topologicalAbelianizationMk σ =
      localArtinMapOfCoeff R (k := k) p x) :
    residueExponentMap (k := k) ⟨d.val, d.ne_zero⟩ σ =
      Multiplicative.ofAdd
        ((Multiplicative.toAdd (ordHom k x) : ℤ) : ZMod d.val) := by
  apply residueExponentMap_eq_of_canonicalRestriction
  exact canonicalRestriction_eq_arithFrobenius_zpow_of_mk_eq_localArtinMapOfCoeff
    R p d σ x hσ

end OfCoeff

end LocalFieldBasics
