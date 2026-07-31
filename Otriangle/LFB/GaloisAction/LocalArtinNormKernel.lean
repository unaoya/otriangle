import Otriangle.LFB.Extension.NormSubgroup
import Otriangle.LFB.GaloisAction.LocalArtinMap

/-!
# Finite-layer norm kernels of the local Artin map

This module identifies the kernel of every canonical finite-layer Artin map with its field-norm
range.  It then reduces injectivity of the absolute local Artin map to point separation by all
finite abelian norm ranges.  For p-adic base fields, each such range is also open and of finite
index.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The kernel of a canonical finite-layer Artin map is its field-norm range. -/
theorem finiteLayerArtinHom_ker
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteLayerArtinHom (k := k) p E).ker =
      (fieldNormUnits (k := k) (L := E.1)).range := by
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
  change (finiteArtinHom (K := k) (E := E.1) p).ker = _
  exact finiteArtinHom_ker (K := k) (E := E.1) p

/-- If the absolute local Artin map sends an element to one, that element belongs to the norm
range from every finite abelian layer. -/
theorem localArtinMap_eq_one_imp_mem_finiteLayerNormRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (x : kˣ) (hx : localArtinMap (k := k) p x = 1)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    x ∈ (fieldNormUnits (k := k) (L := E.1)).range := by
  have hcompare := DFunLike.congr_fun
    (absoluteAbelianizationToLimit_comp_localArtinMap (k := k) p) x
  change absoluteAbelianizationToLimit (k := k)
      (localArtinMap (k := k) p x) = finiteArtinConeLift (k := k) p x at hcompare
  rw [hx, map_one] at hcompare
  have hxLimit : finiteArtinConeLift (k := k) p x = 1 := hcompare.symm
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  have hcoord := congrArg (fun z => (limit.π D (Opposite.op E)).hom z) hxLimit
  rw [finiteArtinConeLift_π (k := k) p E x] at hcoord
  simp only [map_one] at hcoord
  change finiteLayerArtinHom (k := k) p E x = 1 at hcoord
  have hxker : x ∈ (finiteLayerArtinHom (k := k) p E).ker := hcoord
  rw [finiteLayerArtinHom_ker (k := k) p E] at hxker
  exact hxker

/-- Separation by all finite-layer norm ranges implies injectivity of the absolute local Artin
map. -/
theorem localArtinMap_injective_of_finiteLayerNorm_separation
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hsep : ∀ x : kˣ,
      (∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
        x ∈ (fieldNormUnits (k := k) (L := E.1)).range) → x = 1) :
    Function.Injective (localArtinMap (k := k) p) := by
  let f : kˣ →* TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :=
    (localArtinMap (k := k) p).toMonoidHom
  change Function.Injective f
  refine (MonoidHom.ker_eq_bot_iff f).mp ?_
  ext x
  constructor
  · intro hx
    have hxone : localArtinMap (k := k) p x = 1 := hx
    have hx_eq_one := hsep x (fun E =>
      localArtinMap_eq_one_imp_mem_finiteLayerNormRange (k := k) p x hxone E)
    simp [hx_eq_one]
  · intro hx
    have hx_eq_one : x = 1 := by simpa using hx
    change f x = 1
    rw [hx_eq_one, map_one]

/-- Every finite-layer norm range in the p-adic tower is open and has finite index. -/
theorem finiteLayerNormRange_open_finiteIndex
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    IsOpen ((fieldNormUnits (k := k) (L := E.1)).range : Set kˣ) ∧
      (fieldNormUnits (k := k) (L := E.1)).range.FiniteIndex := by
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
  exact fieldNorm_range_open_finiteIndex_padic (k := k) (L := E.1) p

/-! ## Finite-layer norm kernels over an arbitrary integer coefficient ring

The statements above pin the base field to `Type 0` through the finite Artin homomorphisms.  The
companions below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for a
base field in any universe.
-/

section OfCoeff

/-- The kernel of a canonical finite-layer Artin map is its field-norm range. -/
theorem finiteLayerArtinHomOfCoeff_ker
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteLayerArtinHomOfCoeff R (k := k) p E).ker =
      (fieldNormUnits (k := k) (L := E.1)).range := by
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
  change (finiteArtinHomOfCoeff R (K := k) (E := E.1) p).ker = _
  exact finiteArtinHomOfCoeff_ker R (K := k) (E := E.1) p

/-- If the absolute local Artin map sends an element to one, that element belongs to the norm
range from every finite abelian layer. -/
theorem localArtinMapOfCoeff_eq_one_imp_mem_finiteLayerNormRange
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (x : kˣ) (hx : localArtinMapOfCoeff R (k := k) p x = 1)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    x ∈ (fieldNormUnits (k := k) (L := E.1)).range := by
  have hcompare := DFunLike.congr_fun
    (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff R (k := k) p) x
  change absoluteAbelianizationToLimit (k := k)
      (localArtinMapOfCoeff R (k := k) p x) = finiteArtinConeLiftOfCoeff R (k := k) p x at hcompare
  rw [hx, map_one] at hcompare
  have hxLimit : finiteArtinConeLiftOfCoeff R (k := k) p x = 1 := hcompare.symm
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  have hcoord := congrArg (fun z => (limit.π D (Opposite.op E)).hom z) hxLimit
  rw [finiteArtinConeLiftOfCoeff_π R (k := k) p E x] at hcoord
  simp only [map_one] at hcoord
  change finiteLayerArtinHomOfCoeff R (k := k) p E x = 1 at hcoord
  have hxker : x ∈ (finiteLayerArtinHomOfCoeff R (k := k) p E).ker := hcoord
  rw [finiteLayerArtinHomOfCoeff_ker R (k := k) p E] at hxker
  exact hxker

/-- Separation by all finite-layer norm ranges implies injectivity of the absolute local Artin
map. -/
theorem localArtinMapOfCoeff_injective_of_finiteLayerNorm_separation
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (hsep : ∀ x : kˣ,
      (∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
        x ∈ (fieldNormUnits (k := k) (L := E.1)).range) → x = 1) :
    Function.Injective (localArtinMapOfCoeff R (k := k) p) := by
  let f : kˣ →* TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :=
    (localArtinMapOfCoeff R (k := k) p).toMonoidHom
  change Function.Injective f
  refine (MonoidHom.ker_eq_bot_iff f).mp ?_
  ext x
  constructor
  · intro hx
    have hxone : localArtinMapOfCoeff R (k := k) p x = 1 := hx
    have hx_eq_one := hsep x (fun E =>
      localArtinMapOfCoeff_eq_one_imp_mem_finiteLayerNormRange R (k := k) p x hxone E)
    simp [hx_eq_one]
  · intro hx
    have hx_eq_one : x = 1 := by simpa using hx
    change f x = 1
    rw [hx_eq_one, map_one]


end OfCoeff

end LocalFieldBasics
