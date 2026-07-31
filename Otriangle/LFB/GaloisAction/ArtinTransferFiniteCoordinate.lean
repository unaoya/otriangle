import Otriangle.LFB.GaloisAction.GaloisTransferFiniteCoordinate
import Otriangle.LFB.GaloisAction.FiniteArtinAbelianization
import Otriangle.LFB.GaloisAction.FiniteArtinTransfer
import Otriangle.LFB.Extension.FiniteExtensionLocalPackage

/-!
# Finite Artin coordinates and absolute transfer

This module assembles the canonical finite-roof transfer coordinate, the finite Galois source
coordinate of the local Artin map, represented finite Artin transfer, and finite Artin deflation.
The result identifies every finite abelian coordinate of absolute Galois transfer with the finite
Artin map of the included unit.

## Main result

- `artin_transfer_finiteCoordinate`: absolute transfer of the local Artin map has the expected
  finite-layer Artin coordinate.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Deflation of a represented roof coordinate lands in the canonical finite-layer Artin
coordinate.  The target package is installed in exactly `finiteLayerArtinHom`'s order, so no
target local or p-adic package escapes through the statement. -/
private theorem finiteArtinAbelianization_deflation_mk_eq_finiteLayer
    {K N : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] N]
    (M : FiniteAbelianIntermediateField K (AlgebraicClosure K))
    [Algebra M.1 N] [FiniteDimensional M.1 N] [IsScalarTower K M.1 N]
    (x : Kˣ) :
    Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom K M.1 N))
        (finiteArtinAbelianizationQuotientAddEquiv
          (K := K) (N := N) p
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))).toMul =
      Abelianization.of (finiteLayerArtinHom (k := K) p M x) := by
  let PM := finiteExtensionLocalPackage K M.1
  letI : ValuativeRel M.1 := PM.valuativeRelE
  letI : TopologicalSpace M.1 := PM.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := PM.localFieldE
  letI : ValuativeExtension K M.1 := PM.valuativeExtensionKE
  letI : IsAbelianGalois K M.1 := M.2
  letI : IsScalarTower ℚ_[p] K M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] K M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := M.1)
  letI : ValuativeExtension M.1 N :=
    valuativeExtension_of_local_tower_general (K := K) (E := M.1) (M := N)

  let qN := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let qM := normQuotientTransition (K := K) (E := M.1) (M := N) qN
  have hDef := congrArg Additive.toMul
    (finiteArtinAbelianization_deflation
      (K := K) (E := M.1) (N := N) p qN)
  change Abelianization.of
      ((finiteArtinQuotientAddEquiv (K := K) (E := M.1) p
        (Additive.ofMul qM)).toMul) =
    Abelianization.map
      (towerAutHom (IsScalarTower.toAlgHom K M.1 N))
      (finiteArtinAbelianizationQuotientAddEquiv
        (K := K) (N := N) p (Additive.ofMul qN)).toMul at hDef
  have hqM : qM = (QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := M.1)).range) x := by
    dsimp only [qM, qN]
    exact normQuotientTransition_mk (K := K) (E := M.1) (M := N) x
  have hFinite :
      (finiteArtinQuotientAddEquiv (K := K) (E := M.1) p
        (Additive.ofMul qM)).toMul =
        finiteArtinHom (K := K) (E := M.1) p x := by
    rw [finiteArtinHom_apply, hqM]
  have hLayer :
      finiteLayerArtinHom (k := K) p M x =
        finiteArtinHom (K := K) (E := M.1) p x := by
    rfl
  calc
    _ = Abelianization.of
        ((finiteArtinQuotientAddEquiv (K := K) (E := M.1) p
          (Additive.ofMul qM)).toMul) := hDef.symm
    _ = Abelianization.of (finiteArtinHom (K := K) (E := M.1) p x) :=
      congrArg Abelianization.of hFinite
    _ = Abelianization.of (finiteLayerArtinHom (k := K) p M x) :=
      congrArg Abelianization.of hLayer.symm

variable {k : Type} [Field k]
  [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {L : Type} [Field L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [CharZero k]

/-- Finite-layer coordinates of absolute transfer carry the local Artin map of a base-field unit
to the finite Artin map of that unit included into the extension field. -/
theorem artin_transfer_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := L)
          (galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
            (localArtinMap (k := k) p x))) =
      finiteLayerArtinHom (k := L) p M
        (Units.map (algebraMap k L).toMonoidHom x) := by
  classical
  letI : IsScalarTower k M.1 (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let N := TransferFiniteGaloisRoofType (k := k) M
  letI : Algebra L N := RingHom.toAlgebra
    ((algebraMap M.1 N).comp (algebraMap L M.1))
  letI : IsScalarTower L M.1 N :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsScalarTower k L N :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : FiniteDimensional k M.1 := FiniteDimensional.trans k L M.1
  letI : FiniteDimensional k N := by infer_instance
  letI : IsGalois k N := by
    letI : IsGalois k (AlgebraicClosure L) := by infer_instance
    infer_instance
  letI : FiniteDimensional L N := FiniteDimensional.right k L N
  letI : IsGalois L N := IsGalois.tower_top_of_isGalois k L N
  letI : FiniteDimensional M.1 N := FiniteDimensional.right L M.1 N

  let PN := finiteExtensionLocalPackage L N
  letI : ValuativeRel N := PN.valuativeRelE
  letI : TopologicalSpace N := PN.topologicalSpaceE
  letI : IsNonarchimedeanLocalField N := PN.localFieldE
  letI : ValuativeExtension L N := PN.valuativeExtensionKE
  letI : ValuativeExtension k N :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := N)
  letI algebraQpN : Algebra ℚ_[p] N :=
    ((algebraMap k N).comp (algebraMap ℚ_[p] k)).toAlgebra
  letI moduleQpN : Module ℚ_[p] N := Algebra.toModule
  letI : IsScalarTower ℚ_[p] k N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] N :=
    FiniteDimensional.trans ℚ_[p] k N
  letI : ValuativeExtension ℚ_[p] N :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := N)
  letI : IsScalarTower ℚ_[p] L N :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] k N]
      rw [IsScalarTower.algebraMap_apply k L N]
      rw [← IsScalarTower.algebraMap_apply ℚ_[p] k L]

  let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
  let y := Units.map (algebraMap k L).toMonoidHom x
  let qK := (QuotientGroup.mk'
    (fieldNormUnits (k := k) (L := N)).range) x
  let qL := (QuotientGroup.mk'
    (fieldNormUnits (k := L) (L := N)).range) y
  have hRoof := galAbelianizationTransferHomOfEquiv_finiteCoordinate_roof
    (k := k) (L := L) ι M (localArtinMap (k := k) p x)
  have hSource := localArtinMap_finiteGaloisAbelianizationCoordinate
    (K := k) (N := N) p i x
  have hTransfer :
      finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (finiteArtinAbelianizationQuotientAddEquiv
            (K := k) (N := N) p (Additive.ofMul qK)).toMul =
        (finiteArtinAbelianizationQuotientAddEquiv
          (K := L) (N := N) p (Additive.ofMul qL)).toMul := by
    dsimp only [qK, qL, y]
    exact congrArg Additive.toMul
      (finiteArtinAbelianization_transfer_mk
        (K := k) (L := L) (N := N) p x).symm
  have hEndpoint :=
    finiteArtinAbelianization_deflation_mk_eq_finiteLayer
      (K := L) (N := N) p M y

  letI : IsAbelianGalois L M.1 := M.2
  letI : CommGroup (M.1 ≃ₐ[L] M.1) :=
    { (inferInstance : Group (M.1 ≃ₐ[L] M.1)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  apply (Abelianization.equivOfComm (H := M.1 ≃ₐ[L] M.1)).injective
  change Abelianization.of _ = Abelianization.of _
  calc
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (absoluteFiniteGaloisAbelianizedCoordinate i
            (localArtinMap (k := k) p x))) := hRoof
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (finiteArtinAbelianizationQuotientAddEquiv
            (K := k) (N := N) p (Additive.ofMul qK)).toMul) := by
      exact congrArg
        (fun z => Abelianization.map
          (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
          (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N) z))
        hSource
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteArtinAbelianizationQuotientAddEquiv
          (K := L) (N := N) p (Additive.ofMul qL)).toMul := by
      exact congrArg
        (Abelianization.map (towerAutHom (IsScalarTower.toAlgHom L M.1 N)))
        hTransfer
    _ = Abelianization.of (finiteLayerArtinHom (k := L) p M y) := hEndpoint

/-! ## Finite Artin coordinates of transfer over an arbitrary integer coefficient ring

The statements above pin the base fields to `Type 0` through the local Artin map.  The companions
below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for base fields in
any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Deflation of a represented roof coordinate over an arbitrary integer coefficient ring lands in
the canonical finite-layer Artin coordinate.  This is
`finiteArtinAbelianization_deflation_mk_eq_finiteLayer` for a base field in any universe. -/
private theorem finiteArtinAbelianizationOfCoeff_deflation_mk_eq_finiteLayer
    {K N : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] N]
    (M : FiniteAbelianIntermediateField K (AlgebraicClosure K))
    [Algebra M.1 N] [FiniteDimensional M.1 N] [IsScalarTower K M.1 N]
    (x : Kˣ) :
    Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom K M.1 N))
        (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
          (K := K) (N := N) p
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))).toMul =
      Abelianization.of (finiteLayerArtinHomOfCoeff R (k := K) p M x) := by
  let PM := finiteExtensionLocalPackage K M.1
  letI : ValuativeRel M.1 := PM.valuativeRelE
  letI : TopologicalSpace M.1 := PM.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := PM.localFieldE
  letI : ValuativeExtension K M.1 := PM.valuativeExtensionKE
  letI : IsAbelianGalois K M.1 := M.2
  letI : IsScalarTower ℚ_[p] K M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] K M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := M.1)
  letI : ValuativeExtension M.1 N :=
    valuativeExtension_of_local_tower_general (K := K) (E := M.1) (M := N)

  let qN := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let qM := normQuotientTransition (K := K) (E := M.1) (M := N) qN
  have hDef := congrArg Additive.toMul
    (finiteArtinAbelianizationOfCoeff_deflation R
      (K := K) (E := M.1) (N := N) p qN)
  change Abelianization.of
      ((finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := M.1) p
        (Additive.ofMul qM)).toMul) =
    Abelianization.map
      (towerAutHom (IsScalarTower.toAlgHom K M.1 N))
      (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
        (K := K) (N := N) p (Additive.ofMul qN)).toMul at hDef
  have hqM : qM = (QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := M.1)).range) x := by
    dsimp only [qM, qN]
    exact normQuotientTransition_mk (K := K) (E := M.1) (M := N) x
  have hFinite :
      (finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := M.1) p
        (Additive.ofMul qM)).toMul =
        finiteArtinHomOfCoeff R (K := K) (E := M.1) p x := by
    rw [finiteArtinHomOfCoeff_apply, hqM]
  have hLayer :
      finiteLayerArtinHomOfCoeff R (k := K) p M x =
        finiteArtinHomOfCoeff R (K := K) (E := M.1) p x := by
    rfl
  calc
    _ = Abelianization.of
        ((finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := M.1) p
          (Additive.ofMul qM)).toMul) := hDef.symm
    _ = Abelianization.of (finiteArtinHomOfCoeff R (K := K) (E := M.1) p x) :=
      congrArg Abelianization.of hFinite
    _ = Abelianization.of (finiteLayerArtinHomOfCoeff R (k := K) p M x) :=
      congrArg Abelianization.of hLayer.symm

variable {k : Type u} [Field k]
  [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {L : Type u} [Field L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [CharZero k]

/-- **Finite-layer coordinates of absolute transfer over an arbitrary integer coefficient ring**
carry the local Artin map of a base-field unit to the finite Artin map of that unit included into
the extension field.  This is `artin_transfer_finiteCoordinate` for base fields in any
universe. -/
theorem artinOfCoeff_transfer_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := L)
          (galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
            (localArtinMapOfCoeff R (k := k) p x))) =
      finiteLayerArtinHomOfCoeff R (k := L) p M
        (Units.map (algebraMap k L).toMonoidHom x) := by
  classical
  letI : IsScalarTower k M.1 (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let N := TransferFiniteGaloisRoofType (k := k) M
  letI : Algebra L N := RingHom.toAlgebra
    ((algebraMap M.1 N).comp (algebraMap L M.1))
  letI : IsScalarTower L M.1 N :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsScalarTower k L N :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : FiniteDimensional k M.1 := FiniteDimensional.trans k L M.1
  letI : FiniteDimensional k N := by infer_instance
  letI : IsGalois k N := by
    letI : IsGalois k (AlgebraicClosure L) := by infer_instance
    infer_instance
  letI : FiniteDimensional L N := FiniteDimensional.right k L N
  letI : IsGalois L N := IsGalois.tower_top_of_isGalois k L N
  letI : FiniteDimensional M.1 N := FiniteDimensional.right L M.1 N

  let PN := finiteExtensionLocalPackage L N
  letI : ValuativeRel N := PN.valuativeRelE
  letI : TopologicalSpace N := PN.topologicalSpaceE
  letI : IsNonarchimedeanLocalField N := PN.localFieldE
  letI : ValuativeExtension L N := PN.valuativeExtensionKE
  letI : ValuativeExtension k N :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := N)
  letI algebraQpN : Algebra ℚ_[p] N :=
    ((algebraMap k N).comp (algebraMap ℚ_[p] k)).toAlgebra
  letI moduleQpN : Module ℚ_[p] N := Algebra.toModule
  letI : IsScalarTower ℚ_[p] k N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] N :=
    FiniteDimensional.trans ℚ_[p] k N
  letI : ValuativeExtension ℚ_[p] N :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := N)
  letI : IsScalarTower ℚ_[p] L N :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] k N]
      rw [IsScalarTower.algebraMap_apply k L N]
      rw [← IsScalarTower.algebraMap_apply ℚ_[p] k L]

  let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
  let y := Units.map (algebraMap k L).toMonoidHom x
  let qK := (QuotientGroup.mk'
    (fieldNormUnits (k := k) (L := N)).range) x
  let qL := (QuotientGroup.mk'
    (fieldNormUnits (k := L) (L := N)).range) y
  have hRoof := galAbelianizationTransferHomOfEquiv_finiteCoordinate_roof
    (k := k) (L := L) ι M (localArtinMapOfCoeff R (k := k) p x)
  have hSource := localArtinMapOfCoeff_finiteGaloisAbelianizationCoordinate R
    (K := k) (N := N) p i x
  have hTransfer :
      finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
            (K := k) (N := N) p (Additive.ofMul qK)).toMul =
        (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
          (K := L) (N := N) p (Additive.ofMul qL)).toMul := by
    dsimp only [qK, qL, y]
    exact congrArg Additive.toMul
      (finiteArtinAbelianizationOfCoeff_transfer_mk R
        (K := k) (L := L) (N := N) p x).symm
  have hEndpoint :=
    finiteArtinAbelianizationOfCoeff_deflation_mk_eq_finiteLayer R
      (K := L) (N := N) p M y

  letI : IsAbelianGalois L M.1 := M.2
  letI : CommGroup (M.1 ≃ₐ[L] M.1) :=
    { (inferInstance : Group (M.1 ≃ₐ[L] M.1)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  apply (Abelianization.equivOfComm (H := M.1 ≃ₐ[L] M.1)).injective
  change Abelianization.of _ = Abelianization.of _
  calc
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (absoluteFiniteGaloisAbelianizedCoordinate i
            (localArtinMapOfCoeff R (k := k) p x))) := hRoof
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N)
          (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
            (K := k) (N := N) p (Additive.ofMul qK)).toMul) := by
      exact congrArg
        (fun z => Abelianization.map
          (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
          (finiteGaloisAbelianizationTransfer (K := k) (L := L) (N := N) z))
        hSource
    _ = Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1 N))
        (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
          (K := L) (N := N) p (Additive.ofMul qL)).toMul := by
      exact congrArg
        (Abelianization.map (towerAutHom (IsScalarTower.toAlgHom L M.1 N)))
        hTransfer
    _ = Abelianization.of (finiteLayerArtinHomOfCoeff R (k := L) p M y) := hEndpoint

end OfCoeff

end LocalFieldBasics
