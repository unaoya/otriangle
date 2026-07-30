import Otriangle.LFB.GaloisAction.FiniteArtinAbelianization
import Otriangle.LFB.GaloisAction.FundamentalClassNakayamaTransfer

/-!
# Transfer of represented finite Artin coordinates

This module conjugates the finite-roof Nakayama transfer square through the norm-quotient and
positive `ULift` abelianization coordinates.  The resulting theorem identifies finite Galois
abelianization transfer on a class represented by a base-field unit.

## Main result

- `finiteArtinAbelianization_transfer_mk`: represented finite Artin coordinates commute with
  transfer from `Gal(N/K)` to `Gal(N/L)`.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Degree-zero base inclusion sends the inverse coordinate of a represented norm class to the
inverse coordinate of the represented included unit. -/
private theorem tateZeroUnitsBaseInclusion_inv_normQuotient_mk
    {K L N : Type} [Field K] [Field L] [Field N]
    [Algebra K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [IsScalarTower K L N]
    (x : Kˣ) :
    tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
        ((tate_zero_units_iso_normQuotient (k := K) (L := N)).inv
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))) =
      (tate_zero_units_iso_normQuotient (k := L) (L := N)).inv
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := L) (L := N)).range)
            (Units.map (algebraMap K L).toMonoidHom x))) := by
  let eK := tate_zero_units_iso_normQuotient (k := K) (L := N)
  let eL := tate_zero_units_iso_normQuotient (k := L) (L := N)
  apply (ModuleCat.mono_iff_injective eL.hom).1 inferInstance
  change eL.hom
      (tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
        (eK.inv _)) = eL.hom (eL.inv _)
  rw [tateZeroUnitsBaseInclusion_normQuotient]
  rw [eK.inv_hom_id_apply, eL.inv_hom_id_apply]
  rfl

/-- The transported degree-minus-two Tate transfer is the finite Galois abelianization transfer
in the standard positive `ULift` abelianization coordinate. -/
private theorem tateMinusTwoTrivialTransferOfMulEquiv_finiteGalois_isoAb
    {K L N : Type} [Field K] [Field L] [Field N]
    [Algebra K L] [FiniteDimensional K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [IsScalarTower K L N]
    (y : tateCohomology
      (Rep.trivial ℤ (N ≃ₐ[K] N) (ULift.{0} ℤ)) (-2)) :
    let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
    letI : Fintype H := Fintype.ofFinite H
    letI : H.FiniteIndex := by infer_instance
    tateMinusTwoTrivialIsoAbelianization
        (tateMinusTwoTrivialTransferOfMulEquiv H
          (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)) y) =
      (finiteGaloisAbelianizationTransfer
        (K := K) (L := L) (N := N)).toAdditive
        (tateMinusTwoTrivialIsoAbelianization y) := by
  dsimp only
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite H
  letI : H.FiniteIndex := by infer_instance
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  rw [show tateMinusTwoTrivialTransferOfMulEquiv H e =
      tateMinusTwoTrivialTransfer H ≫
        tateMinusTwoTrivialMap e.toMonoidHom from rfl]
  simp only [ConcreteCategory.comp_apply]
  rw [tateMinusTwoTrivialIsoAbelianization_map]
  rw [tateMinusTwoTrivialTransfer_isoAb]
  rfl

/-- The represented finite Artin coordinate commutes with finite Galois abelianization transfer. -/
theorem finiteArtinAbelianization_transfer_mk
    {K L N : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [ValuativeExtension L N]
    [IsScalarTower K L N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K N]
    [IsScalarTower ℚ_[p] L N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] N]
    (x : Kˣ) :
    finiteArtinAbelianizationQuotientAddEquiv
        (K := L) (N := N) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := L) (L := N)).range)
            (Units.map (algebraMap K L).toMonoidHom x))) =
      (finiteGaloisAbelianizationTransfer
        (K := K) (L := L) (N := N)).toAdditive
        (finiteArtinAbelianizationQuotientAddEquiv
          (K := K) (N := N) p
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))) := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype ((N ≃ₐ[K] N) ⧸ H) := Fintype.ofFinite _
  letI : H.FiniteIndex := by infer_instance
  let eK := tate_zero_units_iso_normQuotient (k := K) (L := N)
  let eL := tate_zero_units_iso_normQuotient (k := L) (L := N)
  let nK := tateNakayamaLocalGeneralIso (k := K) (L := N) p
  let nL := tateNakayamaLocalGeneralIso (k := L) (L := N) p
  let aK := tateMinusTwoTrivialIsoAbelianization (G := N ≃ₐ[K] N)
  let aL := tateMinusTwoTrivialIsoAbelianization (G := N ≃ₐ[L] N)
  let qK := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let qL := (QuotientGroup.mk'
    (fieldNormUnits (k := L) (L := N)).range)
      (Units.map (algebraMap K L).toMonoidHom x)
  let yK := nK.inv (eK.inv (Additive.ofMul qK))
  have hG0 := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaMap_transfer
      (K := K) (L := L) (N := N) p) yK
  simp only [ConcreteCategory.comp_apply] at hG0
  rw [nakayamaMap_eq_dimensionShift, nakayamaMap_eq_dimensionShift] at hG0
  have hyK : nakayamaDimensionShift (galUnits K N)
      (fundamentalClassGeneral (k := K) (L := N) p) yK =
      eK.inv (Additive.ofMul qK) := by
    rw [← tateNakayamaLocalGeneralIso_hom]
    exact nK.inv_hom_id_apply _
  rw [hyK] at hG0
  have hBase := tateZeroUnitsBaseInclusion_inv_normQuotient_mk
    (K := K) (L := L) (N := N) x
  rw [hBase] at hG0
  have hyL : tateMinusTwoTrivialTransferOfMulEquiv H
      (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)) yK =
      nL.inv (eL.inv (Additive.ofMul qL)) := by
    apply (ModuleCat.mono_iff_injective nL.hom).1 inferInstance
    rw [nL.inv_hom_id_apply]
    rw [tateNakayamaLocalGeneralIso_hom]
    rw [hG0]
  have hCoord :=
    tateMinusTwoTrivialTransferOfMulEquiv_finiteGalois_isoAb
      (K := K) (L := L) (N := N) yK
  change aL (nL.inv (eL.inv (Additive.ofMul qL))) =
    (finiteGaloisAbelianizationTransfer
      (K := K) (L := L) (N := N)).toAdditive (aK yK)
  rw [← hyL]
  rw [hCoord]

/-! ## Transfer over an arbitrary integer coefficient ring

`tateCohomology` pins the statements above to a base field in `Type 0`.  The companions below run
the same computation over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any
universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Degree-zero base inclusion over an integer coefficient ring sends the inverse coordinate of a
represented norm class to the inverse coordinate of the represented included unit. -/
private theorem tateZeroUnitsBaseInclusionOfCoeff_inv_normQuotient_mk
    {K L N : Type u} [Field K] [Field L] [Field N]
    [Algebra K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [IsScalarTower K L N]
    (x : Kˣ) :
    tateZeroUnitsBaseInclusionOfCoeff R (K := K) (L := L) (N := N)
        ((tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)).inv
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))) =
      (tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)).inv
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := L) (L := N)).range)
            (Units.map (algebraMap K L).toMonoidHom x))) := by
  let eK := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)
  let eL := tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)
  apply (ModuleCat.mono_iff_injective eL.hom).1 inferInstance
  change eL.hom
      (tateZeroUnitsBaseInclusionOfCoeff R (K := K) (L := L) (N := N)
        (eK.inv _)) = eL.hom (eL.inv _)
  rw [tateZeroUnitsBaseInclusionOfCoeff_normQuotient]
  rw [eK.inv_hom_id_apply, eL.inv_hom_id_apply]
  rfl

/-- The transported degree-minus-two Tate transfer over an integer coefficient ring is the finite
Galois abelianization transfer in the standard positive `ULift` abelianization coordinate. -/
private theorem tateMinusTwoTrivialTransferOfMulEquivGeneral_finiteGalois_isoAb
    {K L N : Type u} [Field K] [Field L] [Field N]
    [Algebra K L] [FiniteDimensional K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [IsScalarTower K L N]
    (y : tateCohomology
      (Rep.trivial R (N ≃ₐ[K] N) (ULift.{u} R)) (-2)) :
    let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
    letI : Fintype H := Fintype.ofFinite H
    letI : H.FiniteIndex := by infer_instance
    tateMinusTwoTrivialIsoAbelianizationGeneral
        (tateMinusTwoTrivialTransferOfMulEquivGeneral H
          (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)) y) =
      (finiteGaloisAbelianizationTransfer
        (K := K) (L := L) (N := N)).toAdditive
        (tateMinusTwoTrivialIsoAbelianizationGeneral y) := by
  dsimp only
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite H
  letI : H.FiniteIndex := by infer_instance
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  rw [show tateMinusTwoTrivialTransferOfMulEquivGeneral (R := R) H e =
      tateMinusTwoTrivialTransferGeneral H ≫
        tateMinusTwoTrivialMapGeneral e.toMonoidHom from rfl]
  simp only [ConcreteCategory.comp_apply]
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_map]
  rw [tateMinusTwoTrivialTransferGeneral_isoAb]
  rfl

/-- **The represented finite Artin coordinate over an arbitrary integer coefficient ring commutes
with finite Galois abelianization transfer.**  This is
`finiteArtinAbelianization_transfer_mk` for a base field in any universe. -/
theorem finiteArtinAbelianizationOfCoeff_transfer_mk
    {K L N : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    [ValuativeExtension L N]
    [IsScalarTower K L N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K N]
    [IsScalarTower ℚ_[p] L N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] N]
    (x : Kˣ) :
    finiteArtinAbelianizationQuotientAddEquivOfCoeff R
        (K := L) (N := N) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := L) (L := N)).range)
            (Units.map (algebraMap K L).toMonoidHom x))) =
      (finiteGaloisAbelianizationTransfer
        (K := K) (L := L) (N := N)).toAdditive
        (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
          (K := K) (N := N) p
          (Additive.ofMul
            ((QuotientGroup.mk'
              (fieldNormUnits (k := K) (L := N)).range) x))) := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype ((N ≃ₐ[K] N) ⧸ H) := Fintype.ofFinite _
  letI : H.FiniteIndex := by infer_instance
  let eK := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)
  let eL := tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)
  let nK := tateNakayamaLocalGeneralIsoOfCoeff R K N p
  let nL := tateNakayamaLocalGeneralIsoOfCoeff R L N p
  let aK := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := N ≃ₐ[K] N)
  let aL := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := N ≃ₐ[L] N)
  let qK := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let qL := (QuotientGroup.mk'
    (fieldNormUnits (k := L) (L := N)).range)
      (Units.map (algebraMap K L).toMonoidHom x)
  let yK := nK.inv (eK.inv (Additive.ofMul qK))
  have hG0 := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaMap_transfer R
      (K := K) (L := L) (N := N)) yK
  simp only [ConcreteCategory.comp_apply] at hG0
  rw [nakayamaMapGeneral_eq_dimensionShift,
    nakayamaMapGeneral_eq_dimensionShift] at hG0
  have hyK : nakayamaDimensionShift (galUnitsOfCoeff R K N)
      (fundamentalClassGeneralOfCoeff_of_localField R K N) yK =
      eK.inv (Additive.ofMul qK) := by
    rw [← tateNakayamaLocalGeneralIsoOfCoeff_hom R K N p]
    exact nK.inv_hom_id_apply _
  rw [hyK] at hG0
  have hBase := tateZeroUnitsBaseInclusionOfCoeff_inv_normQuotient_mk R
    (K := K) (L := L) (N := N) x
  rw [hBase] at hG0
  have hyL : tateMinusTwoTrivialTransferOfMulEquivGeneral (R := R) H
      (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)) yK =
      nL.inv (eL.inv (Additive.ofMul qL)) := by
    apply (ModuleCat.mono_iff_injective nL.hom).1 inferInstance
    rw [nL.inv_hom_id_apply]
    rw [tateNakayamaLocalGeneralIsoOfCoeff_hom R L N p]
    rw [hG0]
  have hCoord :=
    tateMinusTwoTrivialTransferOfMulEquivGeneral_finiteGalois_isoAb R
      (K := K) (L := L) (N := N) yK
  change aL (nL.inv (eL.inv (Additive.ofMul qL))) =
    (finiteGaloisAbelianizationTransfer
      (K := K) (L := L) (N := N)).toAdditive (aK yK)
  rw [← hyL]
  rw [hCoord]

end OfCoeff

end LocalFieldBasics
