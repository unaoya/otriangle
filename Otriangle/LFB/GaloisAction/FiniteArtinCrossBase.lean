import Otriangle.LFB.GaloisAction.FundamentalClassNakayamaCrossBase
import Otriangle.LFB.GaloisAction.FiniteArtin
import Otriangle.LFB.Tate.NakayamaDimensionShift

/-!
# Cross-base naturality of finite Artin maps

The abstract cross-base finite-Artin naturality: for abelian Galois legs `U/K` and `W/L` with
`K ⊆ L ⊆ W` and `K ⊆ U ⊆ W`, composing the finite Artin map of `W/L` with the restriction
homomorphism `Gal(W/L) →* Gal(U/K)` agrees with composing the field norm `N_{L/K}` with the
finite Artin map of `U/K`.  This is Serre's norm-compatibility of local reciprocity
(*Local Fields* XIII §3) in its finite-layer form; no compositum hypothesis is required.

The proof conjugates the cross-base Nakayama square through the norm-quotient and
abelianization coordinates of `finiteArtinQuotientAddEquiv`, following the same-base tower
template.

## Main results

* `LocalFieldBasics.fundamentalClassGeneral_nakayamaDimensionShift_crossCores`: the
  dimension-shift form of the cross-base Nakayama square.
* `LocalFieldBasics.finiteArtin_cross_restrict`: the cross-base finite-Artin naturality.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

/-- アーベル化の `equivOfComm` は群準同型と可換（landed private の再掲）。 -/
private theorem abelianization_equivOfComm_map'
    {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H)
    (x : Abelianization G) :
    (Abelianization.equivOfComm (H := H)).symm (Abelianization.map f x) =
      f ((Abelianization.equivOfComm (H := G)).symm x) := by
  refine QuotientGroup.induction_on x ?_
  intro g
  rfl

section CrossArtin

variable {K L U W : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K U] [FiniteDimensional K U] [IsAbelianGalois K U]
  [ValuativeExtension K U]
  [Algebra K W] [FiniteDimensional K W] [ValuativeExtension K W]
  [Algebra L W] [FiniteDimensional L W] [IsAbelianGalois L W]
  [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] U] [Algebra ℚ_[p] W]
  [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K U] [IsScalarTower ℚ_[p] L W]
  [FiniteDimensional ℚ_[p] L]
  [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] W]
  [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] U]
  [ValuativeExtension ℚ_[p] W]

/-- cross-base 版 Nakayama 正方形の dimension-shift 形。 -/
theorem fundamentalClassGeneral_nakayamaDimensionShift_crossCores :
    tateMinusTwoTrivialMap
        (compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)) ≫
      nakayamaDimensionShift (galUnits K U)
        (fundamentalClassGeneral (k := K) (L := U) p) =
    nakayamaDimensionShift (galUnits L W)
        (fundamentalClassGeneral (k := L) (L := W) p) ≫
      tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W) := by
  rw [← nakayamaMap_eq_dimensionShift, ← nakayamaMap_eq_dimensionShift]
  exact fundamentalClassGeneral_nakayamaMap_crossCores (K := K) (L := L)
    (U := U) (W := W) p

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W] [ValuativeExtension K L] [ValuativeExtension K U] [FiniteDimensional K W] [ValuativeExtension K W] [ValuativeExtension L W] in
/-- cross-base の度 0 corestriction は逆向き norm-quotient 座標とも両立する。 -/
private theorem tateZeroUnitsCrossCores_inv_normQuotient
    (q : Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range) :
    tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W)
        ((tate_zero_units_iso_normQuotient (k := L) (L := W)).inv
          (Additive.ofMul q)) =
      (tate_zero_units_iso_normQuotient (k := K) (L := U)).inv
        (Additive.ofMul
          (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q)) := by
  let eW := tate_zero_units_iso_normQuotient (k := L) (L := W)
  let eU := tate_zero_units_iso_normQuotient (k := K) (L := U)
  unfold tateZeroUnitsCrossCores
  change eU.inv
      (crossNormQuotientCoresModule (K := K) (L := L) (U := U) (W := W)
        (eW.hom (eW.inv (Additive.ofMul q)))) =
    eU.inv (Additive.ofMul
      (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q))
  rw [eW.inv_hom_id_apply]
  rfl

/-- cross-base 版 Nakayama 正方形は有限 Artin 商正方形を誘導する。 -/
private theorem crossArtinQuotient_square
    [FiniteDimensional ℚ_[p] K]
    (q : Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range) :
    finiteArtinQuotientAddEquiv (K := K) (E := U) p
        (Additive.ofMul
          (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q)) =
      Additive.ofMul
        (compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)
          ((finiteArtinQuotientAddEquiv (K := L) (E := W) p
            (Additive.ofMul q)).toMul)) := by
  letI : CommGroup (W ≃ₐ[L] W) :=
    { (inferInstance : Group (W ≃ₐ[L] W)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : CommGroup (U ≃ₐ[K] U) :=
    { (inferInstance : Group (U ≃ₐ[K] U)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let φ := compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)
  let eW := tate_zero_units_iso_normQuotient (k := L) (L := W)
  let eU := tate_zero_units_iso_normQuotient (k := K) (L := U)
  let nW := tateNakayamaLocalGeneralIso (k := L) (L := W) p
  let nU := tateNakayamaLocalGeneralIso (k := K) (L := U) p
  let aW := tateMinusTwoTrivialIsoAbelianization (G := W ≃ₐ[L] W)
  let aU := tateMinusTwoTrivialIsoAbelianization (G := U ≃ₐ[K] U)
  let xW := nW.inv (eW.inv (Additive.ofMul q))
  let xU := nU.inv (eU.inv (Additive.ofMul
    (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q)))
  have hNpoint := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaDimensionShift_crossCores
      (K := K) (L := L) (U := U) (W := W) p) xW
  have hnW : nakayamaDimensionShift (galUnits L W)
      (fundamentalClassGeneral (k := L) (L := W) p) xW =
      eW.inv (Additive.ofMul q) := by
    change nW.hom (nW.inv (eW.inv (Additive.ofMul q))) = _
    exact nW.inv_hom_id_apply _
  have hnU : nakayamaDimensionShift (galUnits K U)
      (fundamentalClassGeneral (k := K) (L := U) p) xU =
      eU.inv (Additive.ofMul
        (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q)) := by
    change nU.hom (nU.inv (eU.inv (Additive.ofMul
      (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W) q)))) = _
    exact nU.inv_hom_id_apply _
  have hx : tateMinusTwoTrivialMap φ xW = xU := by
    apply (ModuleCat.mono_iff_injective nU.hom).1 inferInstance
    change nakayamaDimensionShift (galUnits K U)
        (fundamentalClassGeneral (k := K) (L := U) p)
        (tateMinusTwoTrivialMap φ xW) =
      nakayamaDimensionShift (galUnits K U)
        (fundamentalClassGeneral (k := K) (L := U) p) xU
    rw [hnU]
    rw [← tateZeroUnitsCrossCores_inv_normQuotient
      (K := K) (L := L) (U := U) (W := W) q]
    rw [← hnW]
    exact hNpoint
  change (Abelianization.equivOfComm (H := U ≃ₐ[K] U)).symm
      (aU xU) =
    φ ((Abelianization.equivOfComm (H := W ≃ₐ[L] W)).symm (aW xW))
  rw [← abelianization_equivOfComm_map']
  congr 1
  have hAb : aU (tateMinusTwoTrivialMap φ xW) =
      (Abelianization.map φ).toAdditive (aW xW) :=
    tateMinusTwoTrivialIsoAbelianization_map φ xW
  exact (congrArg aU hx.symm).trans hAb

/-- **cross-base の有限 Artin 自然性（抽象形）**: 制限準同型と有限 Artin 写像の合成は、
ノルムと有限 Artin 写像の合成に一致する。 -/
theorem finiteArtin_cross_restrict
    [FiniteDimensional ℚ_[p] K] :
    (compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)).comp
        (finiteArtinHom (K := L) (E := W) p) =
      (finiteArtinHom (K := K) (E := U) p).comp
        (fieldNormUnits (k := K) (L := L)) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
    finiteArtinHom_apply, finiteArtinHom_apply]
  have hq := crossArtinQuotient_square
    (K := K) (L := L) (U := U) (W := W) p
    ((QuotientGroup.mk' (fieldNormUnits (k := L) (L := W)).range) x)
  rw [crossNormQuotientCores_mk] at hq
  simpa only [toMul_ofMul] using congrArg Additive.toMul hq.symm

end CrossArtin

end LocalFieldBasics
