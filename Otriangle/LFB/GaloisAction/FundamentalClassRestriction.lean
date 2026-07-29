import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassRestriction
import Otriangle.LFB.Extension.CompositumUnramifiedGeneral
import Otriangle.LFB.GaloisAction.TowerQuotientTate
import Otriangle.LFB.GaloisAction.FundamentalClassNaturality
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassComparison
import Mathlib.FieldTheory.Normal.Closure

/-!
# Restriction of the general local fundamental class

This module proves the keystone restriction identity of local class field theory: for a finite
Galois extension `M/k` of nonarchimedean local fields and an intermediate field `L`, the
cross-base Tate restriction of the fundamental class of `M/k` is the fundamental class of `M/L`.
No Galois hypothesis on `L/k` is required.

The proof restricts the canonical unramified descent equation of `M/k` to the roof compositum,
interchanges restriction with the two inflation legs, evaluates the unramified leg with the
cross-base Bockstein computation, and closes with the same-base inflation formula for the general
fundamental class on both sides of the roof.

## Main results

* `LocalFieldBasics.unramifiedTateInf_injective`: unit-coefficient `Ĥ²` inflation along a finite
  Galois tower is injective.
* `LocalFieldBasics.compositumTateRes_unramifiedTateInf_interchange`: restriction to the base
  `L` interchanges with inflation into a common roof.
* `LocalFieldBasics.fundamentalClassGeneral_compositumTateRes`: the keystone restriction
  identity `res_{Gal(M/L)} u_{M/k} = u_{M/L}`.
* `LocalFieldBasics.fundamentalClassGeneral_compositumTateRes_crossBase`: the general
  cross-base form `res_{U,W} u_{U/k} = [W:U] • u_{W/L}`, with no compositum hypothesis.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## 一般 inflation の単射性 -/


section InfInjective

variable {K E M : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
  [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [ValuativeExtension K M]

/-- 有限 Galois 塔の units 係数 `Ĥ²` inflation は単射。 -/
theorem unramifiedTateInf_injective (i : E →ₐ[K] M) :
    Function.Injective (unramifiedTateInf i) := by
  letI : Fintype (towerAutHom i).ker := Fintype.ofFinite _
  letI : Fintype ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) := Fintype.ofFinite _
  rw [← towerQuotientTateInf_eq_unramifiedTateInf i]
  intro x y hxy
  have hxy' : tateInfH2 (galUnits K M) (towerAutHom i).ker
      ((towerQuotientTateIso i).inv x) =
    tateInfH2 (galUnits K M) (towerAutHom i).ker
      ((towerQuotientTateIso i).inv y) := hxy
  have h1 : (towerQuotientTateIso i).inv x = (towerQuotientTateIso i).inv y :=
    (tateH2InfRes_units (towerAutHom i).ker).1 hxy'
  calc
    x = (towerQuotientTateIso i).hom ((towerQuotientTateIso i).inv x) :=
      ((towerQuotientTateIso i).inv_hom_id_apply x).symm
    _ = (towerQuotientTateIso i).hom ((towerQuotientTateIso i).inv y) := by rw [h1]
    _ = y := (towerQuotientTateIso i).inv_hom_id_apply y

end InfInjective

/-! ## res/inf interchange -/


section Interchange

variable {k L X Y R : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field X] [ValuativeRel X] [TopologicalSpace X] [IsNonarchimedeanLocalField X]
  [Field Y] [ValuativeRel Y] [TopologicalSpace Y] [IsNonarchimedeanLocalField Y]
  [Field R] [ValuativeRel R] [TopologicalSpace R] [IsNonarchimedeanLocalField R]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k X] [FiniteDimensional k X] [IsGalois k X] [ValuativeExtension k X]
  [Algebra k Y] [FiniteDimensional k Y]
  [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [ValuativeExtension L Y]
  [Algebra k R] [FiniteDimensional k R] [IsGalois k R] [ValuativeExtension k R]
  [Algebra L R] [FiniteDimensional L R] [IsGalois L R] [ValuativeExtension L R]
  [Algebra X Y] [Algebra X R] [Algebra Y R]
  [FiniteDimensional X Y] [FiniteDimensional X R] [FiniteDimensional Y R]
  [IsScalarTower k L Y] [IsScalarTower k L R]
  [IsScalarTower k X Y] [IsScalarTower k X R] [IsScalarTower L Y R]
  [IsScalarTower X Y R]

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k Y] [FiniteDimensional X Y] [FiniteDimensional X R] [FiniteDimensional Y R] in
/-- **res/inf interchange**: 屋根 R への k-side inflation の後に L への制限をとることは、
X を Y に制限してから L-side inflation をとることに等しい。 -/
theorem compositumTateRes_unramifiedTateInf_interchange
    (x : ↥(tateCohomology (galUnits k X) 2)) :
    compositumTateRes (k := k) (L := L) (U := R) (W := R)
        (unramifiedTateInf (IsScalarTower.toAlgHom k X R) x) =
      unramifiedTateInf (IsScalarTower.toAlgHom L Y R)
        (compositumTateRes (k := k) (L := L) (U := X) (W := Y) x) := by
  apply (ModuleCat.mono_iff_injective
    ((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).hom).mp inferInstance
  -- 両辺を群 cohomology 表示に落とす
  have hL :
      ((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).hom
        (compositumTateRes (k := k) (L := L) (U := R) (W := R)
          (unramifiedTateInf (IsScalarTower.toAlgHom k X R) x)) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R))
        (compositumUnitsHom (k := k) (L := L) (U := R) (M := R)) 2
        (groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k X R))
          (towerUnitsHom (IsScalarTower.toAlgHom k X R)) 2
          (((TateCohomology.isoGroupCohomology 2).app (galUnits k X)).hom x)) := by
    rw [compositumTateRes_toGroup]
    apply congrArg
    change ((TateCohomology.isoGroupCohomology 2).app (galUnits k R)).hom
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k R)).inv _) = _
    rw [Iso.inv_hom_id_apply]
    rfl
  have hR :
      ((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).hom
        (unramifiedTateInf (IsScalarTower.toAlgHom L Y R)
          (compositumTateRes (k := k) (L := L) (U := X) (W := Y) x)) =
      groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom L Y R))
        (towerUnitsHom (IsScalarTower.toAlgHom L Y R)) 2
        (groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
          (compositumUnitsHom (k := k) (L := L) (U := X) (M := Y)) 2
          (((TateCohomology.isoGroupCohomology 2).app (galUnits k X)).hom x)) := by
    have h1 : ((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).hom
        (unramifiedTateInf (IsScalarTower.toAlgHom L Y R)
          (compositumTateRes (k := k) (L := L) (U := X) (W := Y) x)) =
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom L Y R))
          (towerUnitsHom (IsScalarTower.toAlgHom L Y R)) 2
          (((TateCohomology.isoGroupCohomology 2).app (galUnits L Y)).hom
            (compositumTateRes (k := k) (L := L) (U := X) (W := Y) x)) := by
      change ((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).hom
          (((TateCohomology.isoGroupCohomology 2).app (galUnits L R)).inv _) = _
      rw [Iso.inv_hom_id_apply]
      rfl
    rw [h1, compositumTateRes_toGroup]
  rw [hL, hR]
  -- 合成 2 通りの一致
  have hmaps :
      groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k X R))
          (towerUnitsHom (IsScalarTower.toAlgHom k X R)) 2 ≫
        groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R))
          (compositumUnitsHom (k := k) (L := L) (U := R) (M := R)) 2 =
      groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
          (compositumUnitsHom (k := k) (L := L) (U := X) (M := Y)) 2 ≫
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom L Y R))
          (towerUnitsHom (IsScalarTower.toAlgHom L Y R)) 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    apply groupCohomology.map_congr
    · apply MonoidHom.ext
      intro σ
      apply AlgEquiv.ext
      intro y
      apply (algebraMap X R).injective
      have hXR : algebraMap X R
          (towerAutHom (IsScalarTower.toAlgHom k X R)
            (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R) σ) y) =
          (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R) σ)
            (algebraMap X R y) :=
        towerAutHom_commutes (IsScalarTower.toAlgHom k X R) _ y
      have hRR : ∀ z : R,
          compositumRestrictionHom (k := k) (L := L) (U := R) (M := R) σ z = σ z := by
        intro z
        have := compositumRestrictionHom_commutes
          (k := k) (L := L) (U := R) (W := R) σ z
        simpa using this
      have hXY : ∀ y' : X, algebraMap X Y
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y)
            (towerAutHom (IsScalarTower.toAlgHom L Y R) σ) y') =
          (towerAutHom (IsScalarTower.toAlgHom L Y R) σ) (algebraMap X Y y') :=
        fun y' => compositumRestrictionHom_commutes
          (k := k) (L := L) (U := X) (W := Y) _ y'
      have hYR : ∀ z : Y, algebraMap Y R
          (towerAutHom (IsScalarTower.toAlgHom L Y R) σ z) = σ (algebraMap Y R z) :=
        fun z => towerAutHom_commutes (IsScalarTower.toAlgHom L Y R) σ z
      calc
        algebraMap X R
            ((MonoidHom.comp
              (towerAutHom (IsScalarTower.toAlgHom k X R))
              (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R))) σ y) =
            (compositumRestrictionHom (k := k) (L := L) (U := R) (M := R) σ)
              (algebraMap X R y) := hXR
        _ = σ (algebraMap X R y) := hRR _
        _ = σ (algebraMap Y R (algebraMap X Y y)) := by
          rw [IsScalarTower.algebraMap_apply X Y R]
        _ = algebraMap Y R
            (towerAutHom (IsScalarTower.toAlgHom L Y R) σ (algebraMap X Y y)) :=
          (hYR _).symm
        _ = algebraMap Y R
            (algebraMap X Y
              (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y)
                (towerAutHom (IsScalarTower.toAlgHom L Y R) σ) y)) := by
          rw [hXY]
        _ = algebraMap X R
            ((MonoidHom.comp
              (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
              (towerAutHom (IsScalarTower.toAlgHom L Y R))) σ y) := by
          rw [← IsScalarTower.algebraMap_apply X Y R]
          rfl
    · apply LinearMap.ext
      intro z
      apply Additive.toMul.injective
      apply Units.ext
      change algebraMap X R ((show Additive Xˣ from z).toMul : X) =
        algebraMap Y R (algebraMap X Y ((show Additive Xˣ from z).toMul : X))
      rw [IsScalarTower.algebraMap_apply X Y R]
  exact ConcreteCategory.congr_hom hmaps
    (((TateCohomology.isoGroupCohomology 2).app (galUnits k X)).hom x)

end Interchange


/-! ## 要石: 一般基本類の制限 -/

section Keystone

variable {k L M : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
  [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [ValuativeExtension L M]
  [IsScalarTower k L M]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **要石（res 基本類）**: 有限 Galois 拡大 `M/k` と中間体 `L` について、基本類
`u_{M/k}` の `Gal(M/L)` への制限は `u_{M/L}` に一致する。`L/k` の Galois 性は不要。
（注: 本宣言のみ maxHeartbeats 1600000。屋根 compositum・不分岐脚・付値構造の letI 束が
大きいため。単体部品は全て既定内で elaborate する。） -/
theorem fundamentalClassGeneral_compositumTateRes
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [Algebra ℚ_[p] M]
    [IsScalarTower ℚ_[p] k L] [IsScalarTower ℚ_[p] k M] [IsScalarTower ℚ_[p] L M]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] M]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] M] :
    compositumTateRes (k := k) (L := L) (U := M) (W := M)
        (fundamentalClassGeneral (k := k) (L := M) p) =
      fundamentalClassGeneral (k := L) (L := M) p := by
  -- k 上の ℚ_[p] 構造
  letI : FiniteDimensional ℚ_[p] k := FiniteDimensional.left ℚ_[p] k M
  letI : ValuativeExtension ℚ_[p] k := by
    constructor
    intro a b
    rw [← ValuativeExtension.vle_iff_vle (A := k) (B := M)]
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] k M,
      ← IsScalarTower.algebraMap_apply ℚ_[p] k M]
    exact ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := M) a b
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  -- 次数 [M:k] の正準不分岐層 U
  let nM := finrankCanonicalUnramifiedDegree k M
  let U : Type := ↥(canonicalUnramifiedLayer (k := k) nM.val)
  let PU := canonicalUnramifiedLayerPadicPackage p (k := k) nM
  letI : ValuativeRel U := PU.valuativeRel
  letI : TopologicalSpace U := PU.topologicalSpace
  letI : IsNonarchimedeanLocalField U := PU.localField
  letI : FiniteDimensional k U := PU.finiteDimensional
  letI : IsGalois k U := PU.isGalois
  letI : ValuativeExtension k U := PU.valuativeExtension
  letI _algebraQpU : Algebra ℚ_[p] U := PU.algebraQp
  letI _moduleQpU : Module ℚ_[p] U := Algebra.toModule
  letI _scalarTowerQpU : IsScalarTower ℚ_[p] k U := PU.scalarTowerQp
  letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] k U
  letI : ValuativeExtension ℚ_[p] U := PU.valuativeExtensionQp
  -- 屋根 R := DK.M（k 上の正準 same-degree compositum）
  let DK := sameDegreeUnramifiedCompositum PU.unramified PU.finrank_eq
  letI : Field DK.M := DK.fieldM
  letI : Algebra k DK.M := DK.algebraKM
  letI : Algebra M DK.M := DK.algebraLM
  letI : Algebra U DK.M := DK.algebraUM
  letI : FiniteDimensional k DK.M := DK.finiteDimensionalKM
  letI : FiniteDimensional M DK.M := DK.finiteDimensionalLM
  letI : FiniteDimensional U DK.M := DK.finiteDimensionalUM
  letI : IsScalarTower k M DK.M := DK.scalarTowerKLM
  letI : IsScalarTower k U DK.M := DK.scalarTowerKUM
  letI : IsGalois k DK.M := DK.isGaloisKM
  let PDK := sameDegreeCompositumLocalPackage p PU.unramified PU.finrank_eq
  letI : ValuativeRel DK.M := PDK.valuativeRelM
  letI : TopologicalSpace DK.M := PDK.topologicalSpaceM
  letI : IsNonarchimedeanLocalField DK.M := PDK.localFieldM
  letI : ValuativeExtension M DK.M := PDK.valuativeExtensionLM
  letI : ValuativeExtension k DK.M := PDK.valuativeExtensionKM
  letI : IsGalois M DK.M := PDK.isGaloisLM
  letI : Algebra ℚ_[p] DK.M := PDK.algebraQpM
  letI : IsScalarTower ℚ_[p] M DK.M := PDK.scalarTowerQpLM
  letI : IsScalarTower ℚ_[p] k DK.M := PDK.scalarTowerQpKM
  letI : FiniteDimensional ℚ_[p] DK.M := PDK.finiteDimensionalQpM
  letI : ValuativeExtension ℚ_[p] DK.M := PDK.valuativeExtensionQpM
  -- R への L-側構造
  letI : Algebra L DK.M := ((algebraMap M DK.M).comp (algebraMap L M)).toAlgebra
  letI : IsScalarTower L M DK.M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k L DK.M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k DK.M x =
      algebraMap M DK.M (algebraMap L M (algebraMap k L x))
    rw [← IsScalarTower.algebraMap_apply k L M,
      ← IsScalarTower.algebraMap_apply k M DK.M]
  letI : FiniteDimensional L DK.M := FiniteDimensional.right k L DK.M
  letI : IsGalois L DK.M := IsGalois.tower_top_of_isGalois k L DK.M
  letI : ValuativeExtension L DK.M :=
    valuativeExtension_trans_of_tower (A := L) (K := M) (E := DK.M)
  letI : IsScalarTower ℚ_[p] L DK.M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap ℚ_[p] DK.M x =
      algebraMap M DK.M (algebraMap L M (algebraMap ℚ_[p] L x))
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] L M,
      ← IsScalarTower.algebraMap_apply ℚ_[p] M DK.M]
  -- 屋根内の不分岐脚 W = L·U
  let Wf := compositumLegField (L := L) (U := U) (R := DK.M)
  let W : Type := ↥Wf
  letI : Algebra U W :=
    (compositumLegHom (k := k) (L := L) (U := U) (R := DK.M)).toRingHom.toAlgebra
  letI : IsScalarTower U W DK.M := IsScalarTower.of_algebraMap_eq fun x =>
    (compositumLegHom_val (k := k) (L := L) (U := U) (R := DK.M) x).symm
  letI : IsScalarTower k U W := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (by
      change algebraMap k DK.M x = algebraMap U DK.M (algebraMap k U x)
      rw [← IsScalarTower.algebraMap_apply k U DK.M])
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional U W := FiniteDimensional.right k U W
  -- W の局所体構造（スペクトル付値）
  let PW := finiteExtensionLocalPackage L W
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : ValuativeExtension U W :=
    valuativeExtension_of_local_tower_general (K := k) (E := U) (M := W)
  letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
  letI : ValuativeExtension ℚ_[p] W :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
  letI : IsGalois L W :=
    compositumLegField_isGalois (k := k) (L := L) (U := U) (R := DK.M)
  -- W = L·U の compositum 性と不分岐性
  have hcompW : Algebra.adjoin k
      (Set.range (algebraMap L W) ∪ Set.range (algebraMap U W)) = ⊤ :=
    compositumLegField_compositum (k := k) (L := L) (U := U) (R := DK.M)
  have hWL : IsUnramifiedLocalExt L W :=
    unramified_of_compositum_with_unramified_left (k := k) PU.unramified hcompW
  -- 剰余塔
  letI : IsScalarTower 𝓀[k] 𝓀[L] 𝓀[W] :=
    residueScalarTower_of_local_tower_general (K := k) (E := L) (M := W)
  letI : IsScalarTower 𝓀[k] 𝓀[U] 𝓀[W] :=
    residueScalarTower_of_local_tower_general (K := k) (E := U) (M := W)
  -- Frobenius・次数・付値倍率
  have hfrob := compositumRestrictionHom_arithFrobenius
    (k := k) (L := L) (U := U) (W := W) PU.unramified hWL
  have hfI : Ideal.inertiaDeg' 𝓂[k] 𝓂[L] = Module.finrank 𝓀[k] 𝓀[L] := by
    rw [Ideal.inertiaDeg'_algebraMap]
    apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
    ext x
    rfl
  have hdvd : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank k U := by
    rw [PU.finrank_eq]
    have hfundL := finrank_eq_ramificationIdx_mul_inertiaDeg_ext k L
    have hfdvdL : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank k L :=
      ⟨Ideal.ramificationIdx' 𝓂[k] 𝓂[L], by rw [hfundL, hfI]; ring⟩
    exact hfdvdL.trans ⟨Module.finrank L M, (Module.finrank_mul_finrank k L M).symm⟩
  have hd : Module.finrank L W * Module.finrank 𝓀[k] 𝓀[L] = Module.finrank k U :=
    compositum_unramified_finrank_mul (k := k) PU.unramified hWL hcompW hdvd
  have hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        ((Ideal.ramificationIdx' 𝓂[U] 𝓂[W] : ℕ) : ℤ) *
          Multiplicative.toAdd (ordHom U u) :=
    fun u => ordHom_map_eq_ramificationIdx u
  -- エンジン: cross-base 制限は分岐指数倍
  have hengine := compositumTateRes_explicitUnramifiedFundamentalClass
    (k := k) (L := L) (U := U) (W := W) p PU.unramified hWL hd hfrob hord
  -- e = [W:U]（W/U は完全分岐）
  have hWLeq : Module.finrank 𝓀[L] 𝓀[W] = Module.finrank L W := hWL
  have hUeq : Module.finrank 𝓀[k] 𝓀[U] = Module.finrank k U := PU.unramified
  have hfUW1 : Module.finrank 𝓀[U] 𝓀[W] = 1 := by
    have h1 := Module.finrank_mul_finrank 𝓀[k] 𝓀[L] 𝓀[W]
    have h2 := Module.finrank_mul_finrank 𝓀[k] 𝓀[U] 𝓀[W]
    have h3 : Module.finrank 𝓀[k] 𝓀[W] = Module.finrank k U := by
      rw [← h1, hWLeq, mul_comm]
      exact hd
    rw [hUeq, h3] at h2
    have hpos : 0 < Module.finrank k U := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans (mul_one _).symm)
  have hfIUW : Ideal.inertiaDeg' 𝓂[U] 𝓂[W] = 1 := by
    have : Ideal.inertiaDeg' 𝓂[U] 𝓂[W] = Module.finrank 𝓀[U] 𝓀[W] := by
      rw [Ideal.inertiaDeg'_algebraMap]
      apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
      ext x
      rfl
    rw [this, hfUW1]
  have heUW : Ideal.ramificationIdx' 𝓂[U] 𝓂[W] = Module.finrank U W := by
    have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext U W
    rw [hfIUW, mul_one] at hfund
    exact hfund.symm
  -- k 上の正準 descent 等式
  have hdesc : DK.infL (fundamentalClassGeneral (k := k) (L := M) p) =
      DK.infU (explicitUnramifiedFundamentalClass p PU.unramified) := by
    change IsCanonicalUnramifiedDescent p
      (fundamentalClassGeneral (k := k) (L := M) p)
    exact fundamentalClassGeneral_spec p
  -- infL/infU の具体 inflation 表示
  have hinfL : DK.infL (fundamentalClassGeneral (k := k) (L := M) p) =
      unramifiedTateInf (IsScalarTower.toAlgHom k M DK.M)
        (fundamentalClassGeneral (k := k) (L := M) p) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroup PU.unramified PU.finrank_eq]
    change groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom k M DK.M))
        (towerUnitsHom (IsScalarTower.toAlgHom k M DK.M)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k M)).hom
          (fundamentalClassGeneral (k := k) (L := M) p)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnits k DK.M)).inv_hom_id_apply _).symm
  have hinfU : DK.infU (explicitUnramifiedFundamentalClass p PU.unramified) =
      unramifiedTateInf (IsScalarTower.toAlgHom k U DK.M)
        (explicitUnramifiedFundamentalClass p PU.unramified) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroup PU.unramified PU.finrank_eq]
    change groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom k U DK.M))
        (towerUnitsHom (IsScalarTower.toAlgHom k U DK.M)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
          (explicitUnramifiedFundamentalClass p PU.unramified)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k DK.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnits k DK.M)).inv_hom_id_apply _).symm
  -- descent 等式を L へ制限し interchange
  have hkey := congrArg
    (compositumTateRes (k := k) (L := L) (U := DK.M) (W := DK.M)) hdesc
  rw [hinfL, hinfU,
    compositumTateRes_unramifiedTateInf_interchange
      (k := k) (L := L) (X := M) (Y := M) (R := DK.M),
    compositumTateRes_unramifiedTateInf_interchange
      (k := k) (L := L) (X := U) (Y := W) (R := DK.M),
    hengine, map_zsmul,
    explicitUnramifiedFundamentalClass_eq_fundamentalClassGeneral p hWL,
    fundamentalClassGeneral_tower_inflation (K := L) (E := W) (M := DK.M) p]
    at hkey
  -- 係数の同定: e·[R:W] = [R:M]
  have hcoeff : Ideal.ramificationIdx' 𝓂[U] 𝓂[W] * Module.finrank W DK.M =
      Module.finrank M DK.M := by
    rw [heUW, Module.finrank_mul_finrank U W DK.M]
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := U))
    calc
      Module.finrank k U * Module.finrank U DK.M = Module.finrank k DK.M :=
        Module.finrank_mul_finrank k U DK.M
      _ = Module.finrank k M * Module.finrank M DK.M :=
        (Module.finrank_mul_finrank k M DK.M).symm
      _ = Module.finrank k U * Module.finrank M DK.M := by
        rw [PU.finrank_eq]
        rfl
  -- (†)-トリック: 両辺とも [R:M] 倍の u_{R/L}
  apply unramifiedTateInf_injective (IsScalarTower.toAlgHom L M DK.M)
  rw [hkey, fundamentalClassGeneral_tower_inflation (K := L) (E := M) (M := DK.M) p,
    smul_smul]
  congr 1
  exact_mod_cast hcoeff

end Keystone

/-! ## cross-base 一般形 -/

/-- **cross-base 要石**: `U/k` 有限 Galois・`W/L` 有限 Galois・`U ⊆ W` の塔に対し、
基本類の cross-base 制限は相対次数倍の基本類。compositum 条件は不要。 -/
theorem fundamentalClassGeneral_compositumTateRes_crossBase
    {k L U W : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
    [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k W] [FiniteDimensional k W] [ValuativeExtension k W]
    [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
    [Algebra U W] [FiniteDimensional U W]
    [IsScalarTower k L W] [IsScalarTower k U W]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [Algebra ℚ_[p] U] [Algebra ℚ_[p] W]
    [IsScalarTower ℚ_[p] k L] [IsScalarTower ℚ_[p] k U] [IsScalarTower ℚ_[p] L W]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] W]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] U]
    [ValuativeExtension ℚ_[p] W] :
    compositumTateRes (k := k) (L := L) (U := U) (W := W)
        (fundamentalClassGeneral (k := k) (L := U) p) =
      (Module.finrank U W : ℤ) • fundamentalClassGeneral (k := L) (L := W) p := by
  -- k 上の ℚ_[p] 構造
  letI : FiniteDimensional ℚ_[p] k := FiniteDimensional.left ℚ_[p] k U
  letI : ValuativeExtension ℚ_[p] k := by
    constructor
    intro a b
    rw [← ValuativeExtension.vle_iff_vle (A := k) (B := U)]
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] k U,
      ← IsScalarTower.algebraMap_apply ℚ_[p] k U]
    exact ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := U) a b
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  -- 屋根 R := W の k 上正規閉包（AlgebraicClosure W 内）
  letI : Algebra.IsAlgebraic k W := Algebra.IsAlgebraic.of_finite k W
  letI : Algebra.IsAlgebraic k (AlgebraicClosure W) :=
    Algebra.IsAlgebraic.trans k (AlgebraicClosure W) (S := W)
  letI : IsAlgClosure k (AlgebraicClosure W) :=
    ⟨inferInstance, inferInstance⟩
  let R : Type := ↥(IntermediateField.normalClosure k W (AlgebraicClosure W))
  letI : IsGalois k R := inferInstance
  letI : Algebra L R := ((algebraMap W R).comp (algebraMap L W)).toAlgebra
  letI : IsScalarTower L W R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k R x = algebraMap W R (algebraMap L W (algebraMap k L x))
    rw [← IsScalarTower.algebraMap_apply k L W,
      ← IsScalarTower.algebraMap_apply k W R]
  letI : Algebra U R := ((algebraMap W R).comp (algebraMap U W)).toAlgebra
  letI : IsScalarTower U W R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k U R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k R x = algebraMap W R (algebraMap U W (algebraMap k U x))
    rw [← IsScalarTower.algebraMap_apply k U W,
      ← IsScalarTower.algebraMap_apply k W R]
  letI : FiniteDimensional L R := FiniteDimensional.right k L R
  letI : FiniteDimensional U R := FiniteDimensional.right k U R
  letI : FiniteDimensional W R := FiniteDimensional.right k W R
  letI : IsGalois L R := IsGalois.tower_top_of_isGalois k L R
  -- R の局所体構造（スペクトル付値）
  let PR := finiteExtensionLocalPackage k R
  letI : ValuativeRel R := PR.valuativeRelE
  letI : TopologicalSpace R := PR.topologicalSpaceE
  letI : IsNonarchimedeanLocalField R := PR.localFieldE
  letI : ValuativeExtension k R := PR.valuativeExtensionKE
  letI : ValuativeExtension W R :=
    valuativeExtension_of_local_tower_general (K := k) (E := W) (M := R)
  letI : ValuativeExtension L R :=
    valuativeExtension_trans_of_tower (A := L) (K := W) (E := R)
  -- R の ℚ_[p] 構造
  letI : Algebra ℚ_[p] R := ((algebraMap k R).comp (algebraMap ℚ_[p] k)).toAlgebra
  letI : IsScalarTower ℚ_[p] k R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℚ_[p] L R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k R (algebraMap ℚ_[p] k x) =
      algebraMap L R (algebraMap ℚ_[p] L x)
    rw [IsScalarTower.algebraMap_apply ℚ_[p] k L,
      ← IsScalarTower.algebraMap_apply k L R]
  letI : FiniteDimensional ℚ_[p] R := FiniteDimensional.trans ℚ_[p] k R
  letI : ValuativeExtension ℚ_[p] R :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := R)
  -- 主計算: 屋根上の要石 + interchange + 両側 tower inflation
  apply unramifiedTateInf_injective (IsScalarTower.toAlgHom L W R)
  rw [← compositumTateRes_unramifiedTateInf_interchange
      (k := k) (L := L) (X := U) (Y := W) (R := R)
      (fundamentalClassGeneral (k := k) (L := U) p),
    fundamentalClassGeneral_tower_inflation (K := k) (E := U) (M := R) p,
    map_zsmul,
    fundamentalClassGeneral_compositumTateRes (k := k) (L := L) (M := R) p,
    map_zsmul,
    fundamentalClassGeneral_tower_inflation (K := L) (E := W) (M := R) p,
    smul_smul]
  congr 1
  exact_mod_cast (Module.finrank_mul_finrank U W R).symm


/-! ## 任意の整数係数環上の要石

`tateCohomology` は係数環・群・台加群を一つの universe に押し込めるので、上の宣言はすべて
`Type 0` の基礎体に固定されている。以下の `…OfCoeff` 版は同じ議論を任意の
`IsIntegerCoeffRing` 上で辿り、しかも p 進パッケージを一切要求しない。 -/

section InfInjectiveOfCoeff

variable (Rc : Type u) [CommRing Rc] [IsIntegerCoeffRing Rc]

variable {K E M : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
  [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [ValuativeExtension K M]

/-- 有限 Galois 塔の units 係数 `Ĥ²` inflation は単射（整数係数環版）。 -/
theorem unramifiedTateInfOfCoeff_injective (i : E →ₐ[K] M) :
    Function.Injective (unramifiedTateInfOfCoeff Rc i) := by
  letI : Fintype (towerAutHom i).ker := Fintype.ofFinite _
  letI : Fintype ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) := Fintype.ofFinite _
  rw [← towerQuotientTateInfOfCoeff_eq_unramifiedTateInfOfCoeff Rc i]
  intro x y hxy
  have hxy' : tateInfH2 (galUnitsOfCoeff Rc K M) (towerAutHom i).ker
      ((towerQuotientTateIsoOfCoeff Rc i).inv x) =
    tateInfH2 (galUnitsOfCoeff Rc K M) (towerAutHom i).ker
      ((towerQuotientTateIsoOfCoeff Rc i).inv y) := hxy
  have h1 : (towerQuotientTateIsoOfCoeff Rc i).inv x =
      (towerQuotientTateIsoOfCoeff Rc i).inv y :=
    (tateH2InfRes_unitsOfCoeff Rc (towerAutHom i).ker).1 hxy'
  calc
    x = (towerQuotientTateIsoOfCoeff Rc i).hom
        ((towerQuotientTateIsoOfCoeff Rc i).inv x) :=
      ((towerQuotientTateIsoOfCoeff Rc i).inv_hom_id_apply x).symm
    _ = (towerQuotientTateIsoOfCoeff Rc i).hom
        ((towerQuotientTateIsoOfCoeff Rc i).inv y) := by rw [h1]
    _ = y := (towerQuotientTateIsoOfCoeff Rc i).inv_hom_id_apply y

end InfInjectiveOfCoeff

section InterchangeOfCoeff

variable (Rc : Type u) [CommRing Rc] [IsIntegerCoeffRing Rc]

variable {k L X Y Ro : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field X] [ValuativeRel X] [TopologicalSpace X] [IsNonarchimedeanLocalField X]
  [Field Y] [ValuativeRel Y] [TopologicalSpace Y] [IsNonarchimedeanLocalField Y]
  [Field Ro] [ValuativeRel Ro] [TopologicalSpace Ro] [IsNonarchimedeanLocalField Ro]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k X] [FiniteDimensional k X] [IsGalois k X] [ValuativeExtension k X]
  [Algebra k Y] [FiniteDimensional k Y]
  [Algebra L Y] [FiniteDimensional L Y] [IsGalois L Y] [ValuativeExtension L Y]
  [Algebra k Ro] [FiniteDimensional k Ro] [IsGalois k Ro] [ValuativeExtension k Ro]
  [Algebra L Ro] [FiniteDimensional L Ro] [IsGalois L Ro] [ValuativeExtension L Ro]
  [Algebra X Y] [Algebra X Ro] [Algebra Y Ro]
  [FiniteDimensional X Y] [FiniteDimensional X Ro] [FiniteDimensional Y Ro]
  [IsScalarTower k L Y] [IsScalarTower k L Ro]
  [IsScalarTower k X Y] [IsScalarTower k X Ro] [IsScalarTower L Y Ro]
  [IsScalarTower X Y Ro]

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k Y]
  [FiniteDimensional X Y] [FiniteDimensional X Ro] [FiniteDimensional Y Ro] in
/-- **res/inf interchange**（整数係数環版）。 -/
theorem compositumTateResOfCoeff_unramifiedTateInfOfCoeff_interchange
    (x : ↥(tateCohomology (galUnitsOfCoeff Rc k X) 2)) :
    compositumTateResOfCoeff Rc (k := k) (L := L) (U := Ro) (W := Ro)
        (unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom k X Ro) x) =
      unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)
        (compositumTateResOfCoeff Rc (k := k) (L := L) (U := X) (W := Y) x) := by
  apply (ModuleCat.mono_iff_injective
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc L Ro)).hom).mp
      inferInstance
  have hL :
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc L Ro)).hom
        (compositumTateResOfCoeff Rc (k := k) (L := L) (U := Ro) (W := Ro)
          (unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom k X Ro) x)) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro))
        (compositumUnitsHomOfCoeff Rc (k := k) (L := L) (U := Ro) (M := Ro)) 2
        (groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k X Ro))
          (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom k X Ro)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff Rc k X)).hom x)) := by
    rw [compositumTateResOfCoeff_toGroup]
    apply congrArg
    change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k Ro)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff Rc k Ro)).inv _) = _
    rw [Iso.inv_hom_id_apply]
    rfl
  have hR :
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc L Ro)).hom
        (unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)
          (compositumTateResOfCoeff Rc (k := k) (L := L) (U := X) (W := Y) x)) =
      groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom L Y Ro))
        (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)) 2
        (groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
          (compositumUnitsHomOfCoeff Rc (k := k) (L := L) (U := X) (M := Y)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff Rc k X)).hom x)) := by
    have h1 : ((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff Rc L Ro)).hom
        (unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)
          (compositumTateResOfCoeff Rc (k := k) (L := L) (U := X) (W := Y) x)) =
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom L Y Ro))
          (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff Rc L Y)).hom
            (compositumTateResOfCoeff Rc (k := k) (L := L) (U := X) (W := Y) x)) := by
      change ((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff Rc L Ro)).hom
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff Rc L Ro)).inv _) = _
      rw [Iso.inv_hom_id_apply]
      rfl
    rw [h1, compositumTateResOfCoeff_toGroup]
  rw [hL, hR]
  have hmaps :
      groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k X Ro))
          (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom k X Ro)) 2 ≫
        groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro))
          (compositumUnitsHomOfCoeff Rc (k := k) (L := L) (U := Ro) (M := Ro)) 2 =
      groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
          (compositumUnitsHomOfCoeff Rc (k := k) (L := L) (U := X) (M := Y)) 2 ≫
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom L Y Ro))
          (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom L Y Ro)) 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    apply groupCohomology.map_congr
    · apply MonoidHom.ext
      intro σ
      apply AlgEquiv.ext
      intro y
      apply (algebraMap X Ro).injective
      have hXR : algebraMap X Ro
          (towerAutHom (IsScalarTower.toAlgHom k X Ro)
            (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro) σ) y) =
          (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro) σ)
            (algebraMap X Ro y) :=
        towerAutHom_commutes (IsScalarTower.toAlgHom k X Ro) _ y
      have hRR : ∀ z : Ro,
          compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro) σ z = σ z := by
        intro z
        have := compositumRestrictionHom_commutes
          (k := k) (L := L) (U := Ro) (W := Ro) σ z
        simpa using this
      have hXY : ∀ y' : X, algebraMap X Y
          (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y)
            (towerAutHom (IsScalarTower.toAlgHom L Y Ro) σ) y') =
          (towerAutHom (IsScalarTower.toAlgHom L Y Ro) σ) (algebraMap X Y y') :=
        fun y' => compositumRestrictionHom_commutes
          (k := k) (L := L) (U := X) (W := Y) _ y'
      have hYR : ∀ z : Y, algebraMap Y Ro
          (towerAutHom (IsScalarTower.toAlgHom L Y Ro) σ z) = σ (algebraMap Y Ro z) :=
        fun z => towerAutHom_commutes (IsScalarTower.toAlgHom L Y Ro) σ z
      calc
        algebraMap X Ro
            ((MonoidHom.comp
              (towerAutHom (IsScalarTower.toAlgHom k X Ro))
              (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro))) σ y) =
            (compositumRestrictionHom (k := k) (L := L) (U := Ro) (M := Ro) σ)
              (algebraMap X Ro y) := hXR
        _ = σ (algebraMap X Ro y) := hRR _
        _ = σ (algebraMap Y Ro (algebraMap X Y y)) := by
          rw [IsScalarTower.algebraMap_apply X Y Ro]
        _ = algebraMap Y Ro
            (towerAutHom (IsScalarTower.toAlgHom L Y Ro) σ (algebraMap X Y y)) :=
          (hYR _).symm
        _ = algebraMap Y Ro
            (algebraMap X Y
              (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y)
                (towerAutHom (IsScalarTower.toAlgHom L Y Ro) σ) y)) := by
          rw [hXY]
        _ = algebraMap X Ro
            ((MonoidHom.comp
              (compositumRestrictionHom (k := k) (L := L) (U := X) (M := Y))
              (towerAutHom (IsScalarTower.toAlgHom L Y Ro))) σ y) := by
          rw [← IsScalarTower.algebraMap_apply X Y Ro]
          rfl
    · apply LinearMap.ext
      intro z
      apply (Additive.toMul (α := Roˣ)).injective
      apply Units.ext
      change algebraMap X Ro ((Additive.toMul (α := Xˣ) z : Xˣ) : X) =
        algebraMap Y Ro (algebraMap X Y ((Additive.toMul (α := Xˣ) z : Xˣ) : X))
      rw [IsScalarTower.algebraMap_apply X Y Ro]
  exact ConcreteCategory.congr_hom hmaps
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k X)).hom x)

end InterchangeOfCoeff

section KeystoneOfCoeff

variable (Rc : Type u) [CommRing Rc] [IsIntegerCoeffRing Rc]

variable {k L M : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
  [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [ValuativeExtension L M]
  [IsScalarTower k L M]

set_option maxHeartbeats 1600000 in
-- 屋根 compositum・不分岐脚・付値構造の letI 束が大きく、既定値では elaborate しきれない。
-- 単体部品は全て既定内で elaborate する。
set_option synthInstance.maxHeartbeats 400000 in
/-- **要石（res 基本類、整数係数環版）**: 有限 Galois 拡大 `M/k` と中間体 `L` について、基本類
`u_{M/k}` の `Gal(M/L)` への制限は `u_{M/L}` に一致する。`L/k` の Galois 性も p 進パッケージも
不要。 -/
theorem fundamentalClassGeneralOfCoeff_compositumTateRes :
    compositumTateResOfCoeff Rc (k := k) (L := L) (U := M) (W := M)
        (fundamentalClassGeneralOfCoeff_of_localField Rc k M) =
      fundamentalClassGeneralOfCoeff_of_localField Rc L M := by
  -- 中間体 L は k 上分離的（M/k が Galois なので）
  letI : Algebra.IsSeparable k L :=
    Algebra.isSeparable_tower_bot_of_isSeparable k L M
  -- 次数 [M:k] の正準不分岐層 U
  let nM := finrankCanonicalUnramifiedDegree k M
  let U : Type u := ↥(canonicalUnramifiedLayer (k := k) nM.val)
  let PU := canonicalUnramifiedLayer_package (k := k) nM
  letI : ValuativeRel U := PU.valuativeRel
  letI : TopologicalSpace U := PU.topologicalSpace
  letI : IsNonarchimedeanLocalField U := PU.localField
  letI : FiniteDimensional k U := PU.finiteDimensional
  letI : IsGalois k U := PU.isGalois
  letI : ValuativeExtension k U := PU.valuativeExtension
  -- 屋根 DK.M（k 上の正準 same-degree compositum）
  let DK := sameDegreeUnramifiedCompositumOfCoeff Rc PU.unramified PU.finrank_eq
  letI : Field DK.M := DK.fieldM
  letI : Algebra k DK.M := DK.algebraKM
  letI : Algebra M DK.M := DK.algebraLM
  letI : Algebra U DK.M := DK.algebraUM
  letI : FiniteDimensional k DK.M := DK.finiteDimensionalKM
  letI : FiniteDimensional M DK.M := DK.finiteDimensionalLM
  letI : FiniteDimensional U DK.M := DK.finiteDimensionalUM
  letI : IsScalarTower k M DK.M := DK.scalarTowerKLM
  letI : IsScalarTower k U DK.M := DK.scalarTowerKUM
  letI : IsGalois k DK.M := DK.isGaloisKM
  let PDK := sameDegreeCompositumLocalFieldPackageOfCoeff Rc PU.unramified PU.finrank_eq
  letI : ValuativeRel DK.M := PDK.valuativeRelM
  letI : TopologicalSpace DK.M := PDK.topologicalSpaceM
  letI : IsNonarchimedeanLocalField DK.M := PDK.localFieldM
  letI : ValuativeExtension M DK.M := PDK.valuativeExtensionLM
  letI : ValuativeExtension k DK.M := PDK.valuativeExtensionKM
  letI : IsGalois M DK.M := PDK.isGaloisLM
  -- 屋根への L-側構造
  letI : Algebra L DK.M := ((algebraMap M DK.M).comp (algebraMap L M)).toAlgebra
  letI : IsScalarTower L M DK.M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k L DK.M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k DK.M x =
      algebraMap M DK.M (algebraMap L M (algebraMap k L x))
    rw [← IsScalarTower.algebraMap_apply k L M,
      ← IsScalarTower.algebraMap_apply k M DK.M]
  letI : FiniteDimensional L DK.M := FiniteDimensional.right k L DK.M
  letI : IsGalois L DK.M := IsGalois.tower_top_of_isGalois k L DK.M
  letI : ValuativeExtension L DK.M :=
    valuativeExtension_trans_of_tower (A := L) (K := M) (E := DK.M)
  -- 屋根内の不分岐脚 W = L·U
  let Wf := compositumLegField (L := L) (U := U) (R := DK.M)
  let W : Type u := ↥Wf
  letI : Algebra U W :=
    (compositumLegHom (k := k) (L := L) (U := U) (R := DK.M)).toRingHom.toAlgebra
  letI : IsScalarTower U W DK.M := IsScalarTower.of_algebraMap_eq fun x =>
    (compositumLegHom_val (k := k) (L := L) (U := U) (R := DK.M) x).symm
  letI : IsScalarTower k U W := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (by
      change algebraMap k DK.M x = algebraMap U DK.M (algebraMap k U x)
      rw [← IsScalarTower.algebraMap_apply k U DK.M])
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional U W := FiniteDimensional.right k U W
  -- W の局所体構造（スペクトル付値）
  let PW := finiteExtensionLocalPackage L W
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : IsGalois L W :=
    compositumLegField_isGalois (k := k) (L := L) (U := U) (R := DK.M)
  letI : Algebra.IsSeparable k W := Algebra.IsSeparable.trans k L W
  letI : Algebra.IsSeparable U W :=
    Algebra.isSeparable_tower_top_of_isSeparable k U W
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : ValuativeExtension U W :=
    valuativeExtension_of_local_tower_general (K := k) (E := U) (M := W)
  -- W = L·U の compositum 性と不分岐性
  have hcompW : Algebra.adjoin k
      (Set.range (algebraMap L W) ∪ Set.range (algebraMap U W)) = ⊤ :=
    compositumLegField_compositum (k := k) (L := L) (U := U) (R := DK.M)
  have hWL : IsUnramifiedLocalExt L W :=
    unramified_of_compositum_with_unramified_left (k := k) PU.unramified hcompW
  -- 剰余塔
  letI : IsScalarTower 𝓀[k] 𝓀[L] 𝓀[W] :=
    residueScalarTower_of_local_tower_general (K := k) (E := L) (M := W)
  letI : IsScalarTower 𝓀[k] 𝓀[U] 𝓀[W] :=
    residueScalarTower_of_local_tower_general (K := k) (E := U) (M := W)
  -- Frobenius・次数・付値倍率
  have hfrob := compositumRestrictionHom_arithFrobenius
    (k := k) (L := L) (U := U) (W := W) PU.unramified hWL
  have hfI : Ideal.inertiaDeg' 𝓂[k] 𝓂[L] = Module.finrank 𝓀[k] 𝓀[L] := by
    rw [Ideal.inertiaDeg'_algebraMap]
    apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
    ext x
    rfl
  have hdvd : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank k U := by
    rw [PU.finrank_eq]
    have hfundL := finrank_eq_ramificationIdx_mul_inertiaDeg_ext k L
    have hfdvdL : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank k L :=
      ⟨Ideal.ramificationIdx' 𝓂[k] 𝓂[L], by rw [hfundL, hfI]; ring⟩
    exact hfdvdL.trans ⟨Module.finrank L M, (Module.finrank_mul_finrank k L M).symm⟩
  have hd : Module.finrank L W * Module.finrank 𝓀[k] 𝓀[L] = Module.finrank k U :=
    compositum_unramified_finrank_mul (k := k) PU.unramified hWL hcompW hdvd
  have hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        ((Ideal.ramificationIdx' 𝓂[U] 𝓂[W] : ℕ) : ℤ) *
          Multiplicative.toAdd (ordHom U u) :=
    fun u => ordHom_map_eq_ramificationIdx u
  -- エンジン: cross-base 制限は分岐指数倍
  have hengine := compositumTateRes_explicitUnramifiedFundamentalClassOfCoeff
    Rc (k := k) (L := L) (U := U) (W := W) PU.unramified hWL hd hfrob hord
  -- e = [W:U]（W/U は完全分岐）
  have hWLeq : Module.finrank 𝓀[L] 𝓀[W] = Module.finrank L W := hWL
  have hUeq : Module.finrank 𝓀[k] 𝓀[U] = Module.finrank k U := PU.unramified
  have hfUW1 : Module.finrank 𝓀[U] 𝓀[W] = 1 := by
    have h1 := Module.finrank_mul_finrank 𝓀[k] 𝓀[L] 𝓀[W]
    have h2 := Module.finrank_mul_finrank 𝓀[k] 𝓀[U] 𝓀[W]
    have h3 : Module.finrank 𝓀[k] 𝓀[W] = Module.finrank k U := by
      rw [← h1, hWLeq, mul_comm]
      exact hd
    rw [hUeq, h3] at h2
    have hpos : 0 < Module.finrank k U := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans (mul_one _).symm)
  have hfIUW : Ideal.inertiaDeg' 𝓂[U] 𝓂[W] = 1 := by
    have : Ideal.inertiaDeg' 𝓂[U] 𝓂[W] = Module.finrank 𝓀[U] 𝓀[W] := by
      rw [Ideal.inertiaDeg'_algebraMap]
      apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
      ext x
      rfl
    rw [this, hfUW1]
  have heUW : Ideal.ramificationIdx' 𝓂[U] 𝓂[W] = Module.finrank U W := by
    have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext U W
    rw [hfIUW, mul_one] at hfund
    exact hfund.symm
  -- k 上の正準 descent 等式
  have hdesc : DK.infL (fundamentalClassGeneralOfCoeff_of_localField Rc k M) =
      DK.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified Rc
        PU.unramified) := by
    change IsCanonicalUnramifiedDescentOfCoeff_of_localField Rc k M
      (fundamentalClassGeneralOfCoeff_of_localField Rc k M)
    exact fundamentalClassGeneralOfCoeff_of_localField_spec Rc
  -- infL/infU の具体 inflation 表示
  have hinfL : DK.infL (fundamentalClassGeneralOfCoeff_of_localField Rc k M) =
      unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom k M DK.M)
        (fundamentalClassGeneralOfCoeff_of_localField Rc k M) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff Rc k DK.M)).hom).mp inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff Rc PU.unramified PU.finrank_eq]
    change groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom k M DK.M))
        (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom k M DK.M)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k M)).hom
          (fundamentalClassGeneralOfCoeff_of_localField Rc k M)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k DK.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff Rc k DK.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff Rc k DK.M)).inv_hom_id_apply _).symm
  have hinfU : DK.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified Rc
        PU.unramified) =
      unramifiedTateInfOfCoeff Rc (IsScalarTower.toAlgHom k U DK.M)
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified Rc PU.unramified) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff Rc k DK.M)).hom).mp inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff Rc PU.unramified PU.finrank_eq]
    change groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom k U DK.M))
        (towerUnitsHomOfCoeff Rc (IsScalarTower.toAlgHom k U DK.M)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k U)).hom
          (explicitUnramifiedFundamentalClassOfCoeff_of_unramified Rc PU.unramified)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff Rc k DK.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff Rc k DK.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff Rc k DK.M)).inv_hom_id_apply _).symm
  -- descent 等式を L へ制限し interchange
  have hkey := congrArg
    (compositumTateResOfCoeff Rc (k := k) (L := L) (U := DK.M) (W := DK.M)) hdesc
  rw [hinfL, hinfU,
    compositumTateResOfCoeff_unramifiedTateInfOfCoeff_interchange
      Rc (k := k) (L := L) (X := M) (Y := M) (Ro := DK.M),
    compositumTateResOfCoeff_unramifiedTateInfOfCoeff_interchange
      Rc (k := k) (L := L) (X := U) (Y := W) (Ro := DK.M),
    hengine, map_zsmul,
    explicitUnramifiedFundamentalClassOfCoeff_eq_fundamentalClassGeneralOfCoeff Rc hWL,
    fundamentalClassGeneralOfCoeff_of_localField_tower_inflation Rc
      (K := L) (E := W) (M := DK.M)]
    at hkey
  -- 係数の同定: e·[R:W] = [R:M]
  have hcoeff : Ideal.ramificationIdx' 𝓂[U] 𝓂[W] * Module.finrank W DK.M =
      Module.finrank M DK.M := by
    rw [heUW, Module.finrank_mul_finrank U W DK.M]
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := U))
    calc
      Module.finrank k U * Module.finrank U DK.M = Module.finrank k DK.M :=
        Module.finrank_mul_finrank k U DK.M
      _ = Module.finrank k M * Module.finrank M DK.M :=
        (Module.finrank_mul_finrank k M DK.M).symm
      _ = Module.finrank k U * Module.finrank M DK.M := by
        rw [PU.finrank_eq]
        rfl
  -- (†)-トリック: 両辺とも [R:M] 倍の u_{R/L}
  apply unramifiedTateInfOfCoeff_injective Rc (IsScalarTower.toAlgHom L M DK.M)
  rw [hkey, fundamentalClassGeneralOfCoeff_of_localField_tower_inflation Rc
      (K := L) (E := M) (M := DK.M),
    smul_smul]
  congr 1
  exact_mod_cast hcoeff

end KeystoneOfCoeff

/-- **cross-base 要石（整数係数環版）**: `U/k` 有限 Galois・`W/L` 有限 Galois・`U ⊆ W` の塔に
対し、基本類の cross-base 制限は相対次数倍の基本類。compositum 条件も p 進パッケージも不要。 -/
theorem fundamentalClassGeneralOfCoeff_compositumTateRes_crossBase
    (Rc : Type u) [CommRing Rc] [IsIntegerCoeffRing Rc]
    {k L U W : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
    [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k W] [FiniteDimensional k W] [ValuativeExtension k W]
    [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
    [Algebra U W] [FiniteDimensional U W]
    [IsScalarTower k L W] [IsScalarTower k U W]
    [Algebra.IsSeparable k L] :
    compositumTateResOfCoeff Rc (k := k) (L := L) (U := U) (W := W)
        (fundamentalClassGeneralOfCoeff_of_localField Rc k U) =
      (Module.finrank U W : ℤ) •
        fundamentalClassGeneralOfCoeff_of_localField Rc L W := by
  letI : Algebra.IsSeparable k W := Algebra.IsSeparable.trans k L W
  -- 屋根 Ro := W の k 上正規閉包（AlgebraicClosure W 内）
  letI : Algebra.IsAlgebraic k W := Algebra.IsAlgebraic.of_finite k W
  letI : Algebra.IsAlgebraic k (AlgebraicClosure W) :=
    Algebra.IsAlgebraic.trans k (AlgebraicClosure W) (S := W)
  letI : IsAlgClosure k (AlgebraicClosure W) :=
    ⟨inferInstance, inferInstance⟩
  let Ro : Type u := ↥(IntermediateField.normalClosure k W (AlgebraicClosure W))
  -- 正規閉包は k 上分離的（W が k 上分離的なので）、したがって Galois
  have hsepRo : IntermediateField.normalClosure k W (AlgebraicClosure W) ≤
      separableClosure k (AlgebraicClosure W) :=
    normalClosure_le_iff.2 fun i =>
      have : Algebra.IsSeparable k i.fieldRange :=
        AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField i)
      le_separableClosure k (AlgebraicClosure W) _
  letI : Algebra.IsSeparable k Ro :=
    (le_separableClosure_iff k (AlgebraicClosure W) _).1 hsepRo
  letI : IsGalois k Ro := ⟨⟩
  letI : Algebra L Ro := ((algebraMap W Ro).comp (algebraMap L W)).toAlgebra
  letI : IsScalarTower L W Ro := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k L Ro := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k Ro x = algebraMap W Ro (algebraMap L W (algebraMap k L x))
    rw [← IsScalarTower.algebraMap_apply k L W,
      ← IsScalarTower.algebraMap_apply k W Ro]
  letI : Algebra U Ro := ((algebraMap W Ro).comp (algebraMap U W)).toAlgebra
  letI : IsScalarTower U W Ro := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k U Ro := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k Ro x = algebraMap W Ro (algebraMap U W (algebraMap k U x))
    rw [← IsScalarTower.algebraMap_apply k U W,
      ← IsScalarTower.algebraMap_apply k W Ro]
  letI : FiniteDimensional L Ro := FiniteDimensional.right k L Ro
  letI : FiniteDimensional U Ro := FiniteDimensional.right k U Ro
  letI : FiniteDimensional W Ro := FiniteDimensional.right k W Ro
  letI : IsGalois L Ro := IsGalois.tower_top_of_isGalois k L Ro
  -- Ro の局所体構造（スペクトル付値）
  let PR := finiteExtensionLocalPackage k Ro
  letI : ValuativeRel Ro := PR.valuativeRelE
  letI : TopologicalSpace Ro := PR.topologicalSpaceE
  letI : IsNonarchimedeanLocalField Ro := PR.localFieldE
  letI : ValuativeExtension k Ro := PR.valuativeExtensionKE
  letI : ValuativeExtension W Ro :=
    valuativeExtension_of_local_tower_general (K := k) (E := W) (M := Ro)
  letI : ValuativeExtension L Ro :=
    valuativeExtension_trans_of_tower (A := L) (K := W) (E := Ro)
  -- 主計算: 屋根上の要石 + interchange + 両側 tower inflation
  apply unramifiedTateInfOfCoeff_injective Rc (IsScalarTower.toAlgHom L W Ro)
  rw [← compositumTateResOfCoeff_unramifiedTateInfOfCoeff_interchange
      Rc (k := k) (L := L) (X := U) (Y := W) (Ro := Ro)
      (fundamentalClassGeneralOfCoeff_of_localField Rc k U),
    fundamentalClassGeneralOfCoeff_of_localField_tower_inflation Rc
      (K := k) (E := U) (M := Ro),
    map_zsmul,
    fundamentalClassGeneralOfCoeff_compositumTateRes Rc (k := k) (L := L) (M := Ro),
    map_zsmul,
    fundamentalClassGeneralOfCoeff_of_localField_tower_inflation Rc
      (K := L) (E := W) (M := Ro),
    smul_smul]
  congr 1
  exact_mod_cast (Module.finrank_mul_finrank U W Ro).symm

end LocalFieldBasics
