import Otriangle.LFB.GaloisAction.CompositumInflationNaturality
import Otriangle.LFB.GaloisAction.FundamentalClass
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassNaturality
import Otriangle.LFB.GaloisAction.UnramifiedTateInfEmbeddingIndependence

/-!
# Inflation of the general local fundamental class

This module proves the same-base inflation formula for the general fundamental class in a finite
tower of local fields.  The proof compares the two canonical unramified descent equations through
separately aligned common-compositum maps.

## Main result

* `LocalFieldBasics.fundamentalClassGeneral_tower_inflation`: inflation multiplies the top
  fundamental class by the relative degree.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The canonical descent specification, exposed as a literal equality for the canonical layer
and same-degree common compositum selected outside the definition. -/
private theorem fundamentalClassGeneral_external_spec
    {k L : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
    [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    let n := finrankCanonicalUnramifiedDegree k L
    let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
    let P := canonicalUnramifiedLayerPadicPackage p (k := k) n
    letI : ValuativeRel U := P.valuativeRel
    letI : TopologicalSpace U := P.topologicalSpace
    letI : IsNonarchimedeanLocalField U := P.localField
    letI : FiniteDimensional k U := P.finiteDimensional
    letI : IsGalois k U := P.isGalois
    letI : ValuativeExtension k U := P.valuativeExtension
    letI _algebraQpU : Algebra ℚ_[p] U := P.algebraQp
    letI _moduleQpU : Module ℚ_[p] U := Algebra.toModule
    letI _scalarTowerQpU : IsScalarTower ℚ_[p] k U := P.scalarTowerQp
    letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] k U
    letI : ValuativeExtension ℚ_[p] U := P.valuativeExtensionQp
    let D := sameDegreeUnramifiedCompositum P.unramified P.finrank_eq
    D.infL (fundamentalClassGeneral (k := k) (L := L) p) =
      D.infU (explicitUnramifiedFundamentalClass p P.unramified) := by
  dsimp only
  let n := finrankCanonicalUnramifiedDegree k L
  let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayerPadicPackage p (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  letI _algebraQpU : Algebra ℚ_[p] U := P.algebraQp
  letI _moduleQpU : Module ℚ_[p] U := Algebra.toModule
  letI _scalarTowerQpU : IsScalarTower ℚ_[p] k U := P.scalarTowerQp
  letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] k U
  letI : ValuativeExtension ℚ_[p] U := P.valuativeExtensionQp
  let D := sameDegreeUnramifiedCompositum P.unramified P.finrank_eq
  change IsCanonicalUnramifiedDescent p
    (fundamentalClassGeneral (k := k) (L := L) p)
  exact fundamentalClassGeneral_spec p

/-- In a finite tower over a fixed local base, inflation sends the lower class to the
relative-degree multiple of the upper general fundamental class. -/
theorem fundamentalClassGeneral_tower_inflation
    {K E M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
    [FiniteDimensional ℚ_[p] M] [ValuativeExtension ℚ_[p] M] :
    unramifiedTateInf (IsScalarTower.toAlgHom K E M)
        (fundamentalClassGeneral (k := K) (L := E) p) =
      (Module.finrank E M : ℤ) •
        fundamentalClassGeneral (k := K) (L := M) p := by
  letI : FiniteDimensional ℚ_[p] K := FiniteDimensional.left ℚ_[p] K E
  letI : ValuativeExtension ℚ_[p] K := by
    constructor
    intro a b
    rw [← ValuativeExtension.vle_iff_vle (A := K) (B := E)]
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] K E,
      ← IsScalarTower.algebraMap_apply ℚ_[p] K E]
    exact ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := E) a b
  let n := finrankCanonicalUnramifiedDegree K E
  let N := finrankCanonicalUnramifiedDegree K M
  let h := finrankCanonicalUnramifiedDegree_mono K E M
  let U := ↥(canonicalUnramifiedLayer (k := K) n.val)
  let V := ↥(canonicalUnramifiedLayer (k := K) N.val)
  let PU := canonicalUnramifiedLayerPadicPackage p (k := K) n
  let PV := canonicalUnramifiedLayerPadicPackage p (k := K) N
  letI : ValuativeRel U := PU.valuativeRel
  letI : TopologicalSpace U := PU.topologicalSpace
  letI : IsNonarchimedeanLocalField U := PU.localField
  letI : FiniteDimensional K U := PU.finiteDimensional
  letI : IsGalois K U := PU.isGalois
  letI : ValuativeExtension K U := PU.valuativeExtension
  letI _algebraQpU : Algebra ℚ_[p] U := PU.algebraQp
  letI _moduleQpU : Module ℚ_[p] U := Algebra.toModule
  letI _scalarTowerQpU : IsScalarTower ℚ_[p] K U := PU.scalarTowerQp
  letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] K U
  letI : ValuativeExtension ℚ_[p] U := PU.valuativeExtensionQp
  letI : ValuativeRel V := PV.valuativeRel
  letI : TopologicalSpace V := PV.topologicalSpace
  letI : IsNonarchimedeanLocalField V := PV.localField
  letI : FiniteDimensional K V := PV.finiteDimensional
  letI : IsGalois K V := PV.isGalois
  letI : ValuativeExtension K V := PV.valuativeExtension
  letI _algebraQpV : Algebra ℚ_[p] V := PV.algebraQp
  letI _moduleQpV : Module ℚ_[p] V := Algebra.toModule
  letI _scalarTowerQpV : IsScalarTower ℚ_[p] K V := PV.scalarTowerQp
  letI : FiniteDimensional ℚ_[p] V := FiniteDimensional.trans ℚ_[p] K V
  letI : ValuativeExtension ℚ_[p] V := PV.valuativeExtensionQp
  letI : Algebra U V := canonicalLayerAlgebra (k := K) h
  letI : IsScalarTower K U V :=
    IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
  letI : FiniteDimensional U V :=
    canonicalLayerRelativeFiniteDimensional (k := K) h
  letI : Module.Free U V := Module.Free.of_divisionRing U V
  letI : IsGalois U V := IsGalois.tower_top_of_isGalois K U V
  letI : ValuativeExtension U V :=
    finiteLocalTowerValuativeExtension (k := K) (L := U) (M := V)
  letI : IsScalarTower ℚ_[p] U V :=
    canonicalLayerRelativePadicScalarTower p (k := K) h
  have hUV : IsUnramifiedLocalExt U V :=
    canonicalLayerRelativeUnramified (k := K) h
  have hdegreeE : Module.finrank K U = Module.finrank K E := PU.finrank_eq
  have hdegreeM : Module.finrank K V = Module.finrank K M := PV.finrank_eq
  have hrelative : Module.finrank U V = Module.finrank E M :=
    canonicalLayerRelative_finrank_eq_tower K E M
  let DE := sameDegreeUnramifiedCompositum PU.unramified hdegreeE
  let DM := sameDegreeUnramifiedCompositum PV.unramified hdegreeM
  letI : Field DE.M := DE.fieldM
  letI : Algebra K DE.M := DE.algebraKM
  letI : Algebra E DE.M := DE.algebraLM
  letI : Algebra U DE.M := DE.algebraUM
  letI : FiniteDimensional K DE.M := DE.finiteDimensionalKM
  letI : FiniteDimensional E DE.M := DE.finiteDimensionalLM
  letI : IsScalarTower K E DE.M := DE.scalarTowerKLM
  letI : IsScalarTower K U DE.M := DE.scalarTowerKUM
  letI : IsGalois K DE.M := DE.isGaloisKM
  let PDE := sameDegreeCompositumLocalPackage p PU.unramified hdegreeE
  letI : ValuativeRel DE.M := PDE.valuativeRelM
  letI : TopologicalSpace DE.M := PDE.topologicalSpaceM
  letI : IsNonarchimedeanLocalField DE.M := PDE.localFieldM
  letI : ValuativeExtension K DE.M := PDE.valuativeExtensionKM
  letI : Field DM.M := DM.fieldM
  letI : Algebra K DM.M := DM.algebraKM
  letI : Algebra M DM.M := DM.algebraLM
  letI : Algebra V DM.M := DM.algebraUM
  letI : FiniteDimensional K DM.M := DM.finiteDimensionalKM
  letI : FiniteDimensional M DM.M := DM.finiteDimensionalLM
  letI : IsScalarTower K M DM.M := DM.scalarTowerKLM
  letI : IsScalarTower K V DM.M := DM.scalarTowerKUM
  letI : IsGalois K DM.M := DM.isGaloisKM
  let PDM := sameDegreeCompositumLocalPackage p PV.unramified hdegreeM
  letI : ValuativeRel DM.M := PDM.valuativeRelM
  letI : TopologicalSpace DM.M := PDM.topologicalSpaceM
  letI : IsNonarchimedeanLocalField DM.M := PDM.localFieldM
  letI : ValuativeExtension K DM.M := PDM.valuativeExtensionKM
  let fL := IsScalarTower.toAlgHom K E M
  let fU := IsScalarTower.toAlgHom K U V
  let tL := compositumTransitionGeneral
    DE.toSameDegreeUnramifiedCompositumFieldData
    DM.toSameDegreeUnramifiedCompositumFieldData fL fU
  let tU := compositumTransitionUnramified
    DE.toSameDegreeUnramifiedCompositumFieldData
    DM.toSameDegreeUnramifiedCompositumFieldData fL fU
  let jL : DE.M →ₐ[K] DM.M := tL.1
  let jU : DE.M →ₐ[K] DM.M := tU.1
  have hjL : jL.comp (IsScalarTower.toAlgHom K E DE.M) =
      (IsScalarTower.toAlgHom K M DM.M).comp fL := tL.2
  have hjU : jU.comp (IsScalarTower.toAlgHom K U DE.M) =
      (IsScalarTower.toAlgHom K V DM.M).comp fU := tU.2
  let uE := fundamentalClassGeneral (k := K) (L := E) p
  let uM := fundamentalClassGeneral (k := K) (L := M) p
  let cU := explicitUnramifiedFundamentalClass p PU.unramified
  let cV := explicitUnramifiedFundamentalClass p PV.unramified
  have hdescE : DE.infL uE = DE.infU cU :=
    fundamentalClassGeneral_external_spec (k := K) (L := E) p
  have hdescM : DM.infL uM = DM.infU cV :=
    fundamentalClassGeneral_external_spec (k := K) (L := M) p
  have hclass : unramifiedTateInf fU cU =
      (Module.finrank E M : ℤ) • cV := by
    calc
      unramifiedTateInf fU cU =
          (Module.finrank U V : ℤ) • cV :=
        explicitUnramifiedFundamentalClass_tower_inflation
          p PU.unramified PV.unramified hUV
      _ = (Module.finrank E M : ℤ) • cV := by rw [hrelative]
  apply sameDegreeUnramifiedCompositum_infL_injective PV.unramified hdegreeM
  calc
    DM.infL (unramifiedTateInf fL uE) =
        unramifiedTateInf jL (DE.infL uE) :=
      (sameDegreeCompositum_infL_transition p PU.unramified PV.unramified
        hdegreeE hdegreeM fL jL hjL uE).symm
    _ = unramifiedTateInf jL (DE.infU cU) := by rw [hdescE]
    _ = unramifiedTateInf jU (DE.infU cU) := by
      rw [unramifiedTateInf_algHom_independent jL jU]
    _ = DM.infU (unramifiedTateInf fU cU) :=
      sameDegreeCompositum_infU_transition p PU.unramified PV.unramified
        hdegreeE hdegreeM fU jU hjU cU
    _ = DM.infU ((Module.finrank E M : ℤ) • cV) := by rw [hclass]
    _ = (Module.finrank E M : ℤ) • DM.infU cV := map_zsmul _ _ _
    _ = (Module.finrank E M : ℤ) • DM.infL uM := by rw [hdescM]
    _ = DM.infL ((Module.finrank E M : ℤ) • uM) := (map_zsmul _ _ _).symm

end LocalFieldBasics
