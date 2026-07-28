import Otriangle.LFB.Extension.SameDegreeCompositumTransition
import Otriangle.LFB.Extension.CompositumLocalPackage
import Otriangle.LFB.GaloisAction.CanonicalUnramifiedTowerPackage
import Otriangle.LFB.GaloisAction.FundamentalClassDescent
import Otriangle.LFB.GaloisAction.UnramifiedTateInfNaturality

/-!
# Naturality of inflation through common composita

This module proves that both inflation legs of a same-degree common compositum commute with an
aligned transition to another common compositum.  It also records the degree bookkeeping for the
canonical unramified layers attached to a finite tower.

## Main results

* `LocalFieldBasics.canonicalLayerRelative_finrank_eq_tower`: the relative canonical-layer degree
  equals the relative degree in the original tower.
* `LocalFieldBasics.sameDegreeCompositum_infL_transition`: naturality of the general leg.
* `LocalFieldBasics.sameDegreeCompositum_infU_transition`: naturality of the unramified leg.
* The `…OfCoeff` and `…_of_localField` companions of the last two: neither leg uses the residue
  characteristic, so both are stated without a p-adic package and for a base field in any
  universe.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The canonical unramified degree attached to a finite extension. -/
def finrankCanonicalUnramifiedDegree
    (k E : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] :
    CanonicalUnramifiedDegree :=
  ⟨Module.finrank k E, Module.finrank_pos.ne'⟩

/-- A finite tower induces divisibility between its two canonical unramified degrees. -/
theorem finrankCanonicalUnramifiedDegree_mono
    (k E M : Type u) [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M]
    [FiniteDimensional k E] [FiniteDimensional k M] [FiniteDimensional E M]
    [IsScalarTower k E M] :
    finrankCanonicalUnramifiedDegree k E ≤
      finrankCanonicalUnramifiedDegree k M := by
  change Module.finrank k E ∣ Module.finrank k M
  exact ⟨Module.finrank E M, (Module.finrank_mul_finrank k E M).symm⟩

/-- The relative degree between the canonical unramified layers attached to a finite tower equals
the relative degree of the original tower. -/
theorem canonicalLayerRelative_finrank_eq_tower
    (k E M : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [FiniteDimensional k E] [FiniteDimensional k M] [FiniteDimensional E M]
    [IsScalarTower k E M] :
    let n := finrankCanonicalUnramifiedDegree k E
    let N := finrankCanonicalUnramifiedDegree k M
    let h := finrankCanonicalUnramifiedDegree_mono k E M
    let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
    let V := ↥(canonicalUnramifiedLayer (k := k) N.val)
    let Pn := canonicalUnramifiedLayer_package (k := k) n
    let PN := canonicalUnramifiedLayer_package (k := k) N
    letI : FiniteDimensional k U := Pn.finiteDimensional
    letI : FiniteDimensional k V := PN.finiteDimensional
    letI : Algebra U V := canonicalLayerAlgebra (k := k) h
    letI : IsScalarTower k U V :=
      IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
    letI : FiniteDimensional U V :=
      canonicalLayerRelativeFiniteDimensional (k := k) h
    letI : Module.Free U V := Module.Free.of_divisionRing U V
    Module.finrank U V = Module.finrank E M := by
  dsimp only
  let n := finrankCanonicalUnramifiedDegree k E
  let N := finrankCanonicalUnramifiedDegree k M
  let h := finrankCanonicalUnramifiedDegree_mono k E M
  let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
  let V := ↥(canonicalUnramifiedLayer (k := k) N.val)
  let Pn := canonicalUnramifiedLayer_package (k := k) n
  let PN := canonicalUnramifiedLayer_package (k := k) N
  letI : FiniteDimensional k U := Pn.finiteDimensional
  letI : FiniteDimensional k V := PN.finiteDimensional
  letI : Algebra U V := canonicalLayerAlgebra (k := k) h
  letI : IsScalarTower k U V :=
    IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
  letI : FiniteDimensional U V :=
    canonicalLayerRelativeFiniteDimensional (k := k) h
  letI : Module.Free U V := Module.Free.of_divisionRing U V
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := U))
  calc
    Module.finrank k U * Module.finrank U V = Module.finrank k V :=
      Module.finrank_mul_finrank k U V
    _ = Module.finrank k M := PN.finrank_eq
    _ = Module.finrank k E * Module.finrank E M :=
      (Module.finrank_mul_finrank k E M).symm
    _ = Module.finrank k U * Module.finrank E M := by
      rw [Pn.finrank_eq]
      rfl

/-! ## Characteristic-neutral transitions over an arbitrary integer coefficient ring

The two transition statements below mention no p-adic data: the compositum only needs the
characteristic-neutral local-field structures supplied by
`sameDegreeCompositumLocalFieldPackageOfCoeff`.  The p-adic forms further down are thin instances
of the `_of_localField` forms, which are in turn the `R := ℤ` instances of these. -/

section TransitionOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

variable {k L₁ L₂ U₁ U₂ : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Field U₁] [ValuativeRel U₁] [TopologicalSpace U₁] [IsNonarchimedeanLocalField U₁]
  [Field U₂] [ValuativeRel U₂] [TopologicalSpace U₂] [IsNonarchimedeanLocalField U₂]
  [Algebra k L₁] [FiniteDimensional k L₁] [IsGalois k L₁] [ValuativeExtension k L₁]
  [Algebra k L₂] [FiniteDimensional k L₂] [IsGalois k L₂] [ValuativeExtension k L₂]
  [Algebra k U₁] [FiniteDimensional k U₁] [IsGalois k U₁] [ValuativeExtension k U₁]
  [Algebra k U₂] [FiniteDimensional k U₂] [IsGalois k U₂] [ValuativeExtension k U₂]

/-- **Inflation through the general leg of a same-degree compositum commutes with every transition
aligned with the two general-extension legs**, over an arbitrary integer coefficient ring and with
no reference to the residue characteristic.  This is `sameDegreeCompositum_infL_transition` freed
of the p-adic package and of `Type 0`. -/
theorem sameDegreeCompositum_infL_transitionOfCoeff
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : L₁ →ₐ[k] L₂) :
    let D₁ := sameDegreeUnramifiedCompositumOfCoeff R hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositumOfCoeff R hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iL₁ := IsScalarTower.toAlgHom k L₁ D₁.M
    let iL₂ := IsScalarTower.toAlgHom k L₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iL₁ = iL₂.comp f →
      ∀ x : ↑(tateCohomology (galUnitsOfCoeff R k L₁) 2),
        unramifiedTateInfOfCoeff R j (D₁.infL x) =
          D₂.infL (unramifiedTateInfOfCoeff R f x) := by
  dsimp only
  intro j hj x
  let D₁ := sameDegreeUnramifiedCompositumOfCoeff R hU₁ hdegree₁
  let D₂ := sameDegreeUnramifiedCompositumOfCoeff R hU₂ hdegree₂
  letI : Field D₁.M := D₁.fieldM
  letI : Algebra k D₁.M := D₁.algebraKM
  letI : Algebra L₁ D₁.M := D₁.algebraLM
  letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
  letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
  letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
  letI : IsGalois k D₁.M := D₁.isGaloisKM
  let P₁ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₁ hdegree₁
  letI : ValuativeRel D₁.M := P₁.valuativeRelM
  letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
  letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
  letI : Field D₂.M := D₂.fieldM
  letI : Algebra k D₂.M := D₂.algebraKM
  letI : Algebra L₂ D₂.M := D₂.algebraLM
  letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
  letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
  letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
  letI : IsGalois k D₂.M := D₂.isGaloisKM
  let P₂ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₂ hdegree₂
  letI : ValuativeRel D₂.M := P₂.valuativeRelM
  letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
  letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
  let iL₁ := IsScalarTower.toAlgHom k L₁ D₁.M
  let iL₂ := IsScalarTower.toAlgHom k L₂ D₂.M
  have hD₁ (z : ↑(tateCohomology (galUnitsOfCoeff R k L₁) 2)) :
      D₁.infL z = unramifiedTateInfOfCoeff R iL₁ z := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₁.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff R hU₁ hdegree₁ z]
    change groupCohomology.map (towerAutHom iL₁) (towerUnitsHomOfCoeff R iL₁) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k L₁)).hom z) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₁.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D₁.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D₁.M)).inv_hom_id_apply _).symm
  have hD₂ (z : ↑(tateCohomology (galUnitsOfCoeff R k L₂) 2)) :
      D₂.infL z = unramifiedTateInfOfCoeff R iL₂ z := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₂.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff R hU₂ hdegree₂ z]
    change groupCohomology.map (towerAutHom iL₂) (towerUnitsHomOfCoeff R iL₂) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k L₂)).hom z) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₂.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D₂.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D₂.M)).inv_hom_id_apply _).symm
  rw [hD₁, hD₂]
  change ((unramifiedTateInfOfCoeff R j).comp (unramifiedTateInfOfCoeff R iL₁)) x =
    ((unramifiedTateInfOfCoeff R iL₂).comp (unramifiedTateInfOfCoeff R f)) x
  rw [← unramifiedTateInfOfCoeff_comp, ← unramifiedTateInfOfCoeff_comp, hj]

/-- **Inflation through the unramified leg of a same-degree compositum commutes with every
transition aligned with the two unramified legs**, over an arbitrary integer coefficient ring and
with no reference to the residue characteristic. -/
theorem sameDegreeCompositum_infU_transitionOfCoeff
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : U₁ →ₐ[k] U₂) :
    let D₁ := sameDegreeUnramifiedCompositumOfCoeff R hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositumOfCoeff R hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : Algebra U₁ D₁.M := D₁.algebraUM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : Algebra U₂ D₂.M := D₂.algebraUM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iU₁ := IsScalarTower.toAlgHom k U₁ D₁.M
    let iU₂ := IsScalarTower.toAlgHom k U₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iU₁ = iU₂.comp f →
      ∀ x : ↑(tateCohomology (galUnitsOfCoeff R k U₁) 2),
        unramifiedTateInfOfCoeff R j (D₁.infU x) =
          D₂.infU (unramifiedTateInfOfCoeff R f x) := by
  dsimp only
  intro j hj x
  let D₁ := sameDegreeUnramifiedCompositumOfCoeff R hU₁ hdegree₁
  let D₂ := sameDegreeUnramifiedCompositumOfCoeff R hU₂ hdegree₂
  letI : Field D₁.M := D₁.fieldM
  letI : Algebra k D₁.M := D₁.algebraKM
  letI : Algebra L₁ D₁.M := D₁.algebraLM
  letI : Algebra U₁ D₁.M := D₁.algebraUM
  letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
  letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
  letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
  letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
  letI : IsGalois k D₁.M := D₁.isGaloisKM
  let P₁ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₁ hdegree₁
  letI : ValuativeRel D₁.M := P₁.valuativeRelM
  letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
  letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
  letI : Field D₂.M := D₂.fieldM
  letI : Algebra k D₂.M := D₂.algebraKM
  letI : Algebra L₂ D₂.M := D₂.algebraLM
  letI : Algebra U₂ D₂.M := D₂.algebraUM
  letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
  letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
  letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
  letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
  letI : IsGalois k D₂.M := D₂.isGaloisKM
  let P₂ := sameDegreeCompositumLocalFieldPackageOfCoeff R hU₂ hdegree₂
  letI : ValuativeRel D₂.M := P₂.valuativeRelM
  letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
  letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
  let iU₁ := IsScalarTower.toAlgHom k U₁ D₁.M
  let iU₂ := IsScalarTower.toAlgHom k U₂ D₂.M
  have hD₁ (z : ↑(tateCohomology (galUnitsOfCoeff R k U₁) 2)) :
      D₁.infU z = unramifiedTateInfOfCoeff R iU₁ z := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₁.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff R hU₁ hdegree₁ z]
    change groupCohomology.map (towerAutHom iU₁) (towerUnitsHomOfCoeff R iU₁) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U₁)).hom z) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₁.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D₁.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D₁.M)).inv_hom_id_apply _).symm
  have hD₂ (z : ↑(tateCohomology (galUnitsOfCoeff R k U₂) 2)) :
      D₂.infU z = unramifiedTateInfOfCoeff R iU₂ z := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₂.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff R hU₂ hdegree₂ z]
    change groupCohomology.map (towerAutHom iU₂) (towerUnitsHomOfCoeff R iU₂) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U₂)).hom z) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D₂.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D₂.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D₂.M)).inv_hom_id_apply _).symm
  rw [hD₁, hD₂]
  change ((unramifiedTateInfOfCoeff R j).comp (unramifiedTateInfOfCoeff R iU₁)) x =
    ((unramifiedTateInfOfCoeff R iU₂).comp (unramifiedTateInfOfCoeff R f)) x
  rw [← unramifiedTateInfOfCoeff_comp, ← unramifiedTateInfOfCoeff_comp, hj]

end TransitionOfCoeff

section TransitionOfLocalField

variable {k L₁ L₂ U₁ U₂ : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Field U₁] [ValuativeRel U₁] [TopologicalSpace U₁] [IsNonarchimedeanLocalField U₁]
  [Field U₂] [ValuativeRel U₂] [TopologicalSpace U₂] [IsNonarchimedeanLocalField U₂]
  [Algebra k L₁] [FiniteDimensional k L₁] [IsGalois k L₁] [ValuativeExtension k L₁]
  [Algebra k L₂] [FiniteDimensional k L₂] [IsGalois k L₂] [ValuativeExtension k L₂]
  [Algebra k U₁] [FiniteDimensional k U₁] [IsGalois k U₁] [ValuativeExtension k U₁]
  [Algebra k U₂] [FiniteDimensional k U₂] [IsGalois k U₂] [ValuativeExtension k U₂]

/-- Naturality of the general leg, in characteristic-neutral form. -/
theorem sameDegreeCompositum_infL_transition_of_localField
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : L₁ →ₐ[k] L₂) :
    let D₁ := sameDegreeUnramifiedCompositum hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositum hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalFieldPackage hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalFieldPackage hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iL₁ := IsScalarTower.toAlgHom k L₁ D₁.M
    let iL₂ := IsScalarTower.toAlgHom k L₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iL₁ = iL₂.comp f →
      ∀ x : ↑(tateCohomology (galUnits k L₁) 2),
        unramifiedTateInf j (D₁.infL x) =
          D₂.infL (unramifiedTateInf f x) :=
  sameDegreeCompositum_infL_transitionOfCoeff ℤ hU₁ hU₂ hdegree₁ hdegree₂ f

/-- Naturality of the unramified leg, in characteristic-neutral form. -/
theorem sameDegreeCompositum_infU_transition_of_localField
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : U₁ →ₐ[k] U₂) :
    let D₁ := sameDegreeUnramifiedCompositum hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositum hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : Algebra U₁ D₁.M := D₁.algebraUM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalFieldPackage hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : Algebra U₂ D₂.M := D₂.algebraUM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalFieldPackage hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iU₁ := IsScalarTower.toAlgHom k U₁ D₁.M
    let iU₂ := IsScalarTower.toAlgHom k U₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iU₁ = iU₂.comp f →
      ∀ x : ↑(tateCohomology (galUnits k U₁) 2),
        unramifiedTateInf j (D₁.infU x) =
          D₂.infU (unramifiedTateInf f x) :=
  sameDegreeCompositum_infU_transitionOfCoeff ℤ hU₁ hU₂ hdegree₁ hdegree₂ f

end TransitionOfLocalField

variable {k L₁ L₂ U₁ U₂ : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Field U₁] [ValuativeRel U₁] [TopologicalSpace U₁] [IsNonarchimedeanLocalField U₁]
  [Field U₂] [ValuativeRel U₂] [TopologicalSpace U₂] [IsNonarchimedeanLocalField U₂]
  [Algebra k L₁] [FiniteDimensional k L₁] [IsGalois k L₁] [ValuativeExtension k L₁]
  [Algebra k L₂] [FiniteDimensional k L₂] [IsGalois k L₂] [ValuativeExtension k L₂]
  [Algebra k U₁] [FiniteDimensional k U₁] [IsGalois k U₁] [ValuativeExtension k U₁]
  [Algebra k U₂] [FiniteDimensional k U₂] [IsGalois k U₂] [ValuativeExtension k U₂]

/-- Inflation through the general leg of a same-degree compositum commutes with every transition
aligned with the two general-extension legs. -/
theorem sameDegreeCompositum_infL_transition
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k]
    [Algebra ℚ_[p] L₁] [IsScalarTower ℚ_[p] k L₁]
    [FiniteDimensional ℚ_[p] L₁] [ValuativeExtension ℚ_[p] L₁]
    [Algebra ℚ_[p] L₂] [IsScalarTower ℚ_[p] k L₂]
    [FiniteDimensional ℚ_[p] L₂] [ValuativeExtension ℚ_[p] L₂]
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : L₁ →ₐ[k] L₂) :
    let D₁ := sameDegreeUnramifiedCompositum hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositum hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalPackage p hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalPackage p hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iL₁ := IsScalarTower.toAlgHom k L₁ D₁.M
    let iL₂ := IsScalarTower.toAlgHom k L₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iL₁ = iL₂.comp f →
      ∀ x : ↑(tateCohomology (galUnits k L₁) 2),
        unramifiedTateInf j (D₁.infL x) =
          D₂.infL (unramifiedTateInf f x) :=
  sameDegreeCompositum_infL_transition_of_localField hU₁ hU₂ hdegree₁ hdegree₂ f

/-- Inflation through the unramified leg of a same-degree compositum commutes with every
transition aligned with the two unramified legs. -/
theorem sameDegreeCompositum_infU_transition
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k]
    [Algebra ℚ_[p] L₁] [IsScalarTower ℚ_[p] k L₁]
    [FiniteDimensional ℚ_[p] L₁] [ValuativeExtension ℚ_[p] L₁]
    [Algebra ℚ_[p] L₂] [IsScalarTower ℚ_[p] k L₂]
    [FiniteDimensional ℚ_[p] L₂] [ValuativeExtension ℚ_[p] L₂]
    (hU₁ : IsUnramifiedLocalExt k U₁)
    (hU₂ : IsUnramifiedLocalExt k U₂)
    (hdegree₁ : Module.finrank k U₁ = Module.finrank k L₁)
    (hdegree₂ : Module.finrank k U₂ = Module.finrank k L₂)
    (f : U₁ →ₐ[k] U₂) :
    let D₁ := sameDegreeUnramifiedCompositum hU₁ hdegree₁
    let D₂ := sameDegreeUnramifiedCompositum hU₂ hdegree₂
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : Algebra U₁ D₁.M := D₁.algebraUM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : FiniteDimensional L₁ D₁.M := D₁.finiteDimensionalLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    let P₁ := sameDegreeCompositumLocalPackage p hU₁ hdegree₁
    letI : ValuativeRel D₁.M := P₁.valuativeRelM
    letI : TopologicalSpace D₁.M := P₁.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₁.M := P₁.localFieldM
    letI : ValuativeExtension k D₁.M := P₁.valuativeExtensionKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : Algebra U₂ D₂.M := D₂.algebraUM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : FiniteDimensional L₂ D₂.M := D₂.finiteDimensionalLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    let P₂ := sameDegreeCompositumLocalPackage p hU₂ hdegree₂
    letI : ValuativeRel D₂.M := P₂.valuativeRelM
    letI : TopologicalSpace D₂.M := P₂.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D₂.M := P₂.localFieldM
    letI : ValuativeExtension k D₂.M := P₂.valuativeExtensionKM
    let iU₁ := IsScalarTower.toAlgHom k U₁ D₁.M
    let iU₂ := IsScalarTower.toAlgHom k U₂ D₂.M
    ∀ (j : D₁.M →ₐ[k] D₂.M), j.comp iU₁ = iU₂.comp f →
      ∀ x : ↑(tateCohomology (galUnits k U₁) 2),
        unramifiedTateInf j (D₁.infU x) =
          D₂.infU (unramifiedTateInf f x) :=
  sameDegreeCompositum_infU_transition_of_localField hU₁ hU₂ hdegree₁ hdegree₂ f

end LocalFieldBasics
