import Otriangle.LFB.GaloisAction.FundamentalClass
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassNaturality
import Otriangle.LFB.GaloisAction.ResidueComponent

/-!
# Comparison of unramified fundamental classes

For a finite unramified extension, the explicit carry-cocycle fundamental class satisfies the
canonical same-degree unramified descent condition.  Uniqueness of canonical descent then
identifies it with the general local fundamental class.

## Main results

* `LocalFieldBasics.explicitUnramifiedFundamentalClass_canonicalDescent`: the explicit class
  satisfies canonical unramified descent.
* `LocalFieldBasics.explicitUnramifiedFundamentalClass_eq_fundamentalClassGeneral`: the explicit
  and general fundamental classes agree for finite unramified extensions.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The explicit carry-cocycle fundamental class satisfies canonical same-degree unramified
descent.  The proof compares both compositum legs with genuine unramified inflation and uses
the equality of their relative degrees. -/
theorem explicitUnramifiedFundamentalClass_canonicalDescent
    {k E : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E] [ValuativeExtension k E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] k E]
    [FiniteDimensional ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    (hE : IsUnramifiedLocalExt k E) :
    IsCanonicalUnramifiedDescent p
      (explicitUnramifiedFundamentalClass p hE) := by
  letI : FiniteDimensional ℚ_[p] k := FiniteDimensional.left ℚ_[p] k E
  letI : ValuativeExtension ℚ_[p] k := by
    constructor
    intro a b
    rw [← ValuativeExtension.vle_iff_vle (A := k) (B := E)]
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] k E,
      ← IsScalarTower.algebraMap_apply ℚ_[p] k E]
    exact ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := E) a b
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k E, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let PU := canonicalUnramifiedLayerPadicPackage p (k := k) n
  letI : ValuativeRel U := PU.valuativeRel
  letI : TopologicalSpace U := PU.topologicalSpace
  letI : IsNonarchimedeanLocalField U := PU.localField
  letI : FiniteDimensional k U := PU.finiteDimensional
  letI : IsGalois k U := PU.isGalois
  letI : ValuativeExtension k U := PU.valuativeExtension
  letI algebraQpU := PU.algebraQp
  letI moduleQpU : Module ℚ_[p] U := Algebra.toModule
  letI scalarTowerQpU := PU.scalarTowerQp
  letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] k U
  letI : ValuativeExtension ℚ_[p] U := PU.valuativeExtensionQp
  let D := sameDegreeUnramifiedCompositum PU.unramified PU.finrank_eq
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra E D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional E D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k E D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let PD := sameDegreeCompositumLocalPackage p PU.unramified PU.finrank_eq
  letI : ValuativeRel D.M := PD.valuativeRelM
  letI : TopologicalSpace D.M := PD.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := PD.localFieldM
  letI : ValuativeExtension E D.M := PD.valuativeExtensionLM
  letI : ValuativeExtension k D.M := PD.valuativeExtensionKM
  letI : IsGalois E D.M := PD.isGaloisLM
  letI : Algebra ℚ_[p] D.M := PD.algebraQpM
  letI : IsScalarTower ℚ_[p] E D.M := PD.scalarTowerQpLM
  letI : IsScalarTower ℚ_[p] k D.M := PD.scalarTowerQpKM
  letI : FiniteDimensional ℚ_[p] D.M := PD.finiteDimensionalQpM
  letI : ValuativeExtension ℚ_[p] D.M := PD.valuativeExtensionQpM
  letI : IsGalois U D.M := IsGalois.tower_top_of_isGalois k U D.M
  letI : ValuativeExtension U D.M :=
    finiteLocalTowerValuativeExtension (k := k) (L := U) (M := D.M)
  letI : IsScalarTower ℚ_[p] U D.M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      calc
        algebraMap ℚ_[p] D.M x =
            algebraMap k D.M (algebraMap ℚ_[p] k x) :=
          IsScalarTower.algebraMap_apply ℚ_[p] k D.M x
        _ = algebraMap U D.M (algebraMap k U (algebraMap ℚ_[p] k x)) :=
          IsScalarTower.algebraMap_apply k U D.M _
        _ = algebraMap U D.M (algebraMap ℚ_[p] U x) := by
          exact congrArg (algebraMap U D.M)
            (IsScalarTower.algebraMap_apply ℚ_[p] k U x).symm
  have hED : IsUnramifiedLocalExt E D.M :=
    sameDegreeUnramifiedCompositum_isUnramified PU.unramified PU.finrank_eq
  have hUD : IsUnramifiedLocalExt U D.M := by
    apply unramified_of_compositum_with_unramified (k := k) (L := U)
      (U := E) (M := D.M) hE
    rw [Set.union_comm]
    exact D.compositum
  letI : IsScalarTower 𝓀[k] 𝓀[E] 𝓀[D.M] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := E) (M := D.M)
  have hKD : IsUnramifiedLocalExt k D.M := by
    unfold IsUnramifiedLocalExt at hE hED ⊢
    calc
      Module.finrank 𝓀[k] 𝓀[D.M] =
          Module.finrank 𝓀[k] 𝓀[E] * Module.finrank 𝓀[E] 𝓀[D.M] :=
        (Module.finrank_mul_finrank 𝓀[k] 𝓀[E] 𝓀[D.M]).symm
      _ = Module.finrank k E * Module.finrank E D.M := by rw [hE, hED]
      _ = Module.finrank k D.M := Module.finrank_mul_finrank k E D.M
  have hrel : Module.finrank E D.M = Module.finrank U D.M := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := E))
    calc
      Module.finrank k E * Module.finrank E D.M = Module.finrank k D.M :=
        Module.finrank_mul_finrank k E D.M
      _ = Module.finrank k U * Module.finrank U D.M :=
        (Module.finrank_mul_finrank k U D.M).symm
      _ = Module.finrank k E * Module.finrank U D.M := by rw [PU.finrank_eq]
  let iE := IsScalarTower.toAlgHom k E D.M
  let iU := IsScalarTower.toAlgHom k U D.M
  have hinfE : D.infL (explicitUnramifiedFundamentalClass p hE) =
      unramifiedTateInf iE (explicitUnramifiedFundamentalClass p hE) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroup PU.unramified PU.finrank_eq]
    change groupCohomology.map (towerAutHom iE) (towerUnitsHom iE) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k E)).hom
          (explicitUnramifiedFundamentalClass p hE)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnits k D.M)).inv_hom_id_apply _).symm
  have hinfU : D.infU (explicitUnramifiedFundamentalClass p PU.unramified) =
      unramifiedTateInf iU
        (explicitUnramifiedFundamentalClass p PU.unramified) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroup PU.unramified PU.finrank_eq]
    change groupCohomology.map (towerAutHom iU) (towerUnitsHom iU) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
          (explicitUnramifiedFundamentalClass p PU.unramified)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnits k D.M)).inv_hom_id_apply _).symm
  change D.infL (explicitUnramifiedFundamentalClass p hE) =
    D.infU (explicitUnramifiedFundamentalClass p PU.unramified)
  rw [hinfE, hinfU,
    explicitUnramifiedFundamentalClass_tower_inflation p hE hKD hED,
    explicitUnramifiedFundamentalClass_tower_inflation p PU.unramified hKD hUD,
    hrel]

/-- For a finite unramified extension, the explicit carry-cocycle fundamental class equals the
general fundamental class, by uniqueness of canonical unramified descent. -/
theorem explicitUnramifiedFundamentalClass_eq_fundamentalClassGeneral
    {k E : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E] [ValuativeExtension k E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] k E]
    [FiniteDimensional ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    (hE : IsUnramifiedLocalExt k E) :
    explicitUnramifiedFundamentalClass p hE =
      fundamentalClassGeneral (k := k) (L := E) p :=
  fundamentalClassGeneral_unique p
    (explicitUnramifiedFundamentalClass_canonicalDescent p hE)


/-! ## Comparison over an arbitrary integer coefficient ring

`tateCohomology` pins the two statements above to a base field in `Type 0`.  The companions below
carry the same comparison over an arbitrary `IsIntegerCoeffRing`, and drop the p-adic package:
the canonical unramified layer and the same-degree common compositum are
characteristic-neutral. -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k E : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [FiniteDimensional k E] [IsGalois k E] [ValuativeExtension k E]

/-- The explicit carry-cocycle fundamental class over an integer coefficient ring satisfies
canonical same-degree unramified descent. -/
theorem explicitUnramifiedFundamentalClassOfCoeff_canonicalDescent
    (hE : IsUnramifiedLocalExt k E) :
    IsCanonicalUnramifiedDescentOfCoeff_of_localField R k E
      (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k E, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let PU := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := PU.valuativeRel
  letI : TopologicalSpace U := PU.topologicalSpace
  letI : IsNonarchimedeanLocalField U := PU.localField
  letI : FiniteDimensional k U := PU.finiteDimensional
  letI : IsGalois k U := PU.isGalois
  letI : ValuativeExtension k U := PU.valuativeExtension
  let D := sameDegreeUnramifiedCompositumOfCoeff R PU.unramified PU.finrank_eq
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra E D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional E D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k E D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let PD := sameDegreeCompositumLocalFieldPackageOfCoeff R PU.unramified PU.finrank_eq
  letI : ValuativeRel D.M := PD.valuativeRelM
  letI : TopologicalSpace D.M := PD.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := PD.localFieldM
  letI : ValuativeExtension E D.M := PD.valuativeExtensionLM
  letI : ValuativeExtension k D.M := PD.valuativeExtensionKM
  letI : IsGalois E D.M := PD.isGaloisLM
  letI : IsGalois U D.M := IsGalois.tower_top_of_isGalois k U D.M
  letI : ValuativeExtension U D.M :=
    finiteLocalTowerValuativeExtension (k := k) (L := U) (M := D.M)
  have hED : IsUnramifiedLocalExt E D.M :=
    sameDegreeUnramifiedCompositum_isUnramifiedOfCoeff R PU.unramified PU.finrank_eq
  have hUD : IsUnramifiedLocalExt U D.M := by
    apply unramified_of_compositum_with_unramified (k := k) (L := U)
      (U := E) (M := D.M) hE
    rw [Set.union_comm]
    exact D.compositum
  letI : IsScalarTower 𝓀[k] 𝓀[E] 𝓀[D.M] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := E) (M := D.M)
  have hKD : IsUnramifiedLocalExt k D.M := by
    unfold IsUnramifiedLocalExt at hE hED ⊢
    calc
      Module.finrank 𝓀[k] 𝓀[D.M] =
          Module.finrank 𝓀[k] 𝓀[E] * Module.finrank 𝓀[E] 𝓀[D.M] :=
        (Module.finrank_mul_finrank 𝓀[k] 𝓀[E] 𝓀[D.M]).symm
      _ = Module.finrank k E * Module.finrank E D.M := by rw [hE, hED]
      _ = Module.finrank k D.M := Module.finrank_mul_finrank k E D.M
  have hrel : Module.finrank E D.M = Module.finrank U D.M := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := E))
    calc
      Module.finrank k E * Module.finrank E D.M = Module.finrank k D.M :=
        Module.finrank_mul_finrank k E D.M
      _ = Module.finrank k U * Module.finrank U D.M :=
        (Module.finrank_mul_finrank k U D.M).symm
      _ = Module.finrank k E * Module.finrank U D.M := by rw [PU.finrank_eq]
  let iE := IsScalarTower.toAlgHom k E D.M
  let iU := IsScalarTower.toAlgHom k U D.M
  have hinfE : D.infL (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE) =
      unramifiedTateInfOfCoeff R iE
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff R PU.unramified PU.finrank_eq]
    change groupCohomology.map (towerAutHom iE) (towerUnitsHomOfCoeff R iE) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k E)).hom
          (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D.M)).inv_hom_id_apply _).symm
  have hinfU : D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R
        PU.unramified) =
      unramifiedTateInfOfCoeff R iU
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R PU.unramified) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom).mp
        inferInstance
    rw [sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff R PU.unramified PU.finrank_eq]
    change groupCohomology.map (towerAutHom iU) (towerUnitsHomOfCoeff R iU) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom
          (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R PU.unramified)) =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k D.M)).inv _)
    exact (((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k D.M)).inv_hom_id_apply _).symm
  change D.infL (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE) =
    D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R PU.unramified)
  rw [hinfE, hinfU,
    explicitUnramifiedFundamentalClassOfCoeff_of_unramified_tower_inflation R hE hKD hED,
    explicitUnramifiedFundamentalClassOfCoeff_of_unramified_tower_inflation R
      PU.unramified hKD hUD,
    hrel]

/-- For a finite unramified extension the explicit carry-cocycle fundamental class over an integer
coefficient ring equals the general fundamental class, by uniqueness of canonical unramified
descent. -/
theorem explicitUnramifiedFundamentalClassOfCoeff_eq_fundamentalClassGeneralOfCoeff
    (hE : IsUnramifiedLocalExt k E) :
    explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE =
      fundamentalClassGeneralOfCoeff_of_localField R k E :=
  fundamentalClassGeneralOfCoeff_of_localField_unique R
    (explicitUnramifiedFundamentalClassOfCoeff_canonicalDescent R hE)

end OfCoeff

end LocalFieldBasics
