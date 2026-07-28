import Otriangle.LFB.GaloisAction.FundamentalClassDescent
import Otriangle.LFB.GaloisAction.UnitsHerbrand
import Otriangle.LFB.Tate.RestrictedOrder

/-!
# Fundamental classes for finite Galois extensions of local fields

This module descends the explicit unramified fundamental class through a same-degree unramified
compositum.  It defines the resulting fundamental class for a general finite Galois extension,
characterizes it by canonical unramified descent, and proves its exact additive order.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- There is a unique class on the general leg whose inflation agrees with the
characteristic-neutral explicit unramified fundamental class after passing to the same-degree
compositum. -/
theorem sameDegreeDescendedFundamentalClass_of_unramified_existsUnique
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    ∃! u : ↑(tateCohomology (galUnits k L) 2),
      D.infL u = D.infU (explicitUnramifiedFundamentalClass_of_unramified hU) := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  obtain ⟨u, hu⟩ :=
    sameDegree_explicitUnramifiedFundamentalClass_of_unramified_infU_mem_range_infL
      hU hdegree
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact sameDegreeUnramifiedCompositum_infL_injective hU hdegree
    (hv.trans hu.symm)

/-- The class descended from the characteristic-neutral explicit unramified fundamental class
through a same-degree unramified compositum. -/
noncomputable def sameDegreeDescendedFundamentalClass_of_unramified
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    ↑(tateCohomology (galUnits k L) 2) :=
  Classical.choose
    (sameDegreeDescendedFundamentalClass_of_unramified_existsUnique
      hU hdegree).exists

/-- The characteristic-neutral descended class and explicit unramified class have equal
inflations to the same-degree compositum. -/
theorem sameDegreeDescendedFundamentalClass_of_unramified_spec
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    D.infL (sameDegreeDescendedFundamentalClass_of_unramified hU hdegree) =
      D.infU (explicitUnramifiedFundamentalClass_of_unramified hU) := by
  exact Classical.choose_spec
    (sameDegreeDescendedFundamentalClass_of_unramified_existsUnique
      hU hdegree).exists

/-- Any class satisfying the characteristic-neutral same-degree unramified descent equation is
the chosen descended class. -/
theorem sameDegreeDescendedFundamentalClass_of_unramified_unique
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    {u : ↑(tateCohomology (galUnits k L) 2)}
    (hu :
      let D := sameDegreeUnramifiedCompositum hU hdegree
      D.infL u = D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) :
    u = sameDegreeDescendedFundamentalClass_of_unramified hU hdegree := by
  exact (sameDegreeDescendedFundamentalClass_of_unramified_existsUnique
    hU hdegree).unique hu
      (sameDegreeDescendedFundamentalClass_of_unramified_spec hU hdegree)

/-- There is a unique class on the general leg whose inflation agrees with the explicit
unramified fundamental class after passing to the same-degree compositum. -/
theorem sameDegreeDescendedFundamentalClass_existsUnique
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    ∃! u : ↑(tateCohomology (galUnits k L) 2),
      D.infL u = D.infU (explicitUnramifiedFundamentalClass p hU) := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (sameDegreeDescendedFundamentalClass_of_unramified_existsUnique hU hdegree)

/-- The class descended from the explicit unramified fundamental class through a same-degree
unramified compositum. -/
noncomputable def sameDegreeDescendedFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    ↑(tateCohomology (galUnits k L) 2) :=
  sameDegreeDescendedFundamentalClass_of_unramified hU hdegree

/-- The descended class and the explicit unramified class have equal inflations to the
same-degree compositum. -/
theorem sameDegreeDescendedFundamentalClass_spec
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    D.infL (sameDegreeDescendedFundamentalClass p hU hdegree) =
      D.infU (explicitUnramifiedFundamentalClass p hU) := by
  simpa [sameDegreeDescendedFundamentalClass,
    explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (sameDegreeDescendedFundamentalClass_of_unramified_spec hU hdegree)

/-- Any class satisfying the same-degree unramified descent equation is the chosen descended
fundamental class. -/
theorem sameDegreeDescendedFundamentalClass_unique
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    {u : ↑(tateCohomology (galUnits k L) 2)}
    (hu :
      let D := sameDegreeUnramifiedCompositum hU hdegree
      D.infL u = D.infU (explicitUnramifiedFundamentalClass p hU)) :
    u = sameDegreeDescendedFundamentalClass p hU hdegree := by
  have hu' :
      let D := sameDegreeUnramifiedCompositum hU hdegree
      D.infL u = D.infU (explicitUnramifiedFundamentalClass_of_unramified hU) := by
    simpa [explicitUnramifiedFundamentalClass,
      explicitUnramifiedFundamentalClass_of_unramified,
      tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using hu
  simpa [sameDegreeDescendedFundamentalClass] using
    (sameDegreeDescendedFundamentalClass_of_unramified_unique
      hU hdegree hu')

/-- The characteristic-neutral descended fundamental class has additive order equal to the
degree of the general extension. -/
theorem addOrderOf_sameDegreeDescendedFundamentalClass_of_unramified
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    addOrderOf (sameDegreeDescendedFundamentalClass_of_unramified hU hdegree) =
      Module.finrank k L := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  have hzero : Module.finrank k L •
      sameDegreeDescendedFundamentalClass_of_unramified hU hdegree = 0 := by
    have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
      simpa only [Nat.card_eq_fintype_card] using
        IsGalois.card_aut_eq_finrank k L
    rw [← hcard]
    exact tateH2_card_smul_eq_zero (galUnits k L)
      (sameDegreeDescendedFundamentalClass_of_unramified hU hdegree)
  exact addOrderOf_eq_of_map_eq_map_of_injective_of_nsmul_eq_zero
    D.infL D.infU
    (sameDegreeDescendedFundamentalClass_of_unramified hU hdegree)
    (explicitUnramifiedFundamentalClass_of_unramified hU)
    (sameDegreeUnramifiedCompositum_infU_injective hU hdegree)
    (sameDegreeDescendedFundamentalClass_of_unramified_spec hU hdegree)
    (Module.finrank k L)
    ((addOrderOf_explicitUnramifiedFundamentalClass_of_unramified hU).trans hdegree)
    hzero

/-- The descended fundamental class has additive order equal to the degree of the general
extension. -/
theorem addOrderOf_sameDegreeDescendedFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    addOrderOf (sameDegreeDescendedFundamentalClass p hU hdegree) =
      Module.finrank k L := by
  simpa [sameDegreeDescendedFundamentalClass,
    explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (addOrderOf_sameDegreeDescendedFundamentalClass_of_unramified hU hdegree)

/-! ## Descent over an arbitrary integer coefficient ring

`tateCohomology` ties the coefficient ring, the Galois group and the unit module into a single
universe, so all of the above is restricted to a base field in `Type 0`.  The companions below
carry the same descent over an arbitrary `IsIntegerCoeffRing`, hence for a base field in any
universe. -/

section DescendedOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- There is a unique class on the general leg whose inflation agrees with the explicit unramified
fundamental class after passing to the same-degree compositum, over an integer coefficient
ring. -/
theorem sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_existsUnique
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    ∃! u : ↑(tateCohomology (galUnitsOfCoeff R k L) 2),
      D.infL u = D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  obtain ⟨u, hu⟩ :=
    sameDegree_explicitUnramifiedFundamentalClassOfCoeff_infU_mem_range_infL R
      hU hdegree
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact sameDegreeUnramifiedCompositum_infL_injectiveOfCoeff R hU hdegree
    (hv.trans hu.symm)

/-- The class descended from the explicit unramified fundamental class through a same-degree
unramified compositum, over an integer coefficient ring. -/
noncomputable def sameDegreeDescendedFundamentalClassOfCoeff_of_unramified
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    ↑(tateCohomology (galUnitsOfCoeff R k L) 2) :=
  Classical.choose
    (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_existsUnique R
      hU hdegree).exists

/-- The descended class and the explicit unramified class have equal inflations to the same-degree
compositum, over an integer coefficient ring. -/
theorem sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_spec
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    D.infL (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree) =
      D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) := by
  exact Classical.choose_spec
    (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_existsUnique R
      hU hdegree).exists

/-- Any class satisfying the same-degree unramified descent equation is the chosen descended
class, over an integer coefficient ring. -/
theorem sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_unique
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    {u : ↑(tateCohomology (galUnitsOfCoeff R k L) 2)}
    (hu :
      let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
      D.infL u = D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) :
    u = sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree := by
  exact (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_existsUnique R
    hU hdegree).unique hu
      (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_spec R hU hdegree)

/-- The descended fundamental class over an integer coefficient ring has additive order equal to
the degree of the general extension. -/
theorem addOrderOf_sameDegreeDescendedFundamentalClassOfCoeff_of_unramified
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    addOrderOf (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree) =
      Module.finrank k L := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  have hzero : Module.finrank k L •
      sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree = 0 := by
    have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
      simpa only [Nat.card_eq_fintype_card] using
        IsGalois.card_aut_eq_finrank k L
    rw [← hcard]
    exact tateH2_card_smul_eq_zero (galUnitsOfCoeff R k L)
      (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree)
  exact addOrderOf_eq_of_map_eq_map_of_injective_of_nsmul_eq_zero
    D.infL D.infU
    (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R hU hdegree)
    (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)
    (sameDegreeUnramifiedCompositum_infU_injectiveOfCoeff R hU hdegree)
    (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_spec R hU hdegree)
    (Module.finrank k L)
    ((addOrderOf_explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU).trans hdegree)
    hzero

end DescendedOfCoeff

end LocalFieldBasics
namespace LocalFieldBasics

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- The fundamental class of a finite Galois extension of nonarchimedean local fields, obtained
by characteristic-neutral descent from the canonical unramified extension of the same degree. -/
noncomputable def fundamentalClassGeneral_of_localField :
    ↑(tateCohomology (galUnits k L) 2) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  exact sameDegreeDescendedFundamentalClass_of_unramified
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq

/-- The fundamental class of a finite Galois extension of nonarchimedean local fields, obtained
by descent from the canonical unramified extension of the same degree. -/
noncomputable def fundamentalClassGeneral
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    ↑(tateCohomology (galUnits k L) 2) :=
  fundamentalClassGeneral_of_localField (k := k) (L := L)

/-- The predicate that a class descends the characteristic-neutral explicit fundamental class
from the canonical unramified extension of the same degree. -/
def IsCanonicalUnramifiedDescent_of_localField
    (u : ↑(tateCohomology (galUnits k L) 2)) : Prop := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositum P.unramified P.finrank_eq
  exact D.infL u =
    D.infU (explicitUnramifiedFundamentalClass_of_unramified P.unramified)

/-- The predicate that a class descends the explicit fundamental class from the canonical
unramified extension of the same degree. -/
def IsCanonicalUnramifiedDescent
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↑(tateCohomology (galUnits k L) 2)) : Prop :=
  IsCanonicalUnramifiedDescent_of_localField u

/-- The characteristic-neutral general fundamental class satisfies canonical unramified
descent. -/
theorem fundamentalClassGeneral_of_localField_spec :
    IsCanonicalUnramifiedDescent_of_localField
      (fundamentalClassGeneral_of_localField (k := k) (L := L)) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositum P.unramified P.finrank_eq
  change D.infL
      (sameDegreeDescendedFundamentalClass_of_unramified
        (k := k) (L := L) (U := U) P.unramified P.finrank_eq) =
    D.infU (explicitUnramifiedFundamentalClass_of_unramified P.unramified)
  exact sameDegreeDescendedFundamentalClass_of_unramified_spec
    P.unramified P.finrank_eq

/-- The general fundamental class satisfies canonical unramified descent. -/
theorem fundamentalClassGeneral_spec
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    IsCanonicalUnramifiedDescent p
      (fundamentalClassGeneral (k := k) (L := L) p) := by
  simpa [fundamentalClassGeneral, IsCanonicalUnramifiedDescent] using
    (fundamentalClassGeneral_of_localField_spec (k := k) (L := L))

/-- Canonical unramified descent uniquely characterizes the characteristic-neutral general
fundamental class. -/
theorem fundamentalClassGeneral_of_localField_unique
    {u : ↑(tateCohomology (galUnits k L) 2)}
    (hu : IsCanonicalUnramifiedDescent_of_localField u) :
    u = fundamentalClassGeneral_of_localField (k := k) (L := L) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositum P.unramified P.finrank_eq
  have hu' : D.infL u =
      D.infU (explicitUnramifiedFundamentalClass_of_unramified P.unramified) := by
    exact hu
  change u = sameDegreeDescendedFundamentalClass_of_unramified
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq
  exact sameDegreeDescendedFundamentalClass_of_unramified_unique
    P.unramified P.finrank_eq hu'

/-- Canonical unramified descent uniquely characterizes the general fundamental class. -/
theorem fundamentalClassGeneral_unique
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    {u : ↑(tateCohomology (galUnits k L) 2)}
    (hu : IsCanonicalUnramifiedDescent p u) :
    u = fundamentalClassGeneral (k := k) (L := L) p := by
  simpa [fundamentalClassGeneral, IsCanonicalUnramifiedDescent] using
    (fundamentalClassGeneral_of_localField_unique (k := k) (L := L) hu)

/-- The characteristic-neutral general fundamental class has additive order equal to the degree
of the extension. -/
theorem fundamentalClassGeneral_of_localField_addOrderOf :
    addOrderOf (fundamentalClassGeneral_of_localField (k := k) (L := L)) =
      Module.finrank k L := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  change addOrderOf
      (sameDegreeDescendedFundamentalClass_of_unramified
        (k := k) (L := L) (U := U) P.unramified P.finrank_eq) =
    Module.finrank k L
  exact addOrderOf_sameDegreeDescendedFundamentalClass_of_unramified
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq

/-- The general fundamental class has additive order equal to the degree of the extension. -/
theorem fundamentalClassGeneral_addOrderOf
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    addOrderOf (fundamentalClassGeneral (k := k) (L := L) p) =
      Module.finrank k L := by
  simpa [fundamentalClassGeneral] using
    (fundamentalClassGeneral_of_localField_addOrderOf (k := k) (L := L))

/-! ## The general fundamental class over an arbitrary integer coefficient ring -/

section GeneralOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

variable (k L) in
/-- **The fundamental class of a finite Galois extension of nonarchimedean local fields over an
arbitrary integer coefficient ring**, obtained by characteristic-neutral descent from the
canonical unramified extension of the same degree.  This is
`fundamentalClassGeneral_of_localField` for a base field in any universe. -/
noncomputable def fundamentalClassGeneralOfCoeff_of_localField :
    ↑(tateCohomology (galUnitsOfCoeff R k L) 2) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  exact sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq

variable (k L) in
/-- The predicate that a class descends the explicit fundamental class from the canonical
unramified extension of the same degree, over an integer coefficient ring. -/
def IsCanonicalUnramifiedDescentOfCoeff_of_localField
    (u : ↑(tateCohomology (galUnitsOfCoeff R k L) 2)) : Prop := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositumOfCoeff R P.unramified P.finrank_eq
  exact D.infL u =
    D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R P.unramified)

/-- The general fundamental class over an integer coefficient ring satisfies canonical unramified
descent. -/
theorem fundamentalClassGeneralOfCoeff_of_localField_spec :
    IsCanonicalUnramifiedDescentOfCoeff_of_localField R k L
      (fundamentalClassGeneralOfCoeff_of_localField R k L) := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositumOfCoeff R P.unramified P.finrank_eq
  change D.infL
      (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R
        (k := k) (L := L) (U := U) P.unramified P.finrank_eq) =
    D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R P.unramified)
  exact sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_spec R
    P.unramified P.finrank_eq

/-- Canonical unramified descent uniquely characterizes the general fundamental class over an
integer coefficient ring. -/
theorem fundamentalClassGeneralOfCoeff_of_localField_unique
    {u : ↑(tateCohomology (galUnitsOfCoeff R k L) 2)}
    (hu : IsCanonicalUnramifiedDescentOfCoeff_of_localField R k L u) :
    u = fundamentalClassGeneralOfCoeff_of_localField R k L := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  let D := sameDegreeUnramifiedCompositumOfCoeff R P.unramified P.finrank_eq
  have hu' : D.infL u =
      D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R P.unramified) := by
    exact hu
  change u = sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq
  exact sameDegreeDescendedFundamentalClassOfCoeff_of_unramified_unique R
    P.unramified P.finrank_eq hu'

/-- The general fundamental class over an integer coefficient ring has additive order equal to the
degree of the extension. -/
theorem fundamentalClassGeneralOfCoeff_of_localField_addOrderOf :
    addOrderOf (fundamentalClassGeneralOfCoeff_of_localField R k L) =
      Module.finrank k L := by
  let n : CanonicalUnramifiedDegree :=
    ⟨Module.finrank k L, Module.finrank_pos.ne'⟩
  let U : Type u := ↑(canonicalUnramifiedLayer (k := k) n.val)
  let P := canonicalUnramifiedLayer_package (k := k) n
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  change addOrderOf
      (sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R
        (k := k) (L := L) (U := U) P.unramified P.finrank_eq) =
    Module.finrank k L
  exact addOrderOf_sameDegreeDescendedFundamentalClassOfCoeff_of_unramified R
    (k := k) (L := L) (U := U) P.unramified P.finrank_eq

end GeneralOfCoeff

end LocalFieldBasics
