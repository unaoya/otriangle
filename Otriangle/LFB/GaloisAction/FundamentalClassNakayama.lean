import Otriangle.LFB.GaloisAction.FundamentalClass
import Otriangle.LFB.GaloisAction.LocalUnitsNakayama

/-!
# The canonical local fundamental class and Tate--Nakayama

This module connects the canonical descended fundamental class to the class-module
Tate--Nakayama dimension shift.  The restriction--corestriction index identity together with
annihilation by the subgroup cardinality forces every restriction of the canonical class to have
order equal to the subgroup cardinality, without a finiteness or cohomology-cardinality hypothesis.
Finiteness and the subgroup-cardinality bound enter only in the subsequent passage from exact
restriction order to the Tate-fundamental-class and bijectivity statements.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Every subgroup restriction of the characteristic-neutral general fundamental class has
additive order equal to the subgroup cardinality. -/
theorem fundamentalClassGeneral_of_localField_restrictionOrder :
    ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf
        (tateRes2 (galUnits k L) H
          (fundamentalClassGeneral_of_localField (k := k) (L := L))) =
        Fintype.card H := by
  apply tateRestrictionOrder_of_order_eq_card
    (galUnits k L) (fundamentalClassGeneral_of_localField (k := k) (L := L))
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    simpa only [Nat.card_eq_fintype_card] using
      IsGalois.card_aut_eq_finrank k L
  rw [hcard]
  exact fundamentalClassGeneral_of_localField_addOrderOf (k := k) (L := L)

/-- Every subgroup restriction of the canonical general fundamental class has additive order
equal to the subgroup cardinality.  This is the mixed-characteristic compatibility wrapper for
`fundamentalClassGeneral_of_localField_restrictionOrder`. -/
theorem fundamentalClassGeneral_restrictionOrder
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf
        (tateRes2 (galUnits k L) H
          (fundamentalClassGeneral (k := k) (L := L) p)) = Fintype.card H := by
  simpa [fundamentalClassGeneral] using
    (fundamentalClassGeneral_of_localField_restrictionOrder (k := k) (L := L))

/-- The canonical general fundamental class is a Tate fundamental class: after restriction to
every finite subgroup, it generates the entire degree-two Tate cohomology group. -/
theorem fundamentalClassGeneral_isTateFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    IsTateFundamentalClass (galUnits k L)
      (fundamentalClassGeneral (k := k) (L := L) p) := by
  exact IsTateFundamentalClass.of_restrictionOrder_of_card_le
    (galUnits k L) (fundamentalClassGeneral (k := k) (L := L) p)
    (fun H => tateTwoUnitsRestrictFinite p H)
    (fun H => tateTwoUnitsRestrictCardLe p H)
    (fundamentalClassGeneral_restrictionOrder (k := k) (L := L) p)

/-- The Tate--Nakayama dimension shift attached to the canonical general local fundamental class
is bijective. -/
theorem fundamentalClassGeneral_nakayamaDimensionShift_bijective
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Function.Bijective
      (nakayamaDimensionShift (galUnits k L)
        (fundamentalClassGeneral (k := k) (L := L) p)) := by
  exact nakayamaDimensionShift_galUnits_bijective_of_restrictionOrder_auto p
    (fundamentalClassGeneral (k := k) (L := L) p)
    (fundamentalClassGeneral_restrictionOrder (k := k) (L := L) p)

/-- The concrete general local Tate--Nakayama isomorphism attached to the canonical descended
fundamental class, without using a separately normalized invariant isomorphism. -/
noncomputable def tateNakayamaLocalGeneralIso
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
      tateCohomology (galUnits k L) 0 := by
  let f := nakayamaDimensionShift (galUnits k L)
    (fundamentalClassGeneral (k := k) (L := L) p)
  have hf : Function.Bijective f :=
    fundamentalClassGeneral_nakayamaDimensionShift_bijective
      (k := k) (L := L) p
  letI : Mono f := (ModuleCat.mono_iff_injective f).2 hf.1
  letI : Epi f := (ModuleCat.epi_iff_surjective f).2 hf.2
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- The forward map of the concrete general Tate--Nakayama isomorphism is the canonical
dimension-shifting morphism attached to the descended fundamental class. -/
@[simp] theorem tateNakayamaLocalGeneralIso_hom
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    (tateNakayamaLocalGeneralIso (k := k) (L := L) p).hom =
      nakayamaDimensionShift (galUnits k L)
        (fundamentalClassGeneral (k := k) (L := L) p) := rfl

/-- The general local Tate--Nakayama isomorphism obtained from the canonical descended
fundamental class, retained as a compatibility existence wrapper. -/
theorem tateNakayama_local_general
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Nonempty
      (tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
        tateCohomology (galUnits k L) 0) :=
  ⟨tateNakayamaLocalGeneralIso (k := k) (L := L) p⟩

/-! ## Restriction order over an arbitrary integer coefficient ring -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

variable (k L) in
/-- **Every subgroup restriction of the general fundamental class over an integer coefficient
ring has additive order equal to the subgroup cardinality.**  This is
`fundamentalClassGeneral_of_localField_restrictionOrder` for a base field in any universe. -/
theorem fundamentalClassGeneralOfCoeff_of_localField_restrictionOrder :
    ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf
        (tateRes2 (galUnitsOfCoeff R k L) H
          (fundamentalClassGeneralOfCoeff_of_localField R k L)) =
        Fintype.card H := by
  apply tateRestrictionOrder_of_order_eq_card
    (galUnitsOfCoeff R k L) (fundamentalClassGeneralOfCoeff_of_localField R k L)
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    simpa only [Nat.card_eq_fintype_card] using
      IsGalois.card_aut_eq_finrank k L
  rw [hcard]
  exact fundamentalClassGeneralOfCoeff_of_localField_addOrderOf R

/-- **The general fundamental class over an integer coefficient ring is a Tate fundamental
class**: after restriction to every finite subgroup, it generates the entire degree-two Tate
cohomology group.  This is `fundamentalClassGeneral_isTateFundamentalClass` for a base field in
any universe. -/
theorem fundamentalClassGeneralOfCoeff_isTateFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    IsTateFundamentalClass (galUnitsOfCoeff R k L)
      (fundamentalClassGeneralOfCoeff_of_localField R k L) :=
  IsTateFundamentalClass.of_restrictionOrder_of_card_le
    (galUnitsOfCoeff R k L) (fundamentalClassGeneralOfCoeff_of_localField R k L)
    (fun H => tateTwoUnitsRestrictFiniteOfCoeff R p H)
    (fun H => tateTwoUnitsRestrictCardLeOfCoeff R p H)
    (fundamentalClassGeneralOfCoeff_of_localField_restrictionOrder R k L)

/-- **The Tate--Nakayama dimension shift attached to the general local fundamental class over an
integer coefficient ring is bijective.**  This is
`fundamentalClassGeneral_nakayamaDimensionShift_bijective` for a base field in any universe. -/
theorem fundamentalClassGeneralOfCoeff_nakayamaDimensionShift_bijective
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Function.Bijective
      (nakayamaDimensionShift (galUnitsOfCoeff R k L)
        (fundamentalClassGeneralOfCoeff_of_localField R k L)) :=
  nakayamaDimensionShift_galUnitsOfCoeff_bijective_of_restrictionOrder_auto R p
    (fundamentalClassGeneralOfCoeff_of_localField R k L)
    (fundamentalClassGeneralOfCoeff_of_localField_restrictionOrder R k L)

variable (k L) in
/-- **The concrete general local Tate--Nakayama isomorphism over an integer coefficient ring**,
attached to the canonical descended fundamental class.  This is `tateNakayamaLocalGeneralIso` for
a base field in any universe. -/
noncomputable def tateNakayamaLocalGeneralIsoOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    tateCohomology (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} R)) (-2) ≅
      tateCohomology (galUnitsOfCoeff R k L) 0 := by
  let f := nakayamaDimensionShift (galUnitsOfCoeff R k L)
    (fundamentalClassGeneralOfCoeff_of_localField R k L)
  have hf : Function.Bijective f :=
    fundamentalClassGeneralOfCoeff_nakayamaDimensionShift_bijective R p
  letI : Mono f := (ModuleCat.mono_iff_injective f).2 hf.1
  letI : Epi f := (ModuleCat.epi_iff_surjective f).2 hf.2
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

variable (k L) in
/-- The forward map of the concrete general Tate--Nakayama isomorphism over an integer coefficient
ring is the canonical dimension-shifting morphism attached to the descended fundamental class. -/
@[simp] theorem tateNakayamaLocalGeneralIsoOfCoeff_hom
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    (tateNakayamaLocalGeneralIsoOfCoeff R k L p).hom =
      nakayamaDimensionShift (galUnitsOfCoeff R k L)
        (fundamentalClassGeneralOfCoeff_of_localField R k L) := rfl

variable (k L) in
/-- The general local Tate--Nakayama isomorphism over an integer coefficient ring, retained as an
existence wrapper.  This is `tateNakayama_local_general` for a base field in any universe. -/
theorem tateNakayama_local_generalOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Nonempty
      (tateCohomology (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} R)) (-2) ≅
        tateCohomology (galUnitsOfCoeff R k L) 0) :=
  ⟨tateNakayamaLocalGeneralIsoOfCoeff R k L p⟩

end OfCoeff

end LocalFieldBasics
