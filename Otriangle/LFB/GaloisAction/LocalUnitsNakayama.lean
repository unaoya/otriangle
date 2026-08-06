import Otriangle.LFB.GaloisAction.UnitsHerbrand
import Otriangle.LFB.GaloisAction.UnitsHerbrandOfCoeffDeep
import Otriangle.LFB.GaloisAction.FiniteLocalGaloisSolvable
import Otriangle.LFB.Tate.Nakayama
import Otriangle.LFB.Tate.RestrictedOrder

/-!
# Automatic local-field inputs for the local-unit Tate--Nakayama criterion

For a subgroup of the Galois group of a finite p-adic extension, this file transports Hilbert 90,
as well as the finiteness and cardinality bound for degree-two Tate cohomology, from the
corresponding fixed-field extension.  Together these facts turn exact subgroupwise orders of a
class into all the inputs needed by the Tate--Nakayama dimension shift.
-/

open CategoryTheory Rep
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

section Hilbert90Restriction

variable {k L : Type}
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- First Tate cohomology of field units vanishes after restriction to every finite subgroup of the
ambient algebra automorphism group. -/
theorem tateOneUnitsRestrictIsZero
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    IsZero (tateCohomology (Rep.res H.subtype (galUnits k L)) 1) := by
  let K := IntermediateField.fixedField H
  let eH :
      tateCohomology (Rep.res H.subtype (galUnits k L)) 1 ≅
        tateCohomology (Rep.ofAlgebraAutOnUnits K L) 1 :=
    (TateCohomology.isoGroupCohomology
        (R := ℤ) (G := H) 1).app (Rep.res H.subtype (galUnits k L)) ≪≫
      groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
        (LinearEquiv.refl ℤ (Additive Lˣ)) (by intro g; rfl) 1 ≪≫
      ((TateCohomology.isoGroupCohomology
        (R := ℤ) (G := L ≃ₐ[K] L) 1).app
          (Rep.ofAlgebraAutOnUnits K L)).symm
  exact (tate_one_units_isZero (k := K) (L := L)).of_iso eH

end Hilbert90Restriction

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Simultaneous finiteness and subgroup-cardinality bound after restriction to a subgroup of the
Galois group. -/
private theorem tateTwoUnitsRestrictFiniteAndCardLe
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) ∧
      Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) ≤
        Fintype.card H := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  let algPK : Algebra ℚ_[p] K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  letI : Algebra ℚ_[p] K := algPK
  have coe_algPK (x : ℚ_[p]) :
      ((algebraMap ℚ_[p] K x : K) : L) = algebraMap ℚ_[p] L x := by
    rw [Algebra.algebraMap_eq_smul_one]
    change x • (1 : L) = algebraMap ℚ_[p] L x
    rw [Algebra.smul_def, mul_one]
  letI : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun x => by
    exact (coe_algPK x).symm
  have hKLfinite := tate_two_units_finite (k := K) (L := L) p
  have hKLcard := tate_two_units_card_le (k := K) (L := L) p
  let eH := tateTwo_subgroup_fixedField_iso (k := k) (L := L) H
  letI : Finite ↥(tateCohomology (galUnits K L) 2) := hKLfinite
  have hfinite : Finite ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) :=
    Finite.of_injective eH.hom
      ((ModuleCat.mono_iff_injective eH.hom).mp inferInstance)
  have hcard : Fintype.card H = Module.finrank K L := by
    calc
      Fintype.card H = Nat.card H := Nat.card_eq_fintype_card.symm
      _ = Nat.card (L ≃ₐ[K] L) :=
        Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  refine ⟨hfinite, ?_⟩
  rw [Nat.card_congr eH.toLinearEquiv.toEquiv, hcard]
  exact hKLcard

/-- Degree-two Tate cohomology of field units restricted to a subgroup is finite. -/
theorem tateTwoUnitsRestrictFinite
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) :=
  (tateTwoUnitsRestrictFiniteAndCardLe p H).1

/-- The cardinality of degree-two Tate cohomology of field units restricted to a subgroup is at
most the cardinality of that subgroup. -/
theorem tateTwoUnitsRestrictCardLe
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) ≤
      Fintype.card H :=
  (tateTwoUnitsRestrictFiniteAndCardLe p H).2

/-- A degree-two Tate class of field units whose ambient additive order is the extension degree
has exact additive order `|H|` after restriction to every subgroup.

Proved by combining:
- `restrictionOrder_of_order_eq_card`;
- `tateTwoUnitsRestrictFinite` and `tateTwoUnitsRestrictCardLe`;
- `IsGalois.card_aut_eq_finrank`, identifying the ambient Galois-group cardinality with the
  extension degree. -/
theorem tateTwoUnits_restrictionOrder_of_order_eq_finrank
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnits k L) 2))
    (hord : addOrderOf u = Module.finrank k L) :
    ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnits k L) H u) = Fintype.card H := by
  apply restrictionOrder_of_order_eq_card (galUnits k L) u
      (fun H => tateTwoUnitsRestrictFinite p H)
      (fun H => tateTwoUnitsRestrictCardLe p H)
  calc
    addOrderOf u = Module.finrank k L := hord
    _ = Nat.card (L ≃ₐ[k] L) := (IsGalois.card_aut_eq_finrank k L).symm
    _ = Fintype.card (L ≃ₐ[k] L) := Nat.card_eq_fintype_card

/-- For the representation on field units, exact subgroupwise orders imply bijectivity of the
Tate--Nakayama dimension shift once subgroupwise first cohomology vanishes.  Finiteness and the
degree-two cardinality bounds are supplied by the local-field estimates above. -/
theorem nakayamaDimensionShift_galUnits_bijective_of_restrictionOrder
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnits k L) 2))
    (h1 : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype (galUnits k L)) 1))
    (hord : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnits k L) H u) = Fintype.card H) :
    Function.Bijective (nakayamaDimensionShift (galUnits k L) u) := by
  letI : CharP 𝓀[L] p := residueCharP p
  letI : IsSolvable (L ≃ₐ[k] L) := finitePadicLocalGalois_isSolvable p
  exact nakayamaDimensionShift_bijective_of_restrictionOrder_of_card_le
    (galUnits k L) u h1
      (fun H => tateTwoUnitsRestrictFinite p H)
      (fun H => tateTwoUnitsRestrictCardLe p H) hord

/-- For the representation on field units, exact subgroupwise orders alone imply bijectivity of
the Tate--Nakayama dimension shift.  Hilbert 90 and the degree-two size bounds are supplied
automatically by the corresponding fixed-field extensions. -/
theorem nakayamaDimensionShift_galUnits_bijective_of_restrictionOrder_auto
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnits k L) 2))
    (hord : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnits k L) H u) = Fintype.card H) :
    Function.Bijective (nakayamaDimensionShift (galUnits k L) u) :=
  nakayamaDimensionShift_galUnits_bijective_of_restrictionOrder p u
    (fun H => tateOneUnitsRestrictIsZero H) hord

/-! ## The local-unit Tate--Nakayama inputs over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier into a single universe, so
the statements above pin the base field to `Type 0`.  The companions below carry the same inputs
over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

section Hilbert90RestrictionOfCoeff

variable {k L : Type u}
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- **First Tate cohomology of field units vanishes after restriction to every finite subgroup**,
over an arbitrary integer coefficient ring.  This is `tateOneUnitsRestrictIsZero` for a base field
in any universe; the coefficient-free Tate Hilbert 90 supplies the vanishing directly. -/
theorem tateOneUnitsRestrictIsZeroOfCoeff
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    IsZero (tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 1) := by
  let K := IntermediateField.fixedField H
  let eH :
      tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 1 ≅
        tateCohomology (galUnitsOfCoeff R K L) 1 :=
    (TateCohomology.isoGroupCohomology
        (R := R) (G := H) 1).app (Rep.res H.subtype (galUnitsOfCoeff R k L)) ≪≫
      groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
        (LinearEquiv.refl R (Additive Lˣ)) (by intro g; rfl) 1 ≪≫
      ((TateCohomology.isoGroupCohomology
        (R := R) (G := L ≃ₐ[K] L) 1).app (galUnitsOfCoeff R K L)).symm
  exact (tate_one_units_isZero_of_addEquiv (galUnitsOfCoeff R K L)
    (AddEquiv.refl (Additive Lˣ)) (fun _ _ => rfl)).of_iso eH

end Hilbert90RestrictionOfCoeff

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Simultaneous finiteness and subgroup-cardinality bound after restriction to a subgroup of the
Galois group, over an arbitrary integer coefficient ring. -/
private theorem tateTwoUnitsRestrictFiniteAndCardLeOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) ∧
      Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) ≤
        Fintype.card H := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  let algPK : Algebra ℚ_[p] K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  letI : Algebra ℚ_[p] K := algPK
  have coe_algPK (x : ℚ_[p]) :
      ((algebraMap ℚ_[p] K x : K) : L) = algebraMap ℚ_[p] L x := by
    rw [Algebra.algebraMap_eq_smul_one]
    change x • (1 : L) = algebraMap ℚ_[p] L x
    rw [Algebra.smul_def, mul_one]
  letI : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun x => by
    exact (coe_algPK x).symm
  have hKLfinite := tate_two_unitsOfCoeff_finite R (k := K) (L := L) p
  have hKLcard := tate_two_unitsOfCoeff_card_le R (k := K) (L := L) p
  let eH := tateTwo_subgroup_fixedField_isoOfCoeff R (k := k) (L := L) H
  letI : Finite ↥(tateCohomology (galUnitsOfCoeff R K L) 2) := hKLfinite
  have hfinite : Finite ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) :=
    Finite.of_injective eH.hom
      ((ModuleCat.mono_iff_injective eH.hom).mp inferInstance)
  have hcard : Fintype.card H = Module.finrank K L := by
    calc
      Fintype.card H = Nat.card H := Nat.card_eq_fintype_card.symm
      _ = Nat.card (L ≃ₐ[K] L) :=
        Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  refine ⟨hfinite, ?_⟩
  rw [Nat.card_congr eH.toLinearEquiv.toEquiv, hcard]
  exact hKLcard

/-- **Degree-two Tate cohomology of field units restricted to a subgroup is finite**, over an
arbitrary integer coefficient ring. -/
theorem tateTwoUnitsRestrictFiniteOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) :=
  (tateTwoUnitsRestrictFiniteAndCardLeOfCoeff R p H).1

/-- **The cardinality of degree-two Tate cohomology of field units restricted to a subgroup is at
most the cardinality of that subgroup**, over an arbitrary integer coefficient ring. -/
theorem tateTwoUnitsRestrictCardLeOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) ≤
      Fintype.card H :=
  (tateTwoUnitsRestrictFiniteAndCardLeOfCoeff R p H).2

/-- A degree-two Tate class of field units whose ambient additive order is the extension degree has
exact additive order `|H|` after restriction to every subgroup, over an arbitrary integer
coefficient ring. -/
theorem tateTwoUnitsOfCoeff_restrictionOrder_of_order_eq_finrank
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnitsOfCoeff R k L) 2))
    (hord : addOrderOf u = Module.finrank k L) :
    ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnitsOfCoeff R k L) H u) = Fintype.card H := by
  apply restrictionOrder_of_order_eq_card (galUnitsOfCoeff R k L) u
      (fun H => tateTwoUnitsRestrictFiniteOfCoeff R p H)
      (fun H => tateTwoUnitsRestrictCardLeOfCoeff R p H)
  calc
    addOrderOf u = Module.finrank k L := hord
    _ = Nat.card (L ≃ₐ[k] L) := (IsGalois.card_aut_eq_finrank k L).symm
    _ = Fintype.card (L ≃ₐ[k] L) := Nat.card_eq_fintype_card

/-- **For the representation on field units over an arbitrary integer coefficient ring, exact
subgroupwise orders imply bijectivity of the Tate--Nakayama dimension shift** once subgroupwise
first cohomology vanishes. -/
theorem nakayamaDimensionShift_galUnitsOfCoeff_bijective_of_restrictionOrder
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnitsOfCoeff R k L) 2))
    (h1 : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 1))
    (hord : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnitsOfCoeff R k L) H u) = Fintype.card H) :
    Function.Bijective (nakayamaDimensionShift (galUnitsOfCoeff R k L) u) := by
  letI : CharP 𝓀[L] p := residueCharP p
  letI : IsSolvable (L ≃ₐ[k] L) := finitePadicLocalGalois_isSolvable p
  exact nakayamaDimensionShift_bijective_of_restrictionOrder_of_card_le
    (galUnitsOfCoeff R k L) u h1
      (fun H => tateTwoUnitsRestrictFiniteOfCoeff R p H)
      (fun H => tateTwoUnitsRestrictCardLeOfCoeff R p H) hord

/-- **For the representation on field units over an arbitrary integer coefficient ring, exact
subgroupwise orders alone imply bijectivity of the Tate--Nakayama dimension shift.** -/
theorem nakayamaDimensionShift_galUnitsOfCoeff_bijective_of_restrictionOrder_auto
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (u : ↥(tateCohomology (galUnitsOfCoeff R k L) 2))
    (hord : ∀ (H : Subgroup (L ≃ₐ[k] L)) [Fintype H],
      addOrderOf (tateRes2 (galUnitsOfCoeff R k L) H u) = Fintype.card H) :
    Function.Bijective (nakayamaDimensionShift (galUnitsOfCoeff R k L) u) :=
  nakayamaDimensionShift_galUnitsOfCoeff_bijective_of_restrictionOrder R p u
    (fun H => tateOneUnitsRestrictIsZeroOfCoeff R H) hord

end OfCoeff

end LocalFieldBasics
