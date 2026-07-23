import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.GaloisAction.GaloisDeepUnits

/-!
# Finite Artin naturality endpoints

This module provides the canonical transition between field-norm quotients in a finite tower,
its degree-zero Tate-cohomology coordinate, and the bridge between embedding-based and literal
scalar-tower restriction maps on Galois groups.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

section DeflationEndpoints

variable {K E M : Type} [Field K] [Field E] [Field M]
  [Algebra K E] [FiniteDimensional K E]
  [Algebra K M] [FiniteDimensional K M]
  [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]

/-- The canonical map from the top norm quotient to the intermediate norm quotient in a finite
field tower. -/
noncomputable def normQuotientTransition :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range) →*
      (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) :=
  QuotientGroup.lift
    (fieldNormUnits (k := K) (L := M)).range
    (QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range)
    (by
      intro x hx
      change (QuotientGroup.mk'
        (fieldNormUnits (k := K) (L := E)).range) x = 1
      exact (QuotientGroup.eq_one_iff
        (N := (fieldNormUnits (k := K) (L := E)).range) x).2
          (fieldNorm_range_mono hx))

/-- The norm-quotient transition sends the class of a base-field unit to the same unit's class
modulo the intermediate norm subgroup. -/
@[simp] theorem normQuotientTransition_mk (x : Kˣ) :
    normQuotientTransition (K := K) (E := E) (M := M)
        ((QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := M)).range) x) =
      (QuotientGroup.mk'
        (fieldNormUnits (k := K) (L := E)).range) x := by
  rfl

/-- The integral-linear map underlying the canonical transition of norm quotients. -/
noncomputable def normQuotientTransitionModule :
    ModuleCat.of ℤ
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range)) ⟶
      ModuleCat.of ℤ
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range)) := by
  let q := normQuotientTransition (K := K) (E := E) (M := M)
  exact ModuleCat.ofHom {
    toFun := fun x => Additive.ofMul (q x.toMul)
    map_add' := by
      intro x y
      change Additive.ofMul (q (x.toMul * y.toMul)) =
        Additive.ofMul (q x.toMul * q y.toMul)
      rw [map_mul]
    map_smul' := by
      intro n x
      change Additive.ofMul (q (x.toMul ^ n)) =
        Additive.ofMul ((q x.toMul) ^ n)
      rw [map_zpow] }

/-- Degree-zero Tate deflation in a finite Galois tower, defined in norm-quotient coordinates. -/
noncomputable def tateZeroUnitsDeflation
    [IsGalois K E] [IsGalois K M] :
    tateCohomology (galUnits K M) 0 ⟶
      tateCohomology (galUnits K E) 0 :=
  (tate_zero_units_iso_normQuotient (k := K) (L := M)).hom ≫
    normQuotientTransitionModule (K := K) (E := E) (M := M) ≫
    (tate_zero_units_iso_normQuotient (k := K) (L := E)).inv

/-- In norm-quotient coordinates, degree-zero Tate deflation is exactly the canonical quotient
transition. -/
@[simp] theorem tateZeroUnitsDeflation_normQuotient
    [IsGalois K E] [IsGalois K M]
    (x : tateCohomology (galUnits K M) 0) :
    (tate_zero_units_iso_normQuotient (k := K) (L := E)).hom
        (tateZeroUnitsDeflation (K := K) (E := E) (M := M) x) =
      normQuotientTransitionModule (K := K) (E := E) (M := M)
        ((tate_zero_units_iso_normQuotient (k := K) (L := M)).hom x) := by
  let eM := tate_zero_units_iso_normQuotient (k := K) (L := M)
  let eE := tate_zero_units_iso_normQuotient (k := K) (L := E)
  change eE.hom (eE.inv
    (normQuotientTransitionModule (K := K) (E := E) (M := M)
      (eM.hom x))) = _
  exact eE.inv_hom_id_apply _

end DeflationEndpoints

section TowerRestriction

variable {K E M : Type} [Field K] [Field E] [Field M]
  [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
  [Algebra K M]
  [Algebra E M] [IsScalarTower K E M]

/-- For a literal scalar tower, the embedding-based tower automorphism map is ordinary Galois
restriction to the middle field. -/
theorem towerAutHom_scalarTower_eq_restrictNormalHom :
    towerAutHom (IsScalarTower.toAlgHom K E M) =
      AlgEquiv.restrictNormalHom E := by
  let i := IsScalarTower.toAlgHom K E M
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E M).injective
  simp [towerAutHom]
  apply (algebraMap E M).injective
  let y : i.fieldRange :=
    (AlgEquiv.restrictNormalHom i.fieldRange σ) (i.equivFieldRange x)
  calc
    algebraMap E M (i.equivFieldRange.symm y) = (y : M) := by
      change ((i.equivFieldRange (i.equivFieldRange.symm y) : i.fieldRange) : M) =
        (y : M)
      exact congrArg (fun z : i.fieldRange => (z : M))
        (i.equivFieldRange.apply_symm_apply y)
    _ = σ (i.equivFieldRange x : M) := by
      exact AlgEquiv.restrictNormalHom_apply i.fieldRange σ
        (i.equivFieldRange x)
    _ = σ (algebraMap E M x) := by rfl
    _ = algebraMap E M ((AlgEquiv.restrictNormalHom E σ) x) := by
      exact (AlgEquiv.restrictNormal_commutes σ E x).symm

end TowerRestriction

end LocalFieldBasics
