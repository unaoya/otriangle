import Otriangle.LFB.GaloisAction.FundamentalClassNakayama
import Otriangle.LFB.GaloisAction.GaloisDeepUnits

/-!
# Finite-layer local Artin homomorphisms

This module constructs the Artin homomorphism of a finite abelian extension of p-adic local
fields from the canonical descended fundamental class.  The construction factors through the
field-norm quotient, identifies that quotient additively with the Galois group by the concrete
Tate--Nakayama isomorphism, and records the factorization and kernel as public APIs.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsAbelianGalois K E]

/-- The additive equivalence from the field-norm quotient to the finite abelian Galois group,
obtained by composing degree-zero Tate cohomology, the concrete Tate--Nakayama isomorphism,
and the degree-minus-two description of the abelianization. -/
noncomputable def finiteArtinQuotientAddEquiv
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) ≃+
      Additive (E ≃ₐ[K] E) := by
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  let eQ0 :
      Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) ≃+
        ↑(tateCohomology (galUnits K E) 0) :=
    (tate_zero_units_iso_normQuotient
      (k := K) (L := E)).symm.toLinearEquiv.toAddEquiv
  let eNak :
      ↑(tateCohomology (galUnits K E) 0) ≃+
        ↑(tateCohomology
          (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2)) :=
    (tateNakayamaLocalGeneralIso
      (k := K) (L := E) p).symm.toLinearEquiv.toAddEquiv
  let eAb :
      ↑(tateCohomology
        (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2)) ≃+
        Additive (Abelianization (E ≃ₐ[K] E)) :=
    tateMinusTwoTrivialIsoAbelianization
  let eComm :
      Additive (Abelianization (E ≃ₐ[K] E)) ≃+
        Additive (E ≃ₐ[K] E) :=
    MulEquiv.toAdditive (Abelianization.equivOfComm.symm)
  exact eQ0.trans (eNak.trans (eAb.trans eComm))

/-- The multiplicative homomorphism underlying the additive finite-Artin quotient equivalence. -/
noncomputable def finiteArtinQuotientHom
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) →*
      (E ≃ₐ[K] E) := by
  let e := finiteArtinQuotientAddEquiv (K := K) (E := E) p
  exact {
    toFun x := (e (Additive.ofMul x)).toMul
    map_one' := by
      change (e 0).toMul = 1
      rw [map_zero]
      rfl
    map_mul' x y := by
      change (e (Additive.ofMul x + Additive.ofMul y)).toMul =
        (e (Additive.ofMul x)).toMul * (e (Additive.ofMul y)).toMul
      rw [map_add]
      rfl }

/-- The finite-layer local Artin homomorphism, obtained by quotienting by the field-norm subgroup
and applying the concrete Tate--Nakayama coordinate on the quotient. -/
noncomputable def finiteArtinHom
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Kˣ →* (E ≃ₐ[K] E) :=
  (finiteArtinQuotientHom (K := K) (E := E) p).comp
    (QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range)

/-- The finite Artin homomorphism factors through the field-norm quotient by construction. -/
theorem finiteArtinHom_eq_quotient_comp
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    finiteArtinHom (K := K) (E := E) p =
      (finiteArtinQuotientHom (K := K) (E := E) p).comp
        (QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range) := rfl

/-- Evaluation of the finite Artin homomorphism on a base-field unit through its norm-quotient
class and the additive Tate--Nakayama coordinate. -/
@[simp] theorem finiteArtinHom_apply
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (x : Kˣ) :
    finiteArtinHom (K := K) (E := E) p x =
      (finiteArtinQuotientAddEquiv (K := K) (E := E) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := K) (L := E)).range) x))).toMul := rfl

/-- The kernel of the finite Artin homomorphism is exactly the image of the field norm. -/
theorem finiteArtinHom_ker
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    (finiteArtinHom (K := K) (E := E) p).ker =
      (fieldNormUnits (k := K) (L := E)).range := by
  ext x
  let e := finiteArtinQuotientAddEquiv (K := K) (E := E) p
  change
    (e (Additive.ofMul ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x))).toMul = 1 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  change
    e (Additive.ofMul ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x)) = 0 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  have he0 : e
      (0 : Additive
        (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range)) = 0 := by
    simp
  rw [← he0, e.injective.eq_iff]
  change
    ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x) = 1 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  exact QuotientGroup.eq_one_iff x

/-! ## The finite Artin homomorphism over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier into a single universe, so
the construction above pins the base field to `Type 0`.  The companions below run the same
construction over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K E : Type u} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsAbelianGalois K E]

/-- **The additive equivalence from the field-norm quotient to the finite abelian Galois group**,
over an arbitrary integer coefficient ring.  This is `finiteArtinQuotientAddEquiv` for a base
field in any universe. -/
noncomputable def finiteArtinQuotientAddEquivOfCoeff
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) ≃+
      Additive (E ≃ₐ[K] E) := by
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  let eQ0 :
      Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) ≃+
        ↑(tateCohomology (galUnitsOfCoeff R K E) 0) :=
    (tate_zero_units_iso_normQuotientOfCoeff R
      (k := K) (L := E)).symm.toLinearEquiv.toAddEquiv
  let eNak :
      ↑(tateCohomology (galUnitsOfCoeff R K E) 0) ≃+
        ↑(tateCohomology
          (Rep.trivial R (E ≃ₐ[K] E) (ULift.{u} R)) (-2)) :=
    (tateNakayamaLocalGeneralIsoOfCoeff R K E p).symm.toLinearEquiv.toAddEquiv
  let eAb :
      ↑(tateCohomology
        (Rep.trivial R (E ≃ₐ[K] E) (ULift.{u} R)) (-2)) ≃+
        Additive (Abelianization (E ≃ₐ[K] E)) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral
  let eComm :
      Additive (Abelianization (E ≃ₐ[K] E)) ≃+
        Additive (E ≃ₐ[K] E) :=
    MulEquiv.toAdditive (Abelianization.equivOfComm.symm)
  exact eQ0.trans (eNak.trans (eAb.trans eComm))

/-- The multiplicative homomorphism underlying the additive finite-Artin quotient equivalence,
over an arbitrary integer coefficient ring. -/
noncomputable def finiteArtinQuotientHomOfCoeff
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) →*
      (E ≃ₐ[K] E) := by
  let e := finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
  exact {
    toFun x := (e (Additive.ofMul x)).toMul
    map_one' := by
      change (e 0).toMul = 1
      rw [map_zero]
      rfl
    map_mul' x y := by
      change (e (Additive.ofMul x + Additive.ofMul y)).toMul =
        (e (Additive.ofMul x)).toMul * (e (Additive.ofMul y)).toMul
      rw [map_add]
      rfl }

/-- **The finite-layer local Artin homomorphism over an arbitrary integer coefficient ring.**
This is `finiteArtinHom` for a base field in any universe. -/
noncomputable def finiteArtinHomOfCoeff
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Kˣ →* (E ≃ₐ[K] E) :=
  (finiteArtinQuotientHomOfCoeff R (K := K) (E := E) p).comp
    (QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range)

/-- The finite Artin homomorphism over an integer coefficient ring factors through the field-norm
quotient by construction. -/
theorem finiteArtinHomOfCoeff_eq_quotient_comp
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    finiteArtinHomOfCoeff R (K := K) (E := E) p =
      (finiteArtinQuotientHomOfCoeff R (K := K) (E := E) p).comp
        (QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range) := rfl

/-- Evaluation of the finite Artin homomorphism over an integer coefficient ring on a base-field
unit through its norm-quotient class and the additive Tate--Nakayama coordinate. -/
@[simp] theorem finiteArtinHomOfCoeff_apply
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (x : Kˣ) :
    finiteArtinHomOfCoeff R (K := K) (E := E) p x =
      (finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := K) (L := E)).range) x))).toMul := rfl

/-- **The kernel of the finite Artin homomorphism over an integer coefficient ring is exactly the
image of the field norm.** -/
theorem finiteArtinHomOfCoeff_ker
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    (finiteArtinHomOfCoeff R (K := K) (E := E) p).ker =
      (fieldNormUnits (k := K) (L := E)).range := by
  ext x
  let e := finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
  change
    (e (Additive.ofMul ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x))).toMul = 1 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  change
    e (Additive.ofMul ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x)) = 0 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  have he0 : e
      (0 : Additive
        (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range)) = 0 := by
    simp [e]
  rw [← he0, e.injective.eq_iff]
  change
    ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := E)).range) x) = 1 ↔
      x ∈ (fieldNormUnits (k := K) (L := E)).range
  exact QuotientGroup.eq_one_iff x

end OfCoeff

/-- **有限アーベル層の norm 剰余同型（乗法形・局所類体論の有限層主定理）**:
`Kˣ ⧸ N_{E/K}(Eˣ) ≃* Gal(E/K)`。加法的 Tate–Nakayama 座標
`finiteArtinQuotientAddEquiv` の乗法的再包装であり、底の写像は
`finiteArtinQuotientHom`（したがって剰余類 `⟦x⟧` の像は `finiteArtinHom x`）。 -/
noncomputable def finiteArtinQuotientMulEquiv
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) ≃* (E ≃ₐ[K] E) :=
  { finiteArtinQuotientHom (K := K) (E := E) p with
    invFun := fun σ =>
      ((finiteArtinQuotientAddEquiv (K := K) (E := E) p).symm
        (Additive.ofMul σ)).toMul
    left_inv := fun x =>
      congrArg Additive.toMul
        ((finiteArtinQuotientAddEquiv (K := K) (E := E) p).symm_apply_apply
          (Additive.ofMul x))
    right_inv := fun σ =>
      congrArg Additive.toMul
        ((finiteArtinQuotientAddEquiv (K := K) (E := E) p).apply_symm_apply
          (Additive.ofMul σ)) }

/-- 乗法的 norm 剰余同型の底写像は `finiteArtinQuotientHom`。 -/
theorem finiteArtinQuotientMulEquiv_coe
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    ⇑(finiteArtinQuotientMulEquiv (K := K) (E := E) p) =
      ⇑(finiteArtinQuotientHom (K := K) (E := E) p) := rfl

/-- 剰余類の像は有限 Artin 準同型の値（乗法形の評価式）。 -/
@[simp] theorem finiteArtinQuotientMulEquiv_mk
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (x : Kˣ) :
    finiteArtinQuotientMulEquiv (K := K) (E := E) p
        (QuotientGroup.mk x) =
      finiteArtinHom (K := K) (E := E) p x := rfl
end LocalFieldBasics
