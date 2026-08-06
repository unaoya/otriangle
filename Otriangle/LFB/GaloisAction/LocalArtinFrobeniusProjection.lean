import Otriangle.LFB.GaloisAction.LocalArtinResidueExponent
import Otriangle.LFB.GaloisAction.FrobeniusProjection

/-!
# Ambient Frobenius projection of the local Artin map

The finite residue coordinates and the residue-exponent formula identify the Frobenius projection
of the local Artin map with the arithmetic Frobenius raised to the base-field order.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel IsMulCommutative

noncomputable section

namespace LocalFieldBasics

universe u

/-- The normalized finite residue coordinate sends ambient arithmetic Frobenius to one. -/
private theorem absoluteResidueFiniteCoordinate_frobenius
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Fintype 𝓀[k]]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    absoluteResidueFiniteCoordinate E
        (((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k]))
            (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
              (AlgebraicClosure 𝓀[k]))).val (Opposite.op E)) =
      Multiplicative.ofAdd (1 : ZMod (canonicalResidueDegree E).val) := by
  let Φg := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
    (AlgebraicClosure 𝓀[k])
  change absoluteResidueFiniteCoordinate E
      (((InfiniteGalois.algEquivToLimit 𝓀[k]
        (AlgebraicClosure 𝓀[k])) Φg).val (Opposite.op E)) = _
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  letI : Finite E := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  change finiteResidueGalZMod
      ((AlgEquiv.restrictNormalHom E) Φg) = _
  have hres :
      (AlgEquiv.restrictNormalHom E) Φg =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E := by
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
    rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
    simp only [Fintype.card_eq_nat_card]
    rfl
  rw [hres, finiteResidueGalZMod_frobenius]
  rfl

-- The instance-search limit is raised because synthesizing the `DivisionMonoid` structure on
-- the profinite limit of Galois groups exceeds the default budget on mathlib v4.32.0.
set_option synthInstance.maxHeartbeats 400000 in
/-- The Frobenius projection of the local Artin image of `x` is arithmetic Frobenius raised to
the base-field order of `x`. -/
theorem localArtinMap_frobProj_eq
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]] (x : kˣ) :
    (frobProj (k := k)) ((localArtinMap (k := k) p) x) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
        (AlgebraicClosure 𝓀[k])) ^
          (Multiplicative.toAdd (ordHom k x)) := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    ((localArtinMap (k := k) p) x)
  change topologicalAbelianizationMk σ =
    (localArtinMap (k := k) p) x at hσ
  rw [← hσ, frobProj_mk]
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let e := InfiniteGalois.continuousMulEquivToLimit
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
    (AlgebraicClosure 𝓀[k])
  let m := Multiplicative.toAdd (ordHom k x)
  apply e.injective
  apply ProfiniteGrp.limit_ext
  intro E
  change ((e (absoluteResidueGalHom (k := k) σ)).1 E) =
    ((e (Φ ^ m)).1 E)
  change ((e (e.symm ((limit.isoLimitCone t).hom.hom
    (absoluteResidueGalHomToLimit (k := k) σ)))).1 E) = _
  rw [e.apply_symm_apply]
  change (ConcreteCategory.hom
      ((limit.isoLimitCone t).hom ≫ t.cone.π.app E))
        (absoluteResidueGalHomToLimit (k := k) σ) = _
  rw [limit.isoLimitCone_hom_π]
  apply (absoluteResidueFiniteCoordinate E.unop).injective
  rw [absoluteResidueGalHomToLimit_proj_coordinate]
  rw [residueExponentMap_eq_ord_of_mk_eq_localArtinMap
    p (canonicalResidueDegree E.unop) σ x hσ]
  have he : e (Φ ^ m) =
      (InfiniteGalois.algEquivToLimit 𝓀[k]
        (AlgebraicClosure 𝓀[k])) (Φ ^ m) := rfl
  rw [he]
  have halgpow :
      ((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k])) (Φ ^ m)).val E =
        (((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k])) Φ).val E) ^ m := by
    rw [map_zpow]
    rfl
  rw [halgpow, map_zpow]
  rw [absoluteResidueFiniteCoordinate_frobenius]
  apply Multiplicative.toAdd.injective
  simp [m]

/-! ## The Frobenius projection over an arbitrary integer coefficient ring

The formula above pins the base field to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

set_option synthInstance.maxHeartbeats 400000 in
-- The instance-search limit is raised because synthesizing the `DivisionMonoid` structure on
-- the profinite limit of Galois groups exceeds the default budget on mathlib v4.32.0.
/-- **The Frobenius projection of the local Artin image of `x` over an arbitrary integer
coefficient ring is arithmetic Frobenius raised to the base-field order of `x`.**  This is
`localArtinMap_frobProj_eq` for a base field in any universe. -/
theorem localArtinMapOfCoeff_frobProj_eq
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]] (x : kˣ) :
    (frobProj (k := k)) ((localArtinMapOfCoeff R (k := k) p) x) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
        (AlgebraicClosure 𝓀[k])) ^
          (Multiplicative.toAdd (ordHom k x)) := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    ((localArtinMapOfCoeff R (k := k) p) x)
  change topologicalAbelianizationMk σ =
    (localArtinMapOfCoeff R (k := k) p) x at hσ
  rw [← hσ, frobProj_mk]
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let e := InfiniteGalois.continuousMulEquivToLimit
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
    (AlgebraicClosure 𝓀[k])
  let m := Multiplicative.toAdd (ordHom k x)
  apply e.injective
  apply ProfiniteGrp.limit_ext
  intro E
  change ((e (absoluteResidueGalHom (k := k) σ)).1 E) =
    ((e (Φ ^ m)).1 E)
  change ((e (e.symm ((limit.isoLimitCone t).hom.hom
    (absoluteResidueGalHomToLimit (k := k) σ)))).1 E) = _
  rw [e.apply_symm_apply]
  change (ConcreteCategory.hom
      ((limit.isoLimitCone t).hom ≫ t.cone.π.app E))
        (absoluteResidueGalHomToLimit (k := k) σ) = _
  rw [limit.isoLimitCone_hom_π]
  apply (absoluteResidueFiniteCoordinate E.unop).injective
  rw [absoluteResidueGalHomToLimit_proj_coordinate]
  rw [residueExponentMap_eq_ord_of_mk_eq_localArtinMapOfCoeff
    R p (canonicalResidueDegree E.unop) σ x hσ]
  have he : e (Φ ^ m) =
      (InfiniteGalois.algEquivToLimit 𝓀[k]
        (AlgebraicClosure 𝓀[k])) (Φ ^ m) := rfl
  rw [he]
  have halgpow :
      ((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k])) (Φ ^ m)).val E =
        (((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k])) Φ).val E) ^ m := by
    rw [map_zpow]
    rfl
  rw [halgpow, map_zpow]
  rw [absoluteResidueFiniteCoordinate_frobenius]
  apply Multiplicative.toAdd.injective
  simp [m]

end OfCoeff

/-- **素元は算術 Frobenius へ**（局所類体論の正規化・看板形）: 付値 1 の元（素元）の
局所 Artin 像は Frobenius 射影で算術 Frobenius そのものになる。
`localArtinMap_frobProj_eq` の特殊化。 -/
theorem localArtinMap_frobProj_uniformizer
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]]
    (π : kˣ) (hπ : ordHom k π = Multiplicative.ofAdd (1 : ℤ)) :
    (frobProj (k := k)) ((localArtinMap (k := k) p) π) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
        (AlgebraicClosure 𝓀[k]) := by
  rw [localArtinMap_frobProj_eq, hπ]
  simp
end LocalFieldBasics
