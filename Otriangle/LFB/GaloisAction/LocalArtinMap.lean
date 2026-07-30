import Otriangle.LFB.GaloisAction.FiniteArtinCone
import Otriangle.LFB.GaloisAction.AbsoluteAbelian

/-!
# The local Artin map from the finite Artin cone

The compatible finite Artin components define a continuous homomorphism into the explicit
profinite limit.  Transporting this map to the chosen categorical limit and then through the
inverse of `absoluteAbelianizationIsoLimit` constructs the local Artin map directly, without a
choice from an existence statement.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The coordinatewise finite Artin homomorphism into the explicit profinite limit. -/
noncomputable def finiteArtinConeRaw
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      ↥(ProfiniteGrp.limit
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let c := finiteArtinCone (k := k) p
  exact
    { toFun := fun x =>
        { val := fun E => c.hom E.unop x
          property := fun {E M} f => by
            exact c.compatible f.unop.le x }
      map_one' := by
        apply Subtype.ext
        funext E
        exact map_one (c.hom E.unop)
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext E
        exact map_mul (c.hom E.unop) x y
      continuous_toFun := by
        apply continuous_induced_rng.mpr (continuous_pi _)
        intro E
        convert! c.continuous E.unop
        exact (DiscreteTopology.eq_bot
          (α := E.unop.1 ≃ₐ[k] E.unop.1)).symm }

/-- Transport the explicit finite Artin homomorphism to the chosen categorical limit. -/
noncomputable def finiteArtinConeLift
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  exact comparison.inv.hom.comp (finiteArtinConeRaw (k := k) p)

/-- Every projection of the categorical limit lift recovers its finite Artin component. -/
theorem finiteArtinConeLift_π
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))
    (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom (finiteArtinConeLift (k := k) p x) =
      (finiteArtinCone (k := k) p).hom E x := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  change (limit.π D (Opposite.op E)).hom
      ((limit.isoLimitCone explicitLimit).inv.hom
        (finiteArtinConeRaw (k := k) p x)) = _
  exact ConcreteCategory.congr_hom
    (limit.isoLimitCone_inv_π explicitLimit (Opposite.op E))
    (finiteArtinConeRaw (k := k) p x)

/-- The local Artin map obtained directly from the compatible finite Artin cone. -/
noncomputable def localArtinMap
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact
    ((absoluteAbelianizationIsoLimit (k := k)).symm :
        ContinuousMonoidHom _ _).comp
      (finiteArtinConeLift (k := k) p)

/-- The absolute comparison sends the local Artin map back to the finite Artin cone lift. -/
theorem absoluteAbelianizationToLimit_comp_localArtinMap
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (absoluteAbelianizationToLimit (k := k)).comp
        (localArtinMap (k := k) p) =
      finiteArtinConeLift (k := k) p := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  apply ContinuousMonoidHom.ext
  intro x
  exact (absoluteAbelianizationIsoLimit
    (k := k)).apply_symm_apply (finiteArtinConeLift (k := k) p x)

/-- The legacy existence statement, now wrapped around the directly constructed local Artin map. -/
theorem artinTower
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Nonempty (ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))) :=
  ⟨localArtinMap (k := k) p⟩

/-! ## The local Artin map over an arbitrary integer coefficient ring

The construction above pins the base field to `Type 0` through the finite Artin cone.  The
companions below run the same assembly over an arbitrary `IsIntegerCoeffRing`, and hence for a
base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The coordinatewise finite Artin homomorphism into the explicit profinite limit, over an
arbitrary integer coefficient ring. -/
noncomputable def finiteArtinConeRawOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      ↥(ProfiniteGrp.limit
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let c := finiteArtinConeOfCoeff R (k := k) p
  exact
    { toFun := fun x =>
        { val := fun E => c.hom E.unop x
          property := fun {E M} f => by
            exact c.compatible f.unop.le x }
      map_one' := by
        apply Subtype.ext
        funext E
        exact map_one (c.hom E.unop)
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext E
        exact map_mul (c.hom E.unop) x y
      continuous_toFun := by
        apply continuous_induced_rng.mpr (continuous_pi _)
        intro E
        convert! c.continuous E.unop
        exact (DiscreteTopology.eq_bot
          (α := E.unop.1 ≃ₐ[k] E.unop.1)).symm }

/-- Transport the explicit finite Artin homomorphism over an arbitrary integer coefficient ring
to the chosen categorical limit. -/
noncomputable def finiteArtinConeLiftOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  exact comparison.inv.hom.comp (finiteArtinConeRawOfCoeff R (k := k) p)

/-- Every projection of the categorical limit lift over an arbitrary integer coefficient ring
recovers its finite Artin component. -/
theorem finiteArtinConeLiftOfCoeff_π
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))
    (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom (finiteArtinConeLiftOfCoeff R (k := k) p x) =
      (finiteArtinConeOfCoeff R (k := k) p).hom E x := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  change (limit.π D (Opposite.op E)).hom
      ((limit.isoLimitCone explicitLimit).inv.hom
        (finiteArtinConeRawOfCoeff R (k := k) p x)) = _
  exact ConcreteCategory.congr_hom
    (limit.isoLimitCone_inv_π explicitLimit (Opposite.op E))
    (finiteArtinConeRawOfCoeff R (k := k) p x)

/-- **The local Artin map over an arbitrary integer coefficient ring**, obtained directly from
the compatible finite Artin cone.  This is `localArtinMap` for a base field in any universe. -/
noncomputable def localArtinMapOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact
    ((absoluteAbelianizationIsoLimit (k := k)).symm :
        ContinuousMonoidHom _ _).comp
      (finiteArtinConeLiftOfCoeff R (k := k) p)

/-- The absolute comparison sends the local Artin map over an arbitrary integer coefficient ring
back to the finite Artin cone lift. -/
theorem absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (absoluteAbelianizationToLimit (k := k)).comp
        (localArtinMapOfCoeff R (k := k) p) =
      finiteArtinConeLiftOfCoeff R (k := k) p := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  apply ContinuousMonoidHom.ext
  intro x
  exact (absoluteAbelianizationIsoLimit
    (k := k)).apply_symm_apply (finiteArtinConeLiftOfCoeff R (k := k) p x)

include R in
/-- The legacy existence statement for a base field in any universe. -/
theorem artinTowerOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Nonempty (ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))) :=
  ⟨localArtinMapOfCoeff R (k := k) p⟩

end OfCoeff

end LocalFieldBasics
