import Otriangle.LFB.GaloisAction.FiniteArtinBaseChange
import Otriangle.LFB.GaloisAction.LocalArtinMap
import Otriangle.LFB.GaloisAction.AbsoluteGaloisEquiv
import Otriangle.LFB.Extension.SpectralExtension

/-!
# Finite Artin equivariance under p-adic field equivalences

A p-adic field equivalence is viewed locally as a degree-one extension in the reverse
direction.  Norm compatibility and finite coordinates of abelianized restriction then identify
the transported local Artin symbol at every finite abelian layer.

## Main result

- `LocalFieldBasics.artin_equiv_finiteCoordinate`: finite Artin coordinates commute with a
  p-adic field equivalence.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
variable {k' : Type} [Field k'] [ValuativeRel k'] [TopologicalSpace k']
  [IsNonarchimedeanLocalField k']

/-- Every finite Artin coordinate is equivariant under a p-adic field equivalence. -/
theorem artin_equiv_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] k']
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k')
    (E : FiniteAbelianIntermediateField k' (AlgebraicClosure k')) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k')
          (galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e
            (localArtinMap (k := k) p x))) =
      finiteLayerArtinHom (k := k') p E (Units.map e.toMonoidHom x) := by
  classical
  letI : CharZero k' :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k').injective
  letI : Algebra k' k := e.symm.toRingEquiv.toRingHom.toAlgebra
  let eOver : k' ≃ₐ[k'] k :=
    AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) (fun _ => rfl)
  letI : FiniteDimensional k' k :=
    LinearEquiv.finiteDimensional eOver.toLinearEquiv
  letI : IsScalarTower ℚ_[p] k' k :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℚ_[p] k c = e.symm (algebraMap ℚ_[p] k' c)
      exact (e.symm.commutes c).symm
  letI : ValuativeExtension k' k := by
    constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := valuation k),
      Valuation.Compatible.vle_iff_le (v := valuation k')]
    rw [valuation_le_valuation_iff_spectralNorm_le p k,
      valuation_le_valuation_iff_spectralNorm_le p k']
    change spectralNorm ℚ_[p] k (e.symm a) ≤ spectralNorm ℚ_[p] k (e.symm b) ↔
      spectralNorm ℚ_[p] k' a ≤ spectralNorm ℚ_[p] k' b
    simp only [spectralNorm, minpoly.algEquiv_eq]

  let ι : AlgebraicClosure k ≃ₐ[k'] AlgebraicClosure k' :=
    AlgEquiv.ofRingEquiv
      (f := algebraicClosureEquivOfRingEquiv (e : k ≃+* k'))
      (fun c => by
        change algebraicClosureEquivOfRingEquiv (e : k ≃+* k')
            (algebraMap k (AlgebraicClosure k) (e.symm c)) =
          algebraMap k' (AlgebraicClosure k') c
        rw [algebraicClosureEquivOfRingEquiv_algebraMap]
        exact congrArg (algebraMap k' (AlgebraicClosure k'))
          (e.apply_symm_apply c))
  have hGal :
      ((galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e) :
          ContinuousMonoidHom _ _) =
        galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι := by
    change galAbelianizationHomOfRingEquiv (e : k ≃+* k') = _
    apply topologicalAbelianization_lift_unique
    ext σ
    change galAbelianizationHomOfRingEquiv (e : k ≃+* k')
        (topologicalAbelianizationMk σ) =
      galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι
        (topologicalAbelianizationMk σ)
    rw [galAbelianizationHomOfRingEquiv_mk,
      galAbelianizationRestrictionHomOfEquiv_mk]
    congr 1
  let eForward : k ≃ₐ[k'] k' :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun c => by
      change e (e.symm c) = c
      exact e.apply_symm_apply c)
  have hNorm : fieldNormUnits (k := k') (L := k) x =
      Units.map e.toMonoidHom x := by
    apply Units.ext
    change Algebra.norm k' (x : k) = e (x : k)
    have h := Algebra.norm_eq_of_algEquiv eForward (x : k)
    change Algebra.norm k' (x : k) = eForward (x : k)
    simpa using h.symm

  let Ebase := finiteAbelianLayerBaseChange (k := k') (L := k) ι E
  have hSource :
      (limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op Ebase)).hom
          (absoluteAbelianizationToLimit (k := k)
            (localArtinMap (k := k) p x)) =
        finiteLayerArtinHom (k := k) p Ebase x := by
    have hComp := DFunLike.congr_fun
      (absoluteAbelianizationToLimit_comp_localArtinMap (k := k) p) x
    calc
      _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op Ebase)).hom
            (finiteArtinConeLift (k := k) p x) := congrArg
              (fun z => (limit.π
                (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
                  forget₂ FiniteGrp ProfiniteGrp)
                (Opposite.op Ebase)).hom z) hComp
      _ = (finiteArtinCone (k := k) p).hom Ebase x :=
        finiteArtinConeLift_π (k := k) p Ebase x
      _ = finiteLayerArtinHom (k := k) p Ebase x := rfl

  have hGalApply := DFunLike.congr_fun hGal (localArtinMap (k := k) p x)
  calc
    _ = (limit.π
        (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k')
            (galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι
              (localArtinMap (k := k) p x))) := congrArg
                (fun z => (limit.π
                  (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
                    forget₂ FiniteGrp ProfiniteGrp)
                  (Opposite.op E)).hom
                    (absoluteAbelianizationToLimit (k := k') z)) hGalApply
    _ = finiteAbelianLayerRestriction (k := k') (L := k) ι E
          ((limit.π
            (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
              forget₂ FiniteGrp ProfiniteGrp)
            (Opposite.op Ebase)).hom
              (absoluteAbelianizationToLimit (k := k)
                (localArtinMap (k := k) p x))) :=
      galAbelianizationRestrictionHom_finiteCoordinate
        (k := k') (L := k) ι E (localArtinMap (k := k) p x)
    _ = finiteAbelianLayerRestriction (k := k') (L := k) ι E
          (finiteLayerArtinHom (k := k) p Ebase x) :=
      congrArg (finiteAbelianLayerRestriction (k := k') (L := k) ι E) hSource
    _ = finiteLayerArtinHom (k := k') p E
          (fieldNormUnits (k := k') (L := k) x) :=
      DFunLike.congr_fun
        (finiteArtin_baseNorm_restrict (k := k') (L := k) p ι E) x
    _ = finiteLayerArtinHom (k := k') p E (Units.map e.toMonoidHom x) :=
      congrArg (finiteLayerArtinHom (k := k') p E) hNorm

/-! ## Equivariance over an arbitrary integer coefficient ring

The statement above pins the base fields to `Type 0` through the local Artin map.  The companion
below runs the same argument over an arbitrary `IsIntegerCoeffRing`, and hence for base fields in
any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
variable {k' : Type u} [Field k'] [ValuativeRel k'] [TopologicalSpace k']
  [IsNonarchimedeanLocalField k']

/-- **Every finite Artin coordinate over an arbitrary integer coefficient ring is equivariant
under a p-adic field equivalence.**  This is `artin_equiv_finiteCoordinate` for base fields in any
universe. -/
theorem artinOfCoeff_equiv_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] k']
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k')
    (E : FiniteAbelianIntermediateField k' (AlgebraicClosure k')) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k')
          (galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e
            (localArtinMapOfCoeff R (k := k) p x))) =
      finiteLayerArtinHomOfCoeff R (k := k') p E (Units.map e.toMonoidHom x) := by
  classical
  letI : CharZero k' :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k').injective
  letI : Algebra k' k := e.symm.toRingEquiv.toRingHom.toAlgebra
  let eOver : k' ≃ₐ[k'] k :=
    AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) (fun _ => rfl)
  letI : FiniteDimensional k' k :=
    LinearEquiv.finiteDimensional eOver.toLinearEquiv
  letI : IsScalarTower ℚ_[p] k' k :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℚ_[p] k c = e.symm (algebraMap ℚ_[p] k' c)
      exact (e.symm.commutes c).symm
  letI : ValuativeExtension k' k := by
    constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := valuation k),
      Valuation.Compatible.vle_iff_le (v := valuation k')]
    rw [valuation_le_valuation_iff_spectralNorm_le p k,
      valuation_le_valuation_iff_spectralNorm_le p k']
    change spectralNorm ℚ_[p] k (e.symm a) ≤ spectralNorm ℚ_[p] k (e.symm b) ↔
      spectralNorm ℚ_[p] k' a ≤ spectralNorm ℚ_[p] k' b
    simp only [spectralNorm, minpoly.algEquiv_eq]
  let ι : AlgebraicClosure k ≃ₐ[k'] AlgebraicClosure k' :=
    AlgEquiv.ofRingEquiv
      (f := algebraicClosureEquivOfRingEquiv (e : k ≃+* k'))
      (fun c => by
        change algebraicClosureEquivOfRingEquiv (e : k ≃+* k')
            (algebraMap k (AlgebraicClosure k) (e.symm c)) =
          algebraMap k' (AlgebraicClosure k') c
        rw [algebraicClosureEquivOfRingEquiv_algebraMap]
        exact congrArg (algebraMap k' (AlgebraicClosure k'))
          (e.apply_symm_apply c))
  have hGal :
      ((galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e) :
          ContinuousMonoidHom _ _) =
        galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι := by
    change galAbelianizationHomOfRingEquiv (e : k ≃+* k') = _
    apply topologicalAbelianization_lift_unique
    ext σ
    change galAbelianizationHomOfRingEquiv (e : k ≃+* k')
        (topologicalAbelianizationMk σ) =
      galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι
        (topologicalAbelianizationMk σ)
    rw [galAbelianizationHomOfRingEquiv_mk,
      galAbelianizationRestrictionHomOfEquiv_mk]
    congr 1
  let eForward : k ≃ₐ[k'] k' :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun c => by
      change e (e.symm c) = c
      exact e.apply_symm_apply c)
  have hNorm : fieldNormUnits (k := k') (L := k) x =
      Units.map e.toMonoidHom x := by
    apply Units.ext
    change Algebra.norm k' (x : k) = e (x : k)
    have h := Algebra.norm_eq_of_algEquiv eForward (x : k)
    change Algebra.norm k' (x : k) = eForward (x : k)
    simpa using h.symm
  let Ebase := finiteAbelianLayerBaseChange (k := k') (L := k) ι E
  have hSource :
      (limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op Ebase)).hom
          (absoluteAbelianizationToLimit (k := k)
            (localArtinMapOfCoeff R (k := k) p x)) =
        finiteLayerArtinHomOfCoeff R (k := k) p Ebase x := by
    have hComp := DFunLike.congr_fun
      (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff R (k := k) p) x
    calc
      _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op Ebase)).hom
            (finiteArtinConeLiftOfCoeff R (k := k) p x) := congrArg
              (fun z => (limit.π
                (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
                  forget₂ FiniteGrp ProfiniteGrp)
                (Opposite.op Ebase)).hom z) hComp
      _ = (finiteArtinConeOfCoeff R (k := k) p).hom Ebase x :=
        finiteArtinConeLiftOfCoeff_π R (k := k) p Ebase x
      _ = finiteLayerArtinHomOfCoeff R (k := k) p Ebase x := rfl
  have hGalApply := DFunLike.congr_fun hGal (localArtinMapOfCoeff R (k := k) p x)
  calc
    _ = (limit.π
        (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k')
            (galAbelianizationRestrictionHomOfEquiv (k := k') (L := k) ι
              (localArtinMapOfCoeff R (k := k) p x))) := congrArg
                (fun z => (limit.π
                  (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
                    forget₂ FiniteGrp ProfiniteGrp)
                  (Opposite.op E)).hom
                    (absoluteAbelianizationToLimit (k := k') z)) hGalApply
    _ = finiteAbelianLayerRestriction (k := k') (L := k) ι E
          ((limit.π
            (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
              forget₂ FiniteGrp ProfiniteGrp)
            (Opposite.op Ebase)).hom
              (absoluteAbelianizationToLimit (k := k)
                (localArtinMapOfCoeff R (k := k) p x))) :=
      galAbelianizationRestrictionHom_finiteCoordinate
        (k := k') (L := k) ι E (localArtinMapOfCoeff R (k := k) p x)
    _ = finiteAbelianLayerRestriction (k := k') (L := k) ι E
          (finiteLayerArtinHomOfCoeff R (k := k) p Ebase x) :=
      congrArg (finiteAbelianLayerRestriction (k := k') (L := k) ι E) hSource
    _ = finiteLayerArtinHomOfCoeff R (k := k') p E
          (fieldNormUnits (k := k') (L := k) x) :=
      DFunLike.congr_fun
        (finiteArtinOfCoeff_baseNorm_restrict R (k := k') (L := k) p ι E) x
    _ = finiteLayerArtinHomOfCoeff R (k := k') p E (Units.map e.toMonoidHom x) :=
      congrArg (finiteLayerArtinHomOfCoeff R (k := k') p E) hNorm

end OfCoeff

end LocalFieldBasics
