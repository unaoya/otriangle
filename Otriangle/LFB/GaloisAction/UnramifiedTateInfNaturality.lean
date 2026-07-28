import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Functoriality of concrete unramified Tate inflation

This file proves that the concrete unit-valued Tate inflation map attached to a field embedding
is functorial.  The restriction maps on Galois groups are compared through the embeddings, and
the coefficient morphisms are compared on their underlying linear maps before applying ordinary
group-cohomology functoriality.

## Main results

* `LocalFieldBasics.towerAutHom_id`: restriction along the identity embedding is the identity.
* `LocalFieldBasics.towerAutHom_comp`: restriction along a composite is contravariantly composed.
* `LocalFieldBasics.unramifiedTateInf_congr`: concrete inflation respects equal embeddings.
* `LocalFieldBasics.unramifiedTateInf_id`: concrete inflation along the identity is the identity.
* `LocalFieldBasics.unramifiedTateInf_comp`: concrete inflation respects composition.
-/

open ValuativeRel
open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Restriction of automorphisms

Nothing in this section mentions a representation, so the three fields may live in arbitrary
universes. -/

/-- Restriction of an automorphism through a field embedding commutes with that embedding.

Proved by combining the field-range description of `towerAutHom` with
`AlgEquiv.restrictNormalHom_apply`. -/
theorem towerAutHom_commutes
    {k U V : Type*} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) (σ : V ≃ₐ[k] V) (x : U) :
    i (towerAutHom i σ x) = σ (i x) := by
  let E := i.fieldRange
  let e : U ≃ₐ[k] E := i.equivFieldRange
  letI : FiniteDimensional k E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois k E := IsGalois.of_algEquiv e
  simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.autCongr_apply]
  change ((i.equivFieldRange
      (i.equivFieldRange.symm
        ((AlgEquiv.restrictNormalHom i.fieldRange σ)
          (i.equivFieldRange x))) : i.fieldRange) : V) = _
  rw [i.equivFieldRange.apply_symm_apply]
  exact AlgEquiv.restrictNormalHom_apply i.fieldRange σ
    (i.equivFieldRange x)

/-- Restriction of automorphisms along the identity embedding is the identity homomorphism.

Proved by combining `towerAutHom_commutes` with injectivity of the identity embedding. -/
theorem towerAutHom_id
    {k U : Type*} [Field k] [Field U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] :
    towerAutHom (AlgHom.id k U) = MonoidHom.id (U ≃ₐ[k] U) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  simpa using towerAutHom_commutes (AlgHom.id k U) σ x

/-- Restriction of automorphisms along a composite embedding is the contravariant composite.

Proved by comparing both restrictions after the injective composite embedding and applying
`towerAutHom_commutes` at each stage. -/
theorem towerAutHom_comp
    {k U V W : Type*} [Field k] [Field U] [Field V] [Field W]
    [Algebra k U] [Algebra k V] [Algebra k W]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k V] [IsGalois k V]
    (i : U →ₐ[k] V) (j : V →ₐ[k] W) :
    towerAutHom (j.comp i) = (towerAutHom i).comp (towerAutHom j) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply (j.comp i).injective
  calc
    (j.comp i) (towerAutHom (j.comp i) σ x) = σ ((j.comp i) x) :=
      towerAutHom_commutes (j.comp i) σ x
    _ = j (towerAutHom j σ (i x)) :=
      (towerAutHom_commutes j σ (i x)).symm
    _ = j (i (towerAutHom i (towerAutHom j σ) x)) := by
      exact congrArg j (towerAutHom_commutes i (towerAutHom j σ) x).symm
    _ = (j.comp i) (((towerAutHom i).comp (towerAutHom j)) σ x) := rfl

/-! ## Functoriality of the unit-coefficient morphisms

The unit representation ties the coefficient ring, the Galois group and the unit module into one
universe, so each statement below is given first over an arbitrary integer coefficient ring and
then instantiated at `R := ℤ`. -/

/-- The unit-coefficient morphism for the identity embedding has the identity underlying linear
map, over an arbitrary integer coefficient ring.

Proved by extensionality on units and reduction to the underlying field element. -/
theorem towerUnitsHomOfCoeff_id_linear
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U : Type u} [Field k] [Field U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] :
    (towerUnitsHomOfCoeff R (AlgHom.id k U)).hom.toLinearMap =
      ((𝟙 (galUnitsOfCoeff R k U) :
        (galUnitsOfCoeff R k U) ⟶ (galUnitsOfCoeff R k U))).hom.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- The unit-coefficient morphism for the identity embedding has the identity underlying linear
map.

Proved by extensionality on units and reduction to the underlying field element. -/
theorem towerUnitsHom_id_linear
    {k U : Type} [Field k] [Field U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] :
    (towerUnitsHom (AlgHom.id k U)).hom.toLinearMap =
      ((𝟙 (galUnits k U) : (galUnits k U) ⟶ (galUnits k U))).hom.toLinearMap :=
  towerUnitsHomOfCoeff_id_linear ℤ

/-- The unit-coefficient morphism for a composite embedding has the expected composite underlying
linear map, with restriction of representations along the second Galois homomorphism.

Proved by extensionality on units and reduction to the underlying composite field embedding. -/
theorem towerUnitsHomOfCoeff_comp_linear
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V W : Type u} [Field k] [Field U] [Field V] [Field W]
    [Algebra k U] [Algebra k V] [Algebra k W]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k V] [IsGalois k V]
    (i : U →ₐ[k] V) (j : V →ₐ[k] W) :
    (towerUnitsHomOfCoeff R (j.comp i)).hom.toLinearMap =
      (((Rep.resFunctor (towerAutHom j)).map (towerUnitsHomOfCoeff R i)) ≫
        towerUnitsHomOfCoeff R j).hom.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- The unit-coefficient morphism for a composite embedding has the expected composite underlying
linear map, with restriction of representations along the second Galois homomorphism.

Proved by extensionality on units and reduction to the underlying composite field embedding. -/
theorem towerUnitsHom_comp_linear
    {k U V W : Type} [Field k] [Field U] [Field V] [Field W]
    [Algebra k U] [Algebra k V] [Algebra k W]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k V] [IsGalois k V]
    (i : U →ₐ[k] V) (j : V →ₐ[k] W) :
    (towerUnitsHom (j.comp i)).hom.toLinearMap =
      (((Rep.resFunctor (towerAutHom j)).map (towerUnitsHom i)) ≫
        towerUnitsHom j).hom.toLinearMap :=
  towerUnitsHomOfCoeff_comp_linear ℤ i j

/-! ## Functoriality of concrete inflation

Tate cohomology forces the coefficient ring, the Galois group and the unit module into one
universe, so each statement below is given first over an arbitrary integer coefficient ring and
then instantiated at `R := ℤ`. -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Concrete unramified Tate inflation over an integer coefficient ring respects equality of
field embeddings. -/
theorem unramifiedTateInfOfCoeff_congr
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    {i j : U →ₐ[k] V} (h : i = j) :
    unramifiedTateInfOfCoeff R i = unramifiedTateInfOfCoeff R j := by
  subst h
  rfl

/-- Concrete unramified Tate inflation over an integer coefficient ring along the identity
embedding is the identity map. -/
theorem unramifiedTateInfOfCoeff_id
    {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U] :
    unramifiedTateInfOfCoeff R (AlgHom.id k U) =
      AddMonoidHom.id ↑(tateCohomology (galUnitsOfCoeff R k U) 2) := by
  let e := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)
  have hmap := groupCohomology.map_congr
    (towerAutHom_id (k := k) (U := U))
    (towerUnitsHomOfCoeff_id_linear R (k := k) (U := U)) 2
  rw [groupCohomology.map_id] at hmap
  apply AddMonoidHom.ext
  intro x
  change e.inv
      (groupCohomology.map (towerAutHom (AlgHom.id k U))
        (towerUnitsHomOfCoeff R (AlgHom.id k U)) 2 (e.hom x)) = x
  rw [hmap]
  exact e.hom_inv_id_apply x

/-- Concrete unramified Tate inflation over an integer coefficient ring along a composite
embedding is the composite of the two inflation maps. -/
theorem unramifiedTateInfOfCoeff_comp
    {k U V W : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    [Field W] [ValuativeRel W] [TopologicalSpace W]
    [IsNonarchimedeanLocalField W]
    [Algebra k W] [FiniteDimensional k W] [IsGalois k W]
    [ValuativeExtension k W]
    (i : U →ₐ[k] V) (j : V →ₐ[k] W) :
    unramifiedTateInfOfCoeff R (j.comp i) =
      (unramifiedTateInfOfCoeff R j).comp (unramifiedTateInfOfCoeff R i) := by
  let eU := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)
  let eV := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)
  let eW := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k W)
  have hmapCongr := groupCohomology.map_congr
    (towerAutHom_comp i j)
    (towerUnitsHomOfCoeff_comp_linear R i j) 2
  have hmapComp := groupCohomology.map_comp
    (towerAutHom i) (towerAutHom j)
    (towerUnitsHomOfCoeff R i) (towerUnitsHomOfCoeff R j) 2
  apply AddMonoidHom.ext
  intro x
  change eW.inv
      (groupCohomology.map (towerAutHom (j.comp i))
        (towerUnitsHomOfCoeff R (j.comp i)) 2 (eU.hom x)) =
    eW.inv (groupCohomology.map (towerAutHom j) (towerUnitsHomOfCoeff R j) 2
      (eV.hom (eV.inv
        (groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2
          (eU.hom x)))))
  rw [eV.inv_hom_id_apply]
  rw [hmapCongr, hmapComp]
  rfl

end OfCoeff

/-- Concrete unramified Tate inflation respects equality of field embeddings.

Proved by substituting the equality of embeddings in the defining map. -/
theorem unramifiedTateInf_congr
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    {i j : U →ₐ[k] V} (h : i = j) :
    unramifiedTateInf i = unramifiedTateInf j :=
  unramifiedTateInfOfCoeff_congr ℤ h

/-- Concrete unramified Tate inflation along the identity embedding is the identity map.

Proved by combining `towerAutHom_id`, `towerUnitsHom_id_linear`,
`groupCohomology.map_congr`, and `groupCohomology.map_id`, then cancelling the Tate/group
cohomology comparison isomorphism. -/
theorem unramifiedTateInf_id
    {k U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U] :
    unramifiedTateInf (AlgHom.id k U) =
      AddMonoidHom.id ↑(tateCohomology (galUnits k U) 2) :=
  unramifiedTateInfOfCoeff_id ℤ

/-- Concrete unramified Tate inflation along a composite embedding is the composite of the two
inflation maps.

Proved by combining `towerAutHom_comp`, `towerUnitsHom_comp_linear`,
`groupCohomology.map_congr`, and `groupCohomology.map_comp`, then cancelling the intermediate
Tate/group-cohomology comparison isomorphism. -/
theorem unramifiedTateInf_comp
    {k U V W : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    [Field W] [ValuativeRel W] [TopologicalSpace W]
    [IsNonarchimedeanLocalField W]
    [Algebra k W] [FiniteDimensional k W] [IsGalois k W]
    [ValuativeExtension k W]
    (i : U →ₐ[k] V) (j : V →ₐ[k] W) :
    unramifiedTateInf (j.comp i) =
      (unramifiedTateInf j).comp (unramifiedTateInf i) :=
  unramifiedTateInfOfCoeff_comp ℤ i j

end LocalFieldBasics
