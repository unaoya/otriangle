import Otriangle.LFB.GaloisAction.FiniteArtinNaturality
import Otriangle.LFB.GaloisAction.GaloisTransferFiniteCoordinate
import Otriangle.LFB.GaloisAction.LocalArtinMap
import Otriangle.LFB.GaloisAction.FiniteArtinCrossBase

/-!
# Finite Artin coordinates in Galois abelianizations

This module extends the finite Artin equivalence from abelian extensions to the abelianization of
a general finite Galois group.  It proves deflation to an abelian intermediate layer and
identifies the resulting finite-roof coordinate of the absolute local Artin map.

## Main results

- `finiteArtinAbelianizationQuotientAddEquiv`: the norm-quotient, Nakayama, and abelianization
  coordinates for a general finite Galois extension.
- `finiteArtinAbelianization_deflation`: compatibility with deflation to an abelian intermediate
  layer.
- `localArtinMap_finiteGaloisAbelianizationCoordinate`: the finite-Galois source coordinate of the
  absolute local Artin map.
-/

open CategoryTheory Rep
open CategoryTheory.Limits Opposite
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The norm-quotient, Nakayama, and abelianization coordinates for a general finite
Galois extension. -/
noncomputable def finiteArtinAbelianizationQuotientAddEquiv
    {K N : Type} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeExtension K N]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] N] :
    Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) ≃+
      Additive (Abelianization (N ≃ₐ[K] N)) := by
  let eQ0 :
      Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) ≃+
        ↑(tateCohomology (galUnits K N) 0) :=
    (tate_zero_units_iso_normQuotient
      (k := K) (L := N)).symm.toLinearEquiv.toAddEquiv
  let eNak :
      ↑(tateCohomology (galUnits K N) 0) ≃+
        ↑(tateCohomology
          (Rep.trivial ℤ (N ≃ₐ[K] N) (ULift.{0} ℤ)) (-2)) :=
    (tateNakayamaLocalGeneralIso
      (k := K) (L := N) p).symm.toLinearEquiv.toAddEquiv
  let eAb :
      ↑(tateCohomology
        (Rep.trivial ℤ (N ≃ₐ[K] N) (ULift.{0} ℤ)) (-2)) ≃+
        Additive (Abelianization (N ≃ₐ[K] N)) :=
    tateMinusTwoTrivialIsoAbelianization
  exact eQ0.trans (eNak.trans eAb)

/-- Degree-zero deflation sends inverse norm coordinates to transitioned coordinates. -/
private theorem finiteArtinAbelianization_tateZeroUnitsDeflation_inv_normQuotient
    {K E N : Type} [Field K] [Field E] [Field N]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra E N] [FiniteDimensional E N] [IsScalarTower K E N]
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :
    tateZeroUnitsDeflation (K := K) (E := E) (M := N)
        ((tate_zero_units_iso_normQuotient (k := K) (L := N)).inv
          (Additive.ofMul q)) =
      (tate_zero_units_iso_normQuotient (k := K) (L := E)).inv
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := N) q)) := by
  let eN := tate_zero_units_iso_normQuotient (k := K) (L := N)
  let eE := tate_zero_units_iso_normQuotient (k := K) (L := E)
  unfold tateZeroUnitsDeflation
  change eE.inv
      (normQuotientTransitionModule (K := K) (E := E) (M := N)
        (eN.hom (eN.inv (Additive.ofMul q)))) =
    eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := N) q))
  rw [eN.inv_hom_id_apply]
  rfl

/-- Quotienting the inverse of `equivOfComm` returns the original abelianization class. -/
private theorem abelianization_of_equivOfComm_symm
    {G : Type u} [CommGroup G] (x : Abelianization G) :
    Abelianization.of ((Abelianization.equivOfComm (H := G)).symm x) = x := by
  refine QuotientGroup.induction_on x ?_
  intro g
  rfl

section Deflation

variable {K E N : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
  [ValuativeExtension K E]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [ValuativeExtension K N]
  [Algebra E N] [FiniteDimensional E N] [IsScalarTower K E N]

variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] N]
  [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K N]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
  [ValuativeExtension ℚ_[p] E] [ValuativeExtension ℚ_[p] N]

/-- Finite Artin deflation from a general finite Galois roof to an abelian intermediate layer. -/
theorem finiteArtinAbelianization_deflation
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :
    Additive.ofMul (Abelianization.of
      ((LocalFieldBasics.finiteArtinQuotientAddEquiv (K := K) (E := E) p
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := N) q))).toMul)) =
      (Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom K E N))).toAdditive
      (finiteArtinAbelianizationQuotientAddEquiv
        (K := K) (N := N) p (Additive.ofMul q)) := by
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  let i := IsScalarTower.toAlgHom K E N
  let eN := tate_zero_units_iso_normQuotient (k := K) (L := N)
  let eE := tate_zero_units_iso_normQuotient (k := K) (L := E)
  let nN := tateNakayamaLocalGeneralIso (k := K) (L := N) p
  let nE := tateNakayamaLocalGeneralIso (k := K) (L := E) p
  let aN := tateMinusTwoTrivialIsoAbelianization (G := N ≃ₐ[K] N)
  let aE := tateMinusTwoTrivialIsoAbelianization (G := E ≃ₐ[K] E)
  let xN := nN.inv (eN.inv (Additive.ofMul q))
  let xE := nE.inv (eE.inv (Additive.ofMul
    (normQuotientTransition (K := K) (E := E) (M := N) q)))
  have hNpoint := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaDimensionShift_tower
      (K := K) (E := E) (M := N) p) xN
  have hnN : nakayamaDimensionShift (galUnits K N)
      (fundamentalClassGeneral (k := K) (L := N) p) xN =
      eN.inv (Additive.ofMul q) := by
    change nN.hom (nN.inv (eN.inv (Additive.ofMul q))) = _
    exact nN.inv_hom_id_apply _
  have hnE : nakayamaDimensionShift (galUnits K E)
      (fundamentalClassGeneral (k := K) (L := E) p) xE =
      eE.inv (Additive.ofMul
        (normQuotientTransition (K := K) (E := E) (M := N) q)) := by
    change nE.hom (nE.inv (eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := N) q)))) = _
    exact nE.inv_hom_id_apply _
  have hx : tateMinusTwoTrivialMap (towerAutHom i) xN = xE := by
    apply (ModuleCat.mono_iff_injective nE.hom).1 inferInstance
    change nakayamaDimensionShift (galUnits K E)
        (fundamentalClassGeneral (k := K) (L := E) p)
        (tateMinusTwoTrivialMap (towerAutHom i) xN) =
      nakayamaDimensionShift (galUnits K E)
        (fundamentalClassGeneral (k := K) (L := E) p) xE
    rw [hnE]
    rw [← finiteArtinAbelianization_tateZeroUnitsDeflation_inv_normQuotient
      (K := K) (E := E) (N := N) q]
    rw [← hnN]
    exact hNpoint
  have hAb : aE (tateMinusTwoTrivialMap (towerAutHom i) xN) =
      (Abelianization.map (towerAutHom i)).toAdditive (aN xN) :=
    tateMinusTwoTrivialIsoAbelianization_map (towerAutHom i) xN
  have hCoord : aE xE =
      (Abelianization.map (towerAutHom i)).toAdditive (aN xN) :=
    (congrArg aE hx.symm).trans hAb
  change Additive.ofMul (Abelianization.of
      ((Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (aE xE).toMul)) =
    (Abelianization.map (towerAutHom i)).toAdditive (aN xN)
  rw [abelianization_of_equivOfComm_symm]
  exact hCoord

end Deflation

section SourceCoordinate

variable {K N : Type u} [Field K] [Field N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]

/-- The fixed field of the commutator of a finite Galois group. -/
private abbrev commutatorFixedField : Type u :=
  ↥(IntermediateField.fixedField (commutator (N ≃ₐ[K] N)))

/-- The finite Galois abelianization as the Galois group of its commutator fixed field. -/
private noncomputable def finiteGaloisAbelianizationFixedFieldEquiv :
    Abelianization (N ≃ₐ[K] N) ≃*
      (commutatorFixedField (K := K) (N := N) ≃ₐ[K]
        commutatorFixedField (K := K) (N := N)) :=
  IsGalois.normalAutEquivQuotient (commutator (N ≃ₐ[K] N))

/-- The corresponding abelianization coordinate on the image in an algebraic closure. -/
private noncomputable def finiteGaloisAbelianizationImageEquiv
    (i : N →ₐ[K] AlgebraicClosure K) :
    Abelianization (N ≃ₐ[K] N) ≃*
      ((i.comp
          (IntermediateField.fixedField
            (commutator (N ≃ₐ[K] N))).val).fieldRange ≃ₐ[K]
        (i.comp
          (IntermediateField.fixedField
            (commutator (N ≃ₐ[K] N))).val).fieldRange) := by
  let E := commutatorFixedField (K := K) (N := N)
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val
  exact (finiteGaloisAbelianizationFixedFieldEquiv (K := K) (N := N)).trans
    (AlgEquiv.autCongr j.equivFieldRange)

/-- The image of the commutator fixed field in the algebraic closure. -/
private abbrev commutatorFixedFieldImageField
    (i : N →ₐ[K] AlgebraicClosure K) :
    IntermediateField K (AlgebraicClosure K) :=
  (i.comp
    (IntermediateField.fixedField
      (commutator (N ≃ₐ[K] N))).val).fieldRange

/-- Finite dimensionality of the commutator fixed field image. -/
private theorem commutatorFixedFieldImageFiniteDimensional
    {K N : Type u} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N]
    (i : N →ₐ[K] AlgebraicClosure K) :
    FiniteDimensional K (commutatorFixedFieldImageField (K := K) (N := N) i) := by
  let E := commutatorFixedField (K := K) (N := N)
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val
  let e : E ≃ₐ[K] j.fieldRange := j.equivFieldRange
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- The Galois property of the commutator fixed field image. -/
private theorem commutatorFixedFieldImageIsGalois
    {K N : Type u} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (i : N →ₐ[K] AlgebraicClosure K) :
    IsGalois K (commutatorFixedFieldImageField (K := K) (N := N) i) := by
  let E := commutatorFixedField (K := K) (N := N)
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val
  let e : E ≃ₐ[K] j.fieldRange := j.equivFieldRange
  letI : FiniteDimensional K j.fieldRange :=
    commutatorFixedFieldImageFiniteDimensional (K := K) (N := N) i
  exact IsGalois.of_algEquiv e

/-- The abelian Galois property of the commutator fixed field image. -/
private theorem commutatorFixedFieldImageIsAbelianGalois
    {K N : Type u} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (i : N →ₐ[K] AlgebraicClosure K) :
    IsAbelianGalois K
      (commutatorFixedFieldImageField (K := K) (N := N) i) := by
  let U := commutatorFixedFieldImageField (K := K) (N := N) i
  letI : FiniteDimensional K U :=
    commutatorFixedFieldImageFiniteDimensional (K := K) (N := N) i
  letI : IsGalois K U :=
    commutatorFixedFieldImageIsGalois (K := K) (N := N) i
  let eu := finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
  exact
    { is_comm.comm := by
        intro σ τ
        obtain ⟨a, rfl⟩ := eu.surjective σ
        obtain ⟨b, rfl⟩ := eu.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }

/-- The commutator fixed field image as a finite abelian intermediate layer. -/
private noncomputable abbrev commutatorFixedFieldImageLayer
    (i : N →ₐ[K] AlgebraicClosure K) :
    FiniteAbelianIntermediateField K (AlgebraicClosure K) :=
  ⟨
    { toIntermediateField :=
        commutatorFixedFieldImageField (K := K) (N := N) i
      finiteDimensional :=
        commutatorFixedFieldImageFiniteDimensional (K := K) (N := N) i
      isGalois :=
        commutatorFixedFieldImageIsGalois (K := K) (N := N) i },
    commutatorFixedFieldImageIsAbelianGalois (K := K) (N := N) i
  ⟩

/-- Projection from the absolute abelianization to a finite abelian layer. -/
private noncomputable def finiteArtinAbelianizationLayerCoordinate
    (M : FiniteAbelianIntermediateField K (AlgebraicClosure K)) :
    TopologicalAbelianization
        (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      (M.1 ≃ₐ[K] M.1) where
  toFun σ :=
    (limit.π
      (finiteAbelianGalFunctor (k := K) (K := AlgebraicClosure K) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := K) σ)
  map_one' := by
    rw [map_one, map_one]
    rfl
  map_mul' σ τ := by
    rw [map_mul, map_mul]
    rfl

/-- The image equivalence detects the absolute finite Galois coordinate. -/
private theorem finiteGaloisAbelianizationImageEquiv_absoluteCoordinate
    (i : N →ₐ[K] AlgebraicClosure K) :
    (finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i).toMonoidHom.comp
        (absoluteFiniteGaloisAbelianizedCoordinate i) =
      finiteArtinAbelianizationLayerCoordinate
        (commutatorFixedFieldImageLayer (K := K) (N := N) i) := by
  let M := commutatorFixedFieldImageLayer (K := K) (N := N) i
  letI : IsAbelianGalois K M.1 := M.2
  apply MonoidHom.ext
  intro σ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (commutator
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)).topologicalClosure σ
  change (finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i).toMonoidHom
      (absoluteFiniteGaloisAbelianizedCoordinate i
        (topologicalAbelianizationMk g)) =
    finiteArtinAbelianizationLayerCoordinate M (topologicalAbelianizationMk g)
  rw [absoluteFiniteGaloisAbelianizedCoordinate_mk]
  change finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
      (Abelianization.of (towerAutHom i g)) = _
  rw [show finiteArtinAbelianizationLayerCoordinate M (topologicalAbelianizationMk g) =
      AlgEquiv.restrictNormalHom M.1 g by
    exact absoluteAbelianizationToLimit_proj_mk M g]
  let E := commutatorFixedField (K := K) (N := N)
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val
  let U := j.fieldRange
  let e : E ≃ₐ[K] U := j.equivFieldRange
  change AlgEquiv.autCongr e
      (AlgEquiv.restrictNormalHom
        (IntermediateField.fixedField (commutator (N ≃ₐ[K] N)))
        (towerAutHom i g)) =
    AlgEquiv.restrictNormalHom U g
  have hcomp := DFunLike.congr_fun (towerAutHom_comp
    (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val i) g
  change towerAutHom j g =
    towerAutHom
      (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val
      (towerAutHom i g) at hcomp
  have hres : towerAutHom
      (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val =
      AlgEquiv.restrictNormalHom
        (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))) := by
    exact towerAutHom_scalarTower_eq_restrictNormalHom
      (K := K) (E := commutatorFixedField (K := K) (N := N)) (M := N)
  rw [← DFunLike.congr_fun hres (towerAutHom i g), ← hcomp]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp [towerAutHom, e]
  rfl

/-- After the image equivalence, the local Artin map is the image-layer Artin map. -/
private theorem finiteGaloisAbelianizationImageEquiv_localArtinMap
    {K N : Type} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K]
    (i : N →ₐ[K] AlgebraicClosure K) (x : Kˣ) :
    finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
        (absoluteFiniteGaloisAbelianizedCoordinate i
          (localArtinMap (k := K) p x)) =
      finiteLayerArtinHom (k := K) p
        (commutatorFixedFieldImageLayer (K := K) (N := N) i) x := by
  let M := commutatorFixedFieldImageLayer (K := K) (N := N) i
  letI : IsAbelianGalois K M.1 := M.2
  have hcoord := DFunLike.congr_fun
    (finiteGaloisAbelianizationImageEquiv_absoluteCoordinate
      (K := K) (N := N) i)
    (localArtinMap (k := K) p x)
  change finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
      (absoluteFiniteGaloisAbelianizedCoordinate i
        (localArtinMap (k := K) p x)) =
    finiteArtinAbelianizationLayerCoordinate M (localArtinMap (k := K) p x) at hcoord
  rw [hcoord]
  change (limit.π
      (finiteAbelianGalFunctor (k := K) (K := AlgebraicClosure K) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := K)
          (localArtinMap (k := K) p x)) =
    finiteLayerArtinHom (k := K) p M x
  have hlim := DFunLike.congr_fun
    (absoluteAbelianizationToLimit_comp_localArtinMap (k := K) p) x
  change absoluteAbelianizationToLimit (k := K)
      (localArtinMap (k := K) p x) =
    finiteArtinConeLift (k := K) p x at hlim
  rw [hlim, finiteArtinConeLift_π]
  rfl

/-- The fixed-field realization of abelianization is compatible with restriction from the
original finite Galois group. -/
private theorem abelianization_of_fixedFieldEquiv_eq_map
    (a : Abelianization (N ≃ₐ[K] N)) :
    Abelianization.of
        (finiteGaloisAbelianizationFixedFieldEquiv (K := K) (N := N) a) =
      Abelianization.map
        (towerAutHom
          (IntermediateField.fixedField
            (commutator (N ≃ₐ[K] N))).val) a := by
  let E := commutatorFixedField (K := K) (N := N)
  refine QuotientGroup.induction_on a ?_
  intro g
  change Abelianization.of
      (AlgEquiv.restrictNormalHom
        (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))) g) =
    Abelianization.of
      (towerAutHom
        (IntermediateField.fixedField (commutator (N ≃ₐ[K] N))).val g)
  congr 1
  exact DFunLike.congr_fun
    (towerAutHom_scalarTower_eq_restrictNormalHom
      (K := K) (E := E) (M := N)).symm g

/-- Finite Artin maps are transported by an algebra equivalence of their top fields. -/
private theorem finiteArtinHom_algEquiv
    {K E U : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    [Algebra K U] [FiniteDimensional K U] [IsAbelianGalois K U]
    [ValuativeExtension K U]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] U]
    [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K U]
    [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    [ValuativeExtension ℚ_[p] U]
    (e : E ≃ₐ[K] U) :
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (LocalFieldBasics.finiteArtinHom (K := K) (E := E) p) =
      LocalFieldBasics.finiteArtinHom (K := K) (E := U) p := by
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  letI : FiniteDimensional ℚ_[p] U :=
    FiniteDimensional.trans ℚ_[p] K U
  letI : Algebra E U := RingHom.toAlgebra e.toRingEquiv.toRingHom
  letI : IsScalarTower K E U :=
    IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  letI : FiniteDimensional E U := Module.Finite.right K E U
  have hφ :
      compositumRestrictionHom (k := K) (L := K) (U := E) (M := U) =
        (AlgEquiv.autCongr e.symm).toMonoidHom := by
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro x
    apply e.injective
    simp [compositumRestrictionHom,
      IntermediateField.restrictRestrictAlgEquivMapHom]
    exact (MulSemiringAction.toAlgEquiv K U σ).restrictNormal_commutes E x
  apply MonoidHom.ext
  intro x
  apply (AlgEquiv.autCongr e.symm).injective
  change (AlgEquiv.autCongr e).symm
      ((AlgEquiv.autCongr e)
        (LocalFieldBasics.finiteArtinHom (K := K) (E := E) p x)) =
    (AlgEquiv.autCongr e).symm
      (LocalFieldBasics.finiteArtinHom (K := K) (E := U) p x)
  rw [MulEquiv.symm_apply_apply]
  rw [AlgEquiv.autCongr_symm]
  have hcross := DFunLike.congr_fun
    (finiteArtin_cross_restrict
      (K := K) (L := K) (U := E) (W := U) p) x
  change compositumRestrictionHom (k := K) (L := K) (U := E) (M := U)
      (LocalFieldBasics.finiteArtinHom (K := K) (E := U) p x) =
    LocalFieldBasics.finiteArtinHom (K := K) (E := E) p
      (fieldNormUnits (k := K) (L := K) x) at hcross
  have hnorm : fieldNormUnits (k := K) (L := K) x = x := by
    apply Units.ext
    change Algebra.norm K (x : K) = (x : K)
    rw [Algebra.norm_self]
    rfl
  calc
    LocalFieldBasics.finiteArtinHom (K := K) (E := E) p x =
        LocalFieldBasics.finiteArtinHom (K := K) (E := E) p
          (fieldNormUnits (k := K) (L := K) x) :=
      congrArg (LocalFieldBasics.finiteArtinHom (K := K) (E := E) p) hnorm.symm
    _ = compositumRestrictionHom (k := K) (L := K) (U := E) (M := U)
        (LocalFieldBasics.finiteArtinHom (K := K) (E := U) p x) := hcross.symm
    _ = (AlgEquiv.autCongr e.symm)
        (LocalFieldBasics.finiteArtinHom (K := K) (E := U) p x) :=
      DFunLike.congr_fun hφ _

/-- The finite-layer Artin map is transported by an algebra equivalence from a field carrying
the same canonical local-field package. -/
private theorem finiteLayerArtinHom_eq_algEquiv
    {K E : Type}
    [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (M : FiniteAbelianIntermediateField K (AlgebraicClosure K))
    (e : E ≃ₐ[K] M.1) :
    finiteLayerArtinHom (k := K) p M =
      (AlgEquiv.autCongr e).toMonoidHom.comp
        (LocalFieldBasics.finiteArtinHom (K := K) (E := E) p) := by
  let P := finiteExtensionLocalPackage K M.1
  letI : ValuativeRel M.1 := P.valuativeRelE
  letI : TopologicalSpace M.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := P.localFieldE
  letI : ValuativeExtension K M.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois K M.1 := M.2
  letI : IsScalarTower ℚ_[p] K M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] K M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := M.1)
  change LocalFieldBasics.finiteArtinHom (K := K) (E := M.1) p = _
  exact (finiteArtinHom_algEquiv
    (K := K) (E := E) (U := M.1) p e).symm

/-- The finite-Galois source coordinate of the absolute local Artin map. -/
theorem localArtinMap_finiteGaloisAbelianizationCoordinate
    {K N : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] N]
    (i : N →ₐ[K] AlgebraicClosure K) (x : Kˣ) :
    absoluteFiniteGaloisAbelianizedCoordinate i
        (localArtinMap (k := K) p x) =
      (finiteArtinAbelianizationQuotientAddEquiv
        (K := K) (N := N) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := K) (L := N)).range) x))).toMul := by
  let H := commutator (N ≃ₐ[K] N)
  let E := commutatorFixedField (K := K) (N := N)
  letI : IsScalarTower K E N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional E N := FiniteDimensional.right K E N
  let eFix := finiteGaloisAbelianizationFixedFieldEquiv (K := K) (N := N)
  letI : IsAbelianGalois K E :=
    { is_comm.comm := by
        intro σ τ
        obtain ⟨a, rfl⟩ := eFix.surjective σ
        obtain ⟨b, rfl⟩ := eFix.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }
  let PE := finiteExtensionLocalPackage K E
  letI : ValuativeRel E := PE.valuativeRelE
  letI : TopologicalSpace E := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E := PE.localFieldE
  letI : ValuativeExtension K E := PE.valuativeExtensionKE
  letI : ValuativeExtension E N :=
    valuativeExtension_of_local_tower_general (K := K) (E := E) (M := N)
  letI : Algebra ℚ_[p] E :=
    ((algebraMap K E).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] E := FiniteDimensional.trans ℚ_[p] K E
  letI : ValuativeExtension ℚ_[p] E :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := E)

  let M := commutatorFixedFieldImageLayer (K := K) (N := N) i
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField H).val
  let e : E ≃ₐ[K] M.1 := j.equivFieldRange
  let eImage := finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
  let qN := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let yN := (finiteArtinAbelianizationQuotientAddEquiv
    (K := K) (N := N) p (Additive.ofMul qN)).toMul
  let qE := normQuotientTransition (K := K) (E := E) (M := N) qN
  let σE := (LocalFieldBasics.finiteArtinQuotientAddEquiv
    (K := K) (E := E) p (Additive.ofMul qE)).toMul

  have hDef := finiteArtinAbelianization_deflation
    (K := K) (E := E) (N := N) p qN
  have hDefMul := congrArg Additive.toMul hDef
  change Abelianization.of σE =
    Abelianization.map
      (towerAutHom (IntermediateField.fixedField H).val) yN at hDefMul
  have hFixMap := abelianization_of_fixedFieldEquiv_eq_map
    (K := K) (N := N) yN
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  have hσFix : σE = eFix yN :=
    (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).injective
      (hDefMul.trans hFixMap.symm)
  have hσE : σE = LocalFieldBasics.finiteArtinHom (K := K) (E := E) p x := by
    have hqE : qE =
        (QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := E)).range) x := by
      dsimp only [qE, qN]
      exact normQuotientTransition_mk (K := K) (E := E) (M := N) x
    rw [LocalFieldBasics.finiteArtinHom_apply]
    change (LocalFieldBasics.finiteArtinQuotientAddEquiv
      (K := K) (E := E) p (Additive.ofMul qE)).toMul = _
    rw [hqE]
  have hLayer := DFunLike.congr_fun
    (finiteLayerArtinHom_eq_algEquiv (K := K) (E := E) p M e) x
  apply eImage.injective
  rw [finiteGaloisAbelianizationImageEquiv_localArtinMap
    (K := K) (N := N) p i x]
  calc
    finiteLayerArtinHom (k := K) p M x =
        AlgEquiv.autCongr e
          (LocalFieldBasics.finiteArtinHom (K := K) (E := E) p x) := hLayer
    _ = AlgEquiv.autCongr e (eFix yN) :=
      congrArg (AlgEquiv.autCongr e) (hσE.symm.trans hσFix)
    _ = eImage yN := rfl

end SourceCoordinate

/-! ## Abelianized finite Artin coordinates over an arbitrary integer coefficient ring

`tateCohomology` pins the statements above to a base field in `Type 0`.  The companions below run
the same constructions over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any
universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **The norm-quotient, Nakayama, and abelianization coordinates for a general finite Galois
extension over an arbitrary integer coefficient ring.**  This is
`finiteArtinAbelianizationQuotientAddEquiv` for a base field in any universe. -/
noncomputable def finiteArtinAbelianizationQuotientAddEquivOfCoeff
    {K N : Type u} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeExtension K N]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] N] :
    Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) ≃+
      Additive (Abelianization (N ≃ₐ[K] N)) := by
  let eQ0 :
      Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) ≃+
        ↑(tateCohomology (galUnitsOfCoeff R K N) 0) :=
    (tate_zero_units_iso_normQuotientOfCoeff R
      (k := K) (L := N)).symm.toLinearEquiv.toAddEquiv
  let eNak :
      ↑(tateCohomology (galUnitsOfCoeff R K N) 0) ≃+
        ↑(tateCohomology
          (Rep.trivial R (N ≃ₐ[K] N) (ULift.{u} R)) (-2)) :=
    (tateNakayamaLocalGeneralIsoOfCoeff R K N p).symm.toLinearEquiv.toAddEquiv
  let eAb :
      ↑(tateCohomology
        (Rep.trivial R (N ≃ₐ[K] N) (ULift.{u} R)) (-2)) ≃+
        Additive (Abelianization (N ≃ₐ[K] N)) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral
  exact eQ0.trans (eNak.trans eAb)

/-- Degree-zero deflation sends inverse norm coordinates to transitioned coordinates, over an
arbitrary integer coefficient ring. -/
private theorem finiteArtinAbelianization_tateZeroUnitsDeflationOfCoeff_inv_normQuotient
    {K E N : Type u} [Field K] [Field E] [Field N]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra E N] [FiniteDimensional E N] [IsScalarTower K E N]
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :
    tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := N)
        ((tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)).inv
          (Additive.ofMul q)) =
      (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)).inv
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := N) q)) := by
  let eN := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)
  let eE := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)
  unfold tateZeroUnitsDeflationOfCoeff
  change eE.inv
      (normQuotientTransitionModuleOfCoeff R (K := K) (E := E) (M := N)
        (eN.hom (eN.inv (Additive.ofMul q)))) =
    eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := N) q))
  rw [eN.inv_hom_id_apply]
  rfl

section DeflationOfCoeff

variable {K E N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
  [ValuativeExtension K E]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [ValuativeExtension K N]
  [Algebra E N] [FiniteDimensional E N] [IsScalarTower K E N]

variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] N]
  [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K N]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
  [ValuativeExtension ℚ_[p] E] [ValuativeExtension ℚ_[p] N]

/-- **Finite Artin deflation from a general finite Galois roof to an abelian intermediate layer,
over an arbitrary integer coefficient ring.**  This is `finiteArtinAbelianization_deflation` for a
base field in any universe. -/
theorem finiteArtinAbelianizationOfCoeff_deflation
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :
    Additive.ofMul (Abelianization.of
      ((LocalFieldBasics.finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := N) q))).toMul)) =
      (Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom K E N))).toAdditive
      (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
        (K := K) (N := N) p (Additive.ofMul q)) := by
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  let i := IsScalarTower.toAlgHom K E N
  let eN := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)
  let eE := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)
  let nN := tateNakayamaLocalGeneralIsoOfCoeff R K N p
  let nE := tateNakayamaLocalGeneralIsoOfCoeff R K E p
  let aN := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := N ≃ₐ[K] N)
  let aE := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := E ≃ₐ[K] E)
  let xN := nN.inv (eN.inv (Additive.ofMul q))
  let xE := nE.inv (eE.inv (Additive.ofMul
    (normQuotientTransition (K := K) (E := E) (M := N) q)))
  have hNpoint := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaDimensionShift_tower R
      (K := K) (E := E) (M := N)) xN
  have hnN : nakayamaDimensionShift (galUnitsOfCoeff R K N)
      (fundamentalClassGeneralOfCoeff_of_localField R K N) xN =
      eN.inv (Additive.ofMul q) := by
    change nN.hom (nN.inv (eN.inv (Additive.ofMul q))) = _
    exact nN.inv_hom_id_apply _
  have hnE : nakayamaDimensionShift (galUnitsOfCoeff R K E)
      (fundamentalClassGeneralOfCoeff_of_localField R K E) xE =
      eE.inv (Additive.ofMul
        (normQuotientTransition (K := K) (E := E) (M := N) q)) := by
    change nE.hom (nE.inv (eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := N) q)))) = _
    exact nE.inv_hom_id_apply _
  have hx : tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xN = xE := by
    apply (ModuleCat.mono_iff_injective nE.hom).1 inferInstance
    change nakayamaDimensionShift (galUnitsOfCoeff R K E)
        (fundamentalClassGeneralOfCoeff_of_localField R K E)
        (tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xN) =
      nakayamaDimensionShift (galUnitsOfCoeff R K E)
        (fundamentalClassGeneralOfCoeff_of_localField R K E) xE
    rw [hnE]
    rw [← finiteArtinAbelianization_tateZeroUnitsDeflationOfCoeff_inv_normQuotient R
      (K := K) (E := E) (N := N) q]
    rw [← hnN]
    exact hNpoint
  have hAb : aE (tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xN) =
      (Abelianization.map (towerAutHom i)).toAdditive (aN xN) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral_map (towerAutHom i) xN
  have hCoord : aE xE =
      (Abelianization.map (towerAutHom i)).toAdditive (aN xN) :=
    (congrArg aE hx.symm).trans hAb
  change Additive.ofMul (Abelianization.of
      ((Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
        (aE xE).toMul)) =
    (Abelianization.map (towerAutHom i)).toAdditive (aN xN)
  rw [abelianization_of_equivOfComm_symm]
  exact hCoord

end DeflationOfCoeff

section SourceCoordinateOfCoeff

variable {K N : Type u} [Field K] [Field N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]

/-- After the image equivalence, the local Artin map over an arbitrary integer coefficient ring is
the image-layer Artin map. -/
private theorem finiteGaloisAbelianizationImageEquiv_localArtinMapOfCoeff
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K]
    (i : N →ₐ[K] AlgebraicClosure K) (x : Kˣ) :
    finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
        (absoluteFiniteGaloisAbelianizedCoordinate i
          (localArtinMapOfCoeff R (k := K) p x)) =
      finiteLayerArtinHomOfCoeff R (k := K) p
        (commutatorFixedFieldImageLayer (K := K) (N := N) i) x := by
  let M := commutatorFixedFieldImageLayer (K := K) (N := N) i
  letI : IsAbelianGalois K M.1 := M.2
  have hcoord := DFunLike.congr_fun
    (finiteGaloisAbelianizationImageEquiv_absoluteCoordinate
      (K := K) (N := N) i)
    (localArtinMapOfCoeff R (k := K) p x)
  change finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
      (absoluteFiniteGaloisAbelianizedCoordinate i
        (localArtinMapOfCoeff R (k := K) p x)) =
    finiteArtinAbelianizationLayerCoordinate M
      (localArtinMapOfCoeff R (k := K) p x) at hcoord
  rw [hcoord]
  change (limit.π
      (finiteAbelianGalFunctor (k := K) (K := AlgebraicClosure K) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := K)
          (localArtinMapOfCoeff R (k := K) p x)) =
    finiteLayerArtinHomOfCoeff R (k := K) p M x
  have hlim := DFunLike.congr_fun
    (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff R (k := K) p) x
  change absoluteAbelianizationToLimit (k := K)
      (localArtinMapOfCoeff R (k := K) p x) =
    finiteArtinConeLiftOfCoeff R (k := K) p x at hlim
  rw [hlim, finiteArtinConeLiftOfCoeff_π]
  rfl

/-- Finite Artin maps over an arbitrary integer coefficient ring are transported by an algebra
equivalence of their top fields. -/
private theorem finiteArtinHomOfCoeff_algEquiv
    {K E U : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    [Algebra K U] [FiniteDimensional K U] [IsAbelianGalois K U]
    [ValuativeExtension K U]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] U]
    [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K U]
    [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    [ValuativeExtension ℚ_[p] U]
    (e : E ≃ₐ[K] U) :
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p) =
      LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := U) p := by
  letI : FiniteDimensional ℚ_[p] E :=
    FiniteDimensional.trans ℚ_[p] K E
  letI : FiniteDimensional ℚ_[p] U :=
    FiniteDimensional.trans ℚ_[p] K U
  letI : Algebra E U := RingHom.toAlgebra e.toRingEquiv.toRingHom
  letI : IsScalarTower K E U :=
    IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  letI : FiniteDimensional E U := Module.Finite.right K E U
  have hφ :
      compositumRestrictionHom (k := K) (L := K) (U := E) (M := U) =
        (AlgEquiv.autCongr e.symm).toMonoidHom := by
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro x
    apply e.injective
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      AlgEquiv.autCongr_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply,
      AlgEquiv.apply_symm_apply]
    exact (MulSemiringAction.toAlgEquiv K U σ).restrictNormal_commutes E x
  apply MonoidHom.ext
  intro x
  apply (AlgEquiv.autCongr e.symm).injective
  change (AlgEquiv.autCongr e).symm
      ((AlgEquiv.autCongr e)
        (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p x)) =
    (AlgEquiv.autCongr e).symm
      (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := U) p x)
  rw [MulEquiv.symm_apply_apply]
  rw [AlgEquiv.autCongr_symm]
  have hcross := DFunLike.congr_fun
    (finiteArtinOfCoeff_cross_restrict R
      (K := K) (L := K) (U := E) (W := U) p) x
  change compositumRestrictionHom (k := K) (L := K) (U := E) (M := U)
      (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := U) p x) =
    LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p
      (fieldNormUnits (k := K) (L := K) x) at hcross
  have hnorm : fieldNormUnits (k := K) (L := K) x = x := by
    apply Units.ext
    change Algebra.norm K (x : K) = (x : K)
    rw [Algebra.norm_self]
    rfl
  calc
    LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p x =
        LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p
          (fieldNormUnits (k := K) (L := K) x) :=
      congrArg (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p)
        hnorm.symm
    _ = compositumRestrictionHom (k := K) (L := K) (U := E) (M := U)
        (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := U) p x) :=
      hcross.symm
    _ = (AlgEquiv.autCongr e.symm)
        (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := U) p x) :=
      DFunLike.congr_fun hφ _

/-- The finite-layer Artin map over an arbitrary integer coefficient ring is transported by an
algebra equivalence from a field carrying the same canonical local-field package. -/
private theorem finiteLayerArtinHomOfCoeff_eq_algEquiv
    {K E : Type u}
    [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (M : FiniteAbelianIntermediateField K (AlgebraicClosure K))
    (e : E ≃ₐ[K] M.1) :
    finiteLayerArtinHomOfCoeff R (k := K) p M =
      (AlgEquiv.autCongr e).toMonoidHom.comp
        (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p) := by
  let P := finiteExtensionLocalPackage K M.1
  letI : ValuativeRel M.1 := P.valuativeRelE
  letI : TopologicalSpace M.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := P.localFieldE
  letI : ValuativeExtension K M.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois K M.1 := M.2
  letI : IsScalarTower ℚ_[p] K M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] K M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := M.1)
  change LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := M.1) p = _
  exact (finiteArtinHomOfCoeff_algEquiv R
    (K := K) (E := E) (U := M.1) p e).symm

/-- **The finite-Galois source coordinate of the absolute local Artin map over an arbitrary
integer coefficient ring.**  This is
`localArtinMap_finiteGaloisAbelianizationCoordinate` for a base field in any universe. -/
theorem localArtinMapOfCoeff_finiteGaloisAbelianizationCoordinate
    {K N : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [ValuativeExtension K N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] N]
    (i : N →ₐ[K] AlgebraicClosure K) (x : Kˣ) :
    absoluteFiniteGaloisAbelianizedCoordinate i
        (localArtinMapOfCoeff R (k := K) p x) =
      (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
        (K := K) (N := N) p
        (Additive.ofMul
          ((QuotientGroup.mk'
            (fieldNormUnits (k := K) (L := N)).range) x))).toMul := by
  let H := commutator (N ≃ₐ[K] N)
  let E := commutatorFixedField (K := K) (N := N)
  letI : IsScalarTower K E N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional E N := FiniteDimensional.right K E N
  let eFix := finiteGaloisAbelianizationFixedFieldEquiv (K := K) (N := N)
  letI : IsAbelianGalois K E :=
    { is_comm.comm := by
        intro σ τ
        obtain ⟨a, rfl⟩ := eFix.surjective σ
        obtain ⟨b, rfl⟩ := eFix.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }
  let PE := finiteExtensionLocalPackage K E
  letI : ValuativeRel E := PE.valuativeRelE
  letI : TopologicalSpace E := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E := PE.localFieldE
  letI : ValuativeExtension K E := PE.valuativeExtensionKE
  letI : ValuativeExtension E N :=
    valuativeExtension_of_local_tower_general (K := K) (E := E) (M := N)
  letI : Algebra ℚ_[p] E :=
    ((algebraMap K E).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] E := FiniteDimensional.trans ℚ_[p] K E
  letI : ValuativeExtension ℚ_[p] E :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := E)
  let M := commutatorFixedFieldImageLayer (K := K) (N := N) i
  let j : E →ₐ[K] AlgebraicClosure K :=
    i.comp (IntermediateField.fixedField H).val
  let e : E ≃ₐ[K] M.1 := j.equivFieldRange
  let eImage := finiteGaloisAbelianizationImageEquiv (K := K) (N := N) i
  let qN := (QuotientGroup.mk'
    (fieldNormUnits (k := K) (L := N)).range) x
  let yN := (finiteArtinAbelianizationQuotientAddEquivOfCoeff R
    (K := K) (N := N) p (Additive.ofMul qN)).toMul
  let qE := normQuotientTransition (K := K) (E := E) (M := N) qN
  let σE := (LocalFieldBasics.finiteArtinQuotientAddEquivOfCoeff R
    (K := K) (E := E) p (Additive.ofMul qE)).toMul
  have hDef := finiteArtinAbelianizationOfCoeff_deflation R
    (K := K) (E := E) (N := N) p qN
  have hDefMul := congrArg Additive.toMul hDef
  change Abelianization.of σE =
    Abelianization.map
      (towerAutHom (IntermediateField.fixedField H).val) yN at hDefMul
  have hFixMap := abelianization_of_fixedFieldEquiv_eq_map
    (K := K) (N := N) yN
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  have hσFix : σE = eFix yN :=
    (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).injective
      (hDefMul.trans hFixMap.symm)
  have hσE : σE =
      LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p x := by
    have hqE : qE =
        (QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := E)).range) x := by
      dsimp only [qE, qN]
      exact normQuotientTransition_mk (K := K) (E := E) (M := N) x
    rw [LocalFieldBasics.finiteArtinHomOfCoeff_apply]
    change (LocalFieldBasics.finiteArtinQuotientAddEquivOfCoeff R
      (K := K) (E := E) p (Additive.ofMul qE)).toMul = _
    rw [hqE]
  have hLayer := DFunLike.congr_fun
    (finiteLayerArtinHomOfCoeff_eq_algEquiv R (K := K) (E := E) p M e) x
  apply eImage.injective
  rw [finiteGaloisAbelianizationImageEquiv_localArtinMapOfCoeff R
    (K := K) (N := N) p i x]
  calc
    finiteLayerArtinHomOfCoeff R (k := K) p M x =
        AlgEquiv.autCongr e
          (LocalFieldBasics.finiteArtinHomOfCoeff R (K := K) (E := E) p x) :=
      hLayer
    _ = AlgEquiv.autCongr e (eFix yN) :=
      congrArg (AlgEquiv.autCongr e) (hσE.symm.trans hσFix)
    _ = eImage yN := rfl

end SourceCoordinateOfCoeff

end OfCoeff

/-- **一般有限 Galois 層の norm 剰余同型（乗法形）**:
`Kˣ ⧸ N_{N/K}(Nˣ) ≃* Gal(N/K)^ab`。norm limitation により一般有限 Galois 拡大の
ノルム剰余はアーベル化 Galois 群を回復する（Additive 座標
`finiteArtinAbelianizationQuotientAddEquiv` の乗法的再包装）。 -/
noncomputable def finiteArtinAbelianizationQuotientMulEquiv
    {K N : Type} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeExtension K N]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] N] :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) ≃*
      Abelianization (N ≃ₐ[K] N) where
  toFun x :=
    ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p)
      (Additive.ofMul x)).toMul
  invFun σ :=
    ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p).symm
      (Additive.ofMul σ)).toMul
  left_inv x :=
    congrArg Additive.toMul
      ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p).symm_apply_apply
        (Additive.ofMul x))
  right_inv σ :=
    congrArg Additive.toMul
      ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p).apply_symm_apply
        (Additive.ofMul σ))
  map_mul' x y :=
    congrArg Additive.toMul
      ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p).map_add
        (Additive.ofMul x) (Additive.ofMul y))

/-- 乗法形と Additive 座標の整合（定義的等式）。 -/
theorem finiteArtinAbelianizationQuotientMulEquiv_apply
    {K N : Type} [Field K] [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeExtension K N]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K N]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] N]
    (x : Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :
    finiteArtinAbelianizationQuotientMulEquiv (K := K) (N := N) p x =
      ((finiteArtinAbelianizationQuotientAddEquiv (K := K) (N := N) p)
        (Additive.ofMul x)).toMul := rfl
end LocalFieldBasics
