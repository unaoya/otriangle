import Otriangle.LFB.GaloisAction.FiniteArtin
import Otriangle.LFB.GaloisAction.FiniteArtinNaturalityEndpoints
import Otriangle.LFB.GaloisAction.FundamentalClassNakayamaNaturality
import Otriangle.LFB.Tate.NakayamaNaturalityEndpoints

/-!
# Naturality of finite Artin maps

This module proves that finite Artin maps commute with Galois restriction in finite abelian
towers.

## Main results

- `finiteArtin_norm_restrict`: finite Artin maps commute with restriction in an abelian tower.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- The standard equivalence from the abelianization of a commutative group is natural. -/
private theorem abelianization_equivOfComm_map
    {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (x : Abelianization G) :
    (Abelianization.equivOfComm (H := H)).symm
        (Abelianization.map f x) =
      f ((Abelianization.equivOfComm (H := G)).symm x) := by
  refine QuotientGroup.induction_on x ?_
  intro g
  rfl

/-- Degree-zero deflation sends an inverse norm-quotient coordinate to the transitioned inverse
coordinate. -/
private theorem tateZeroUnitsDeflation_inv_normQuotient
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range) :
    tateZeroUnitsDeflation (K := K) (E := E) (M := M)
        ((tate_zero_units_iso_normQuotient (k := K) (L := M)).inv
          (Additive.ofMul q)) =
      (tate_zero_units_iso_normQuotient (k := K) (L := E)).inv
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := M) q)) := by
  let eM := tate_zero_units_iso_normQuotient (k := K) (L := M)
  let eE := tate_zero_units_iso_normQuotient (k := K) (L := E)
  unfold tateZeroUnitsDeflation
  change eE.inv
      (normQuotientTransitionModule (K := K) (E := E) (M := M)
        (eM.hom (eM.inv (Additive.ofMul q)))) =
    eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M) q))
  rw [eM.inv_hom_id_apply]
  rfl

section FiniteArtinConsumer

variable {K E M : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
  [ValuativeExtension K E]
  [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M]
  [ValuativeExtension K M]
  [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]

variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K M]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] M]
  [ValuativeExtension ℚ_[p] E] [ValuativeExtension ℚ_[p] M]

/-- The canonical Nakayama square induces the corresponding finite-Artin quotient square. -/
private theorem finiteArtinQuotient_square
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range) :
    let i := IsScalarTower.toAlgHom K E M
    finiteArtinQuotientAddEquiv (K := K) (E := E) p
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := M) q)) =
      Additive.ofMul
        (towerAutHom i
          ((finiteArtinQuotientAddEquiv (K := K) (E := M) p
            (Additive.ofMul q)).toMul)) := by
  dsimp only
  letI : CommGroup (M ≃ₐ[K] M) :=
    { (inferInstance : Group (M ≃ₐ[K] M)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let i := IsScalarTower.toAlgHom K E M
  let eM := tate_zero_units_iso_normQuotient (k := K) (L := M)
  let eE := tate_zero_units_iso_normQuotient (k := K) (L := E)
  let nM := tateNakayamaLocalGeneralIso (k := K) (L := M) p
  let nE := tateNakayamaLocalGeneralIso (k := K) (L := E) p
  let aM := tateMinusTwoTrivialIsoAbelianization (G := M ≃ₐ[K] M)
  let aE := tateMinusTwoTrivialIsoAbelianization (G := E ≃ₐ[K] E)
  let xM := nM.inv (eM.inv (Additive.ofMul q))
  let xE := nE.inv (eE.inv (Additive.ofMul
    (normQuotientTransition (K := K) (E := E) (M := M) q)))
  have hNpoint := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaDimensionShift_tower
      (K := K) (E := E) (M := M) p) xM
  have hnM : nakayamaDimensionShift (galUnits K M)
      (fundamentalClassGeneral (k := K) (L := M) p) xM =
      eM.inv (Additive.ofMul q) := by
    change nM.hom (nM.inv (eM.inv (Additive.ofMul q))) = _
    exact nM.inv_hom_id_apply _
  have hnE : nakayamaDimensionShift (galUnits K E)
      (fundamentalClassGeneral (k := K) (L := E) p) xE =
      eE.inv (Additive.ofMul
        (normQuotientTransition (K := K) (E := E) (M := M) q)) := by
    change nE.hom (nE.inv (eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M) q)))) = _
    exact nE.inv_hom_id_apply _
  have hx : tateMinusTwoTrivialMap (towerAutHom i) xM = xE := by
    apply (ModuleCat.mono_iff_injective nE.hom).1 inferInstance
    change nakayamaDimensionShift (galUnits K E)
        (fundamentalClassGeneral (k := K) (L := E) p)
        (tateMinusTwoTrivialMap (towerAutHom i) xM) =
      nakayamaDimensionShift (galUnits K E)
        (fundamentalClassGeneral (k := K) (L := E) p) xE
    rw [hnE]
    rw [← tateZeroUnitsDeflation_inv_normQuotient
      (K := K) (E := E) (M := M) q]
    rw [← hnM]
    exact hNpoint
  change (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      (aE xE) =
    towerAutHom i
      ((Abelianization.equivOfComm (H := M ≃ₐ[K] M)).symm
        (aM xM))
  rw [← abelianization_equivOfComm_map]
  congr 1
  have hAb : aE (tateMinusTwoTrivialMap (towerAutHom i) xM) =
      (Abelianization.map (towerAutHom i)).toAdditive (aM xM) := by
    exact tateMinusTwoTrivialIsoAbelianization_map (towerAutHom i) xM
  exact (congrArg aE hx.symm).trans hAb

/-- Finite Artin maps commute with Galois restriction in a finite abelian tower. -/
theorem finiteArtin_norm_restrict :
    (AlgEquiv.restrictNormalHom E).comp
        (finiteArtinHom (K := K) (E := M) p) =
      finiteArtinHom (K := K) (E := E) p := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, finiteArtinHom_apply, finiteArtinHom_apply]
  rw [← towerAutHom_scalarTower_eq_restrictNormalHom
    (K := K) (E := E) (M := M)]
  have hq := finiteArtinQuotient_square
    (K := K) (E := E) (M := M) p
    ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := M)).range) x)
  rw [normQuotientTransition_mk] at hq
  simpa only [toMul_ofMul] using congrArg Additive.toMul hq.symm

end FiniteArtinConsumer

/-! ## Naturality of the finite Artin map over an arbitrary integer coefficient ring -/

section OfCoeffConsumer

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Degree-zero deflation in norm-quotient coordinates, over an arbitrary integer coefficient
ring. -/
private theorem tateZeroUnitsDeflationOfCoeff_inv_normQuotient
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range) :
    tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
        ((tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := M)).inv
          (Additive.ofMul q)) =
      (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)).inv
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := M) q)) := by
  let eM := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := M)
  let eE := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)
  unfold tateZeroUnitsDeflationOfCoeff
  change eE.inv
      (normQuotientTransitionModuleOfCoeff R (K := K) (E := E) (M := M)
        (eM.hom (eM.inv (Additive.ofMul q)))) =
    eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M) q))
  rw [eM.inv_hom_id_apply]
  rfl

variable {K E M : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
  [ValuativeExtension K E]
  [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M]
  [ValuativeExtension K M]
  [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]

variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [Algebra ℚ_[p] M]
  [IsScalarTower ℚ_[p] K E] [IsScalarTower ℚ_[p] K M]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] M]
  [ValuativeExtension ℚ_[p] E] [ValuativeExtension ℚ_[p] M]

/-- The canonical Nakayama square induces the corresponding finite-Artin quotient square, over an
arbitrary integer coefficient ring. -/
private theorem finiteArtinQuotient_squareOfCoeff
    (q : Kˣ ⧸ (fieldNormUnits (k := K) (L := M)).range) :
    let i := IsScalarTower.toAlgHom K E M
    finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
        (Additive.ofMul
          (normQuotientTransition (K := K) (E := E) (M := M) q)) =
      Additive.ofMul
        (towerAutHom i
          ((finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := M) p
            (Additive.ofMul q)).toMul)) := by
  dsimp only
  letI : CommGroup (M ≃ₐ[K] M) :=
    { (inferInstance : Group (M ≃ₐ[K] M)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let i := IsScalarTower.toAlgHom K E M
  let eM := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := M)
  let eE := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)
  let nM := tateNakayamaLocalGeneralIsoOfCoeff R K M p
  let nE := tateNakayamaLocalGeneralIsoOfCoeff R K E p
  let aM := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := M ≃ₐ[K] M)
  let aE := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := E ≃ₐ[K] E)
  let xM := nM.inv (eM.inv (Additive.ofMul q))
  let xE := nE.inv (eE.inv (Additive.ofMul
    (normQuotientTransition (K := K) (E := E) (M := M) q)))
  have hNpoint := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaDimensionShift_tower R
      (K := K) (E := E) (M := M)) xM
  have hnM : nakayamaDimensionShift (galUnitsOfCoeff R K M)
      (fundamentalClassGeneralOfCoeff_of_localField R K M) xM =
      eM.inv (Additive.ofMul q) := by
    change nM.hom (nM.inv (eM.inv (Additive.ofMul q))) = _
    exact nM.inv_hom_id_apply _
  have hnE : nakayamaDimensionShift (galUnitsOfCoeff R K E)
      (fundamentalClassGeneralOfCoeff_of_localField R K E) xE =
      eE.inv (Additive.ofMul
        (normQuotientTransition (K := K) (E := E) (M := M) q)) := by
    change nE.hom (nE.inv (eE.inv (Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M) q)))) = _
    exact nE.inv_hom_id_apply _
  have hx : tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xM = xE := by
    apply (ModuleCat.mono_iff_injective nE.hom).1 inferInstance
    change nakayamaDimensionShift (galUnitsOfCoeff R K E)
        (fundamentalClassGeneralOfCoeff_of_localField R K E)
        (tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xM) =
      nakayamaDimensionShift (galUnitsOfCoeff R K E)
        (fundamentalClassGeneralOfCoeff_of_localField R K E) xE
    rw [hnE]
    rw [← tateZeroUnitsDeflationOfCoeff_inv_normQuotient R
      (K := K) (E := E) (M := M) q]
    rw [← hnM]
    exact hNpoint
  change (Abelianization.equivOfComm (H := E ≃ₐ[K] E)).symm
      (aE xE) =
    towerAutHom i
      ((Abelianization.equivOfComm (H := M ≃ₐ[K] M)).symm
        (aM xM))
  rw [← abelianization_equivOfComm_map]
  congr 1
  have hAb : aE (tateMinusTwoTrivialMapGeneral (R := R) (towerAutHom i) xM) =
      (Abelianization.map (towerAutHom i)).toAdditive (aM xM) := by
    exact tateMinusTwoTrivialIsoAbelianizationGeneral_map (towerAutHom i) xM
  exact (congrArg aE hx.symm).trans hAb

/-- **Finite Artin maps over an arbitrary integer coefficient ring commute with Galois restriction
in a finite abelian tower.**  This is `finiteArtin_norm_restrict` for a base field in any
universe. -/
theorem finiteArtinOfCoeff_norm_restrict :
    (AlgEquiv.restrictNormalHom E).comp
        (finiteArtinHomOfCoeff R (K := K) (E := M) p) =
      finiteArtinHomOfCoeff R (K := K) (E := E) p := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, finiteArtinHomOfCoeff_apply, finiteArtinHomOfCoeff_apply]
  rw [← towerAutHom_scalarTower_eq_restrictNormalHom
    (K := K) (E := E) (M := M)]
  have hq := finiteArtinQuotient_squareOfCoeff R
    (K := K) (E := E) (M := M) p
    ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := M)).range) x)
  rw [normQuotientTransition_mk] at hq
  simpa only [toMul_ofMul] using congrArg Additive.toMul hq.symm

end OfCoeffConsumer

end LocalFieldBasics
