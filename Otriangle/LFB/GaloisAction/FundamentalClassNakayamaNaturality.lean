import Otriangle.LFB.GaloisAction.FundamentalClassAkizukiWitt
import Otriangle.LFB.GaloisAction.NakayamaAkizukiWitt
import Otriangle.LFB.Tate.AkizukiWittSpecified
import Otriangle.LFB.Tate.NakayamaDimensionShift
import Otriangle.LFB.Tate.NakayamaNaturalityEndpoints
import Otriangle.LFB.Tate.NakayamaRepresentative

/-!
# Naturality of the fundamental-class Nakayama map

This module proves that the explicit Nakayama map and the corresponding class-module dimension
shift for the canonical general fundamental class are natural in a finite Galois tower.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

/-- The quotient of a finite group by a subgroup is finite. -/
noncomputable local instance fundamentalClassNakayamaQuotientFintype
    {G : Type} [Group G] [Fintype G] (N : Subgroup G) : Fintype (G ⧸ N) :=
  N.fintypeQuotientOfFiniteIndex

/-- The Nakayama map of the canonical fundamental class is natural in a finite Galois tower. -/
theorem fundamentalClassGeneral_nakayamaMap_tower
    {K E M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
    [FiniteDimensional ℚ_[p] M] [ValuativeExtension ℚ_[p] M] :
    let i := IsScalarTower.toAlgHom K E M
    let uM := fundamentalClassGeneral (k := K) (L := M) p
    let uE := fundamentalClassGeneral (k := K) (L := E) p
    tateMinusTwoTrivialMap (towerAutHom i) ≫ nakayamaMap (galUnits K E) uE =
      nakayamaMap (galUnits K M) uM ≫
        tateZeroUnitsDeflation (K := K) (E := E) (M := M) := by
  dsimp only
  let i := IsScalarTower.toAlgHom K E M
  let N := (towerAutHom i).ker
  let A := galUnits K M
  let B := galUnits K E
  let uM := fundamentalClassGeneral (k := K) (L := M) p
  let uE := fundamentalClassGeneral (k := K) (L := E) p
  let eM : tateCohomology A 2 ≅ groupCohomology.H2 A :=
    (TateCohomology.isoGroupCohomology 2).app A ≪≫
      eqToIso (by rfl)
  let eE : tateCohomology B 2 ≅ groupCohomology.H2 B :=
    (TateCohomology.isoGroupCohomology 2).app B ≪≫
      eqToIso (by rfl)
  let AQ := A.quotientToInvariants N
  obtain ⟨cE, hcE, hcEOne⟩ :=
    normalizedH2Representative_exists B (eE.hom uE)
  let cQ : groupCohomology.cocycles₂ AQ :=
    groupCohomology.mapCocycles₂
      (towerAutQuotientEquiv i).toMonoidHom
      (towerQuotientUnitsRepIso i).inv cE
  have hcQOne : cQ (1, 1) = 0 := by
    dsimp only [cQ]
    rw [groupCohomology.coe_mapCocycles₂]
    have hzero := congrArg
      (fun z => (towerQuotientUnitsRepIso i).inv.hom.toLinearMap z) hcEOne
    simpa [AQ, A, N, groupCohomology.cochainsMap₂] using hzero
  have hfund := fundamentalClassGeneral_awTateClass
    (K := K) (E := E) (M := M) p
  change (towerQuotientTateIso i).hom
      (awTateClass A N uM) = uE at hfund
  have hfundInv : (towerQuotientTateIso i).inv uE =
      awTateClass A N uM := by
    rw [← hfund]
    exact (towerQuotientTateIso i).hom_inv_id_apply _
  have hclassQ : groupCohomology.H2π AQ cQ =
      awClass A N (eM.hom uM) := by
    have hcQTransport : groupCohomology.H2π AQ cQ =
        (towerQuotientGroupCohomologyIso i).inv
          (groupCohomology.H2π B cE) := by
      symm
      unfold towerQuotientGroupCohomologyIso
      simp only [Iso.trans_inv, Functor.mapIso_inv]
      change (groupCohomology.map
          (towerAutQuotientEquiv i).toMonoidHom
          (𝟙 (Rep.res (towerAutQuotientEquiv i).toMonoidHom B)) 2 ≫
        groupCohomology.map
          (MonoidHom.id ((M ≃ₐ[K] M) ⧸ N))
          (towerQuotientUnitsRepIso i).inv 2)
          (groupCohomology.H2π B cE) = _
      rw [← groupCohomology.map_comp]
      simp only [Rep.res_id]
      have h := groupCohomology.H2π_comp_map
        (f := (towerAutQuotientEquiv i).toMonoidHom)
        (φ := (towerQuotientUnitsRepIso i).inv)
      exact ConcreteCategory.congr_hom h cE
    rw [hcQTransport, hcE]
    have hgroup := hfundInv
    unfold towerQuotientTateIso at hgroup
    unfold awTateClass at hgroup
    change ((TateCohomology.isoGroupCohomology 2).app AQ).inv
        ((towerQuotientGroupCohomologyIso i).inv
          (((TateCohomology.isoGroupCohomology 2).app B).hom uE)) =
      ((TateCohomology.isoGroupCohomology 2).app AQ).inv
        (awClass A N
          (((TateCohomology.isoGroupCohomology 2).app A).hom uM)) at hgroup
    have hinv : Function.Injective
        ((TateCohomology.isoGroupCohomology 2).app AQ).inv := by
      intro x y hxy
      have h := congrArg
        (fun z => ((TateCohomology.isoGroupCohomology 2).app AQ).hom z) hxy
      simpa only [Iso.inv_hom_id_apply] using h
    exact hinv hgroup
  obtain ⟨cM, hcM, hcMClass, _hcMOne, hcMAW⟩ :=
    specifiedAw₂Representative_exists A N (eM.hom uM) cQ hcQOne hclassQ
  have huE : eE.inv (groupCohomology.H2π B cE) = uE := by
    rw [hcE]
    exact eE.hom_inv_id_apply _
  have huM : eM.inv (groupCohomology.H2π A cM) = uM := by
    rw [hcMClass]
    exact eM.hom_inv_id_apply _
  have hEvalE (y : tateCohomology
      (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2)) :
      nakayamaMap B uE y =
        nakayamaCocycleMap B cE
          (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huE]
    change nakayamaMap B
        (((TateCohomology.isoGroupCohomology 2).app B).inv
          (groupCohomology.H2π B cE)) y = _
    exact nakayamaMap_apply_of_representative B cE y
  have hEvalM (y : tateCohomology
      (Rep.trivial ℤ (M ≃ₐ[K] M) (ULift.{0} ℤ)) (-2)) :
      nakayamaMap A uM y =
        nakayamaCocycleMap A cM
          (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huM]
    change nakayamaMap A
        (((TateCohomology.isoGroupCohomology 2).app A).inv
          (groupCohomology.H2π A cM)) y = _
    exact nakayamaMap_apply_of_representative A cM y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change nakayamaMap B uE (tateMinusTwoTrivialMap (towerAutHom i) x) =
    tateZeroUnitsDeflation (K := K) (E := E) (M := M)
      (nakayamaMap A uM x)
  rw [hEvalE, hEvalM,
    tateMinusTwoTrivialIsoAbelianization_map]
  exact nakayamaCocycleMap_tower_aw₂ cM hcM cE hcMAW
    (tateMinusTwoTrivialIsoAbelianization x)

/-- The canonical Nakayama dimension shift is natural in a finite Galois tower. -/
theorem fundamentalClassGeneral_nakayamaDimensionShift_tower
    {K E M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
    [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] K M]
    [FiniteDimensional ℚ_[p] M] [ValuativeExtension ℚ_[p] M] :
    let i := IsScalarTower.toAlgHom K E M
    let uM := fundamentalClassGeneral (k := K) (L := M) p
    let uE := fundamentalClassGeneral (k := K) (L := E) p
    tateMinusTwoTrivialMap (towerAutHom i) ≫
        nakayamaDimensionShift (galUnits K E) uE =
      nakayamaDimensionShift (galUnits K M) uM ≫
        tateZeroUnitsDeflation (K := K) (E := E) (M := M) := by
  dsimp only
  rw [← nakayamaMap_eq_dimensionShift,
    ← nakayamaMap_eq_dimensionShift]
  exact fundamentalClassGeneral_nakayamaMap_tower p

end LocalFieldBasics
