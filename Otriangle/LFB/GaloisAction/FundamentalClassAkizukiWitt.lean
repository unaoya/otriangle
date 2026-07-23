import Otriangle.LFB.Tate.AkizukiWittTate
import Otriangle.LFB.GaloisAction.TowerQuotientTate
import Otriangle.LFB.GaloisAction.FundamentalClassNaturality

/-!
# Akizuki--Witt compatibility of local fundamental classes

This module identifies Akizuki--Witt descent of the general fundamental class along a finite
local-field tower with the general fundamental class of the middle field.

## Main result

- `fundamentalClassGeneral_awTateClass`: the Akizuki--Witt image of the top fundamental class is
  the middle fundamental class in tower quotient coordinates.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

/-- The restriction kernel in a finite Galois tower has cardinality equal to the relative
degree of the top field over the middle field. -/
private theorem natCard_towerAutHom_ker_eq_finrank
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M] :
    Nat.card (towerAutHom (IsScalarTower.toAlgHom K E M)).ker =
      Module.finrank E M := by
  let i := IsScalarTower.toAlgHom K E M
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (towerAutHom i).ker
  have hquot := Nat.card_congr (towerAutQuotientEquiv i).toEquiv
  rw [IsGalois.card_aut_eq_finrank K M, hquot,
    IsGalois.card_aut_eq_finrank K E] at hc
  apply Nat.eq_of_mul_eq_mul_left
    (Module.finrank_pos (R := K) (M := E))
  calc
    Module.finrank K E * Nat.card (towerAutHom i).ker =
        Module.finrank K M := hc.symm
    _ = Module.finrank K E * Module.finrank E M :=
      (Module.finrank_mul_finrank K E M).symm

/-- Akizuki--Witt descent of the top general fundamental class in a finite local-field tower is
the middle general fundamental class. -/
theorem fundamentalClassGeneral_awTateClass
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
    (towerQuotientTateIso i).hom
        (awTateClass (galUnits K M) (towerAutHom i).ker
          (fundamentalClassGeneral (k := K) (L := M) p)) =
      fundamentalClassGeneral (k := K) (L := E) p := by
  dsimp only
  let i := IsScalarTower.toAlgHom K E M
  let N := (towerAutHom i).ker
  let uM := fundamentalClassGeneral (k := K) (L := M) p
  let uE := fundamentalClassGeneral (k := K) (L := E) p
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((M ≃ₐ[K] M) ⧸ N) := Fintype.ofFinite _
  change (towerQuotientTateIso i).hom
      (awTateClass (galUnits K M) N uM) = uE
  have hinv : Function.Injective (towerQuotientTateIso i).inv := by
    intro x y hxy
    have h := congrArg (fun z => (towerQuotientTateIso i).hom z) hxy
    simpa only [Iso.inv_hom_id_apply] using h
  apply hinv
  rw [(towerQuotientTateIso i).hom_inv_id_apply]
  apply (tateH2InfRes_units (k := K) (L := M) N).1
  rw [tateInfH2_awTateClass_eq_natCard_smul]
  have hcomp :
      ((towerQuotientTateIso i).inv ≫
        tateInfH2 (galUnits K M) N).hom.toAddMonoidHom uE =
      tateInfH2 (galUnits K M) N ((towerQuotientTateIso i).inv uE) := rfl
  rw [← hcomp]
  rw [towerQuotientTateInf_eq_unramifiedTateInf i]
  rw [fundamentalClassGeneral_tower_inflation p]
  rw [natCard_towerAutHom_ker_eq_finrank]

end LocalFieldBasics
