import Otriangle.LFB.GaloisAction.FiniteArtinNaturalityEndpoints
import Otriangle.LFB.GaloisAction.TowerQuotientUnits
import Otriangle.LFB.Tate.AkizukiWittDescent

/-!
# Akizuki--Witt naturality of the Nakayama cocycle map

This module proves that the explicit Nakayama cocycle map respects Akizuki--Witt
descent along a finite Galois tower.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-- A finite-index subgroup of a finite group has a finite quotient. -/
noncomputable local instance nakayamaAwQuotientFintype
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) : Fintype (G ⧸ N) :=
  N.fintypeQuotientOfFiniteIndex

/-- Compatible invariant representatives define matching lower and deflated upper Tate classes. -/
private theorem towerTateH0_of_representatives
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (xM : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnits K M)).g))
    (xE : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnits K E)).g))
    (hcarrier :
      Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
          (show Additive Eˣ from xE.1).toMul =
        (show Additive Mˣ from xM.1).toMul) :
    Rep.TateLowDegree.tateH0π (galUnits K E) xE =
      tateZeroUnitsDeflation (K := K) (E := E) (M := M)
        (Rep.TateLowDegree.tateH0π (galUnits K M) xM) := by
  apply (ModuleCat.mono_iff_injective
    (tate_zero_units_iso_normQuotient (k := K) (L := E)).hom).1 inferInstance
  rw [tateZeroUnitsDeflation_normQuotient]
  obtain ⟨uE, huE, hcoordE⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_rep (k := K) (L := E) xE
  obtain ⟨uM, huM, hcoordM⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_rep (k := K) (L := M) xM
  rw [hcoordE, hcoordM]
  have hu : uE = uM := by
    apply Units.ext
    apply (algebraMap K M).injective
    have huE' := congrArg
      (Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom) huE
    calc
      algebraMap K M (uE : K) =
          IsScalarTower.toAlgHom K E M (algebraMap K E (uE : K)) :=
        IsScalarTower.algebraMap_apply K E M (uE : K)
      _ =
          ((Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
            (Units.map (algebraMap K E).toMonoidHom uE) : Mˣ) : M) := rfl
      _ = ((Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
          (show Additive Eˣ from xE.1).toMul : Mˣ) : M) := by
        rw [huE']
      _ = ((show Additive Mˣ from xM.1).toMul : M) := by
        exact congrArg Units.val hcarrier
      _ = algebraMap K M (uM : K) := by
        exact congrArg Units.val huM.symm
  subst uM
  change Additive.ofMul
      ((QuotientGroup.mk'
        (fieldNormUnits (k := K) (L := E)).range) uE) =
    Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M)
        ((QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := M)).range) uE))
  rw [normQuotientTransition_mk]

/-- Transporting a quotient Nakayama sum along the tower coefficient isomorphism
gives the corresponding lower Nakayama sum. -/
private theorem nakayamaCocycleSum_mapIso
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (cE : groupCohomology.cocycles₂ (galUnits K E))
    (q : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) :
    (towerQuotientUnitsRepIso i).hom.hom
        (nakayamaCocycleSum
          ((galUnits K M).quotientToInvariants (towerAutHom i).ker)
          (groupCohomology.mapCocycles₂
            (towerAutQuotientEquiv i).toMonoidHom
            (towerQuotientUnitsRepIso i).inv cE) q) =
      nakayamaCocycleSum (galUnits K E) cE
        (towerAutQuotientEquiv i q) := by
  rw [nakayamaCocycleSum, nakayamaCocycleSum, map_sum]
  change (∑ h : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker,
      (towerQuotientUnitsRepIso i).hom.hom
        ((towerQuotientUnitsRepIso i).inv.hom
          (cE (towerAutQuotientEquiv i h,
            towerAutQuotientEquiv i q)))) =
    ∑ h : E ≃ₐ[K] E, cE (h, towerAutQuotientEquiv i q)
  calc
    _ = ∑ h : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker,
        cE (towerAutQuotientEquiv i h, towerAutQuotientEquiv i q) := by
      apply Finset.sum_congr rfl
      intro h _
      exact Rep.hom_inv_apply
        (A := ((galUnits K M).quotientToInvariants (towerAutHom i).ker))
        (B := Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnits K E))
        (towerQuotientUnitsRepIso i) _
    _ = _ := Equiv.sum_comp (towerAutQuotientEquiv i).toEquiv
      (fun h : E ≃ₐ[K] E => cE (h, towerAutQuotientEquiv i q))

/-- The explicit Nakayama cocycle map respects Akizuki--Witt descent in a finite Galois tower. -/
theorem nakayamaCocycleMap_tower_aw₂
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (cM : groupCohomology.cocycles₂ (galUnits K M))
    (hcM : IsAkizukiWittAdmissible (galUnits K M)
      (towerAutHom (IsScalarTower.toAlgHom K E M)).ker cM)
    (cE : groupCohomology.cocycles₂ (galUnits K E))
    (hAW :
      aw₂ (galUnits K M)
          (towerAutHom (IsScalarTower.toAlgHom K E M)).ker cM hcM =
        groupCohomology.mapCocycles₂
          (towerAutQuotientEquiv
            (IsScalarTower.toAlgHom K E M)).toMonoidHom
          (towerQuotientUnitsRepIso
            (IsScalarTower.toAlgHom K E M)).inv cE) :
    ∀ a : Additive (Abelianization (M ≃ₐ[K] M)),
      nakayamaCocycleMap (galUnits K E) cE
          ((Abelianization.map
            (towerAutHom (IsScalarTower.toAlgHom K E M))).toAdditive a) =
        tateZeroUnitsDeflation (K := K) (E := E) (M := M)
          (nakayamaCocycleMap (galUnits K M) cM a) := by
  intro a
  induction a using Additive.rec with
  | ofMul a =>
      refine QuotientGroup.induction_on a ?_
      intro g
      change nakayamaCocycleMap (galUnits K E) cE
          (Additive.ofMul (Abelianization.of
            (towerAutHom (IsScalarTower.toAlgHom K E M) g))) =
        tateZeroUnitsDeflation (K := K) (E := E) (M := M)
          (nakayamaCocycleMap (galUnits K M) cM
            (Additive.ofMul (Abelianization.of g)))
      let i := IsScalarTower.toAlgHom K E M
      let A := galUnits K M
      let N := (towerAutHom i).ker
      let AQ := A.quotientToInvariants N
      let B := galUnits K E
      let eG := towerAutQuotientEquiv i
      let eRep := towerQuotientUnitsRepIso i
      let cQ := aw₂ A N cM hcM
      let qg := QuotientGroup.mk' N g
      let sM : AQ :=
        ⟨nakayamaCocycleSum A cM g,
          fun n => nakayamaCocycleSum_mem_invariants A cM g
            (n : M ≃ₐ[K] M)⟩
      let sMInv : AQ.ρ.invariants := by
        refine ⟨sM, ?_⟩
        intro q
        refine QuotientGroup.induction_on q ?_
        intro h
        apply Subtype.ext
        exact nakayamaCocycleSum_mem_invariants A cM g h
      let xM : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 A).g) :=
        ⟨nakayamaCocycleSum A cM g, by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact nakayamaCocycleSum_mem_invariants A cM g⟩
      let xS : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 B).g) :=
        ⟨eRep.hom.hom sM, by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          intro h
          rw [← eG.apply_symm_apply h]
          change (Rep.res eG.toMonoidHom B).ρ (eG.symm h)
              (eRep.hom.hom sM) = eRep.hom.hom sM
          rw [← Rep.hom_comm_apply eRep.hom]
          exact congrArg eRep.hom.hom (sMInv.2 (eG.symm h))⟩
      let xE : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 B).g) :=
        ⟨nakayamaCocycleSum B cE (towerAutHom i g), by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact nakayamaCocycleSum_mem_invariants B cE (towerAutHom i g)⟩
      let hPair := isAkizukiWitt₂Pair_aw₂ A N cM hcM
      let zQ : AQ :=
        akizukiWittKernelSumInvariant A N cM cQ hPair g
      let zE : B := eRep.hom.hom zQ
      have hnormQ :
          (Rep.norm AQ).hom zQ =
            sM - nakayamaCocycleSum AQ cQ qg := by
        exact nakayamaCocycleSum_sub_aw₂_eq_norm A N cM cQ hPair g
      have hnormReindex :
          (Rep.norm B).hom zE =
            (Rep.norm (Rep.res eG.toMonoidHom B)).hom zE := by
        rw [Rep.norm_apply, Rep.norm_apply]
        simp only [Representation.norm, LinearMap.sum_apply]
        exact (Equiv.sum_comp eG.toEquiv
          (fun h : E ≃ₐ[K] E => B.ρ h zE)).symm
      have hnormE :
          (Rep.norm B).hom zE =
            eRep.hom.hom sM -
              nakayamaCocycleSum B cE (towerAutHom i g) := by
        calc
          (Rep.norm B).hom zE =
              (Rep.norm (Rep.res eG.toMonoidHom B)).hom zE :=
            hnormReindex
          _ = eRep.hom.hom ((Rep.norm AQ).hom zQ) :=
            congrArg (fun q : AQ ⟶ Rep.res eG.toMonoidHom B => q.hom zQ)
              (Rep.norm_comm eRep.hom)
          _ = eRep.hom.hom
              (sM - nakayamaCocycleSum AQ cQ qg) := by
            rw [hnormQ]
          _ = eRep.hom.hom sM -
              eRep.hom.hom (nakayamaCocycleSum AQ cQ qg) := by
            rw [map_sub]
          _ = eRep.hom.hom sM -
              nakayamaCocycleSum B cE (towerAutHom i g) := by
            rw [show cQ =
              groupCohomology.mapCocycles₂ eG.toMonoidHom eRep.inv cE by
                exact hAW]
            rw [nakayamaCocycleSum_mapIso i cE qg]
            rfl
      have hclass :
          Rep.TateLowDegree.tateH0π B xS =
            Rep.TateLowDegree.tateH0π B xE := by
        rw [← sub_eq_zero, ← map_sub]
        apply (Rep.TateLowDegree.tateH0π_eq_zero_iff B (xS - xE)).2
        refine ⟨zE, ?_⟩
        change (Rep.norm B).hom zE =
          eRep.hom.hom sM -
            nakayamaCocycleSum B cE (towerAutHom i g)
        exact hnormE
      have hcarrier :
          Units.map i.toMonoidHom
              (show Additive Eˣ from xS.1).toMul =
            (show Additive Mˣ from xM.1).toMul := by
        exact towerQuotientUnitsRepIso_hom_toMul i sM
      have hendpoint :
          Rep.TateLowDegree.tateH0π B xS =
            tateZeroUnitsDeflation (K := K) (E := E) (M := M)
              (Rep.TateLowDegree.tateH0π A xM) :=
        towerTateH0_of_representatives xM xS hcarrier
      change Rep.TateLowDegree.tateH0π B xE =
        tateZeroUnitsDeflation (K := K) (E := E) (M := M)
          (Rep.TateLowDegree.tateH0π A xM)
      exact hclass.symm.trans hendpoint

/-! ## Akizuki--Witt naturality over an arbitrary integer coefficient ring -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Compatible invariant representatives define matching lower and deflated upper Tate classes,
over an arbitrary integer coefficient ring. -/
private theorem towerTateH0_of_representativesOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (xM : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R K M)).g))
    (xE : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R K E)).g))
    (hcarrier :
      Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
          (Additive.toMul (α := Eˣ) xE.1) =
        Additive.toMul (α := Mˣ) xM.1) :
    Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R K E) xE =
      tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
        (Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R K M) xM) := by
  apply (ModuleCat.mono_iff_injective
    (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := E)).hom).1 inferInstance
  rw [tateZeroUnitsDeflationOfCoeff_normQuotient]
  obtain ⟨uE, huE, hcoordE⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff R (k := K) (L := E) xE
  obtain ⟨uM, huM, hcoordM⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff R (k := K) (L := M) xM
  rw [hcoordE, hcoordM]
  have hu : uE = uM := by
    apply Units.ext
    apply (algebraMap K M).injective
    have huE' := congrArg
      (Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom) huE
    calc
      algebraMap K M (uE : K) =
          IsScalarTower.toAlgHom K E M (algebraMap K E (uE : K)) :=
        IsScalarTower.algebraMap_apply K E M (uE : K)
      _ =
          ((Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
            (Units.map (algebraMap K E).toMonoidHom uE) : Mˣ) : M) := rfl
      _ = ((Units.map (IsScalarTower.toAlgHom K E M).toMonoidHom
          (Additive.toMul (α := Eˣ) xE.1) : Mˣ) : M) := by
        rw [huE']
      _ = ((Additive.toMul (α := Mˣ) xM.1 : Mˣ) : M) := by
        exact congrArg Units.val hcarrier
      _ = algebraMap K M (uM : K) := by
        exact congrArg Units.val huM.symm
  subst hu
  change Additive.ofMul
      ((QuotientGroup.mk'
        (fieldNormUnits (k := K) (L := E)).range) uE) =
    Additive.ofMul
      (normQuotientTransition (K := K) (E := E) (M := M)
        ((QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := M)).range) uE))
  rw [normQuotientTransition_mk]

/-- Transporting a quotient Nakayama sum along the tower coefficient isomorphism gives the
corresponding lower Nakayama sum, over an arbitrary integer coefficient ring. -/
private theorem nakayamaCocycleSum_mapIsoOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (cE : groupCohomology.cocycles₂ (galUnitsOfCoeff R K E))
    (q : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) :
    (towerQuotientUnitsRepIsoOfCoeff R i).hom.hom
        (nakayamaCocycleSum
          ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker)
          (groupCohomology.mapCocycles₂
            (towerAutQuotientEquiv i).toMonoidHom
            (towerQuotientUnitsRepIsoOfCoeff R i).inv cE) q) =
      nakayamaCocycleSum (galUnitsOfCoeff R K E) cE
        (towerAutQuotientEquiv i q) := by
  rw [nakayamaCocycleSum, nakayamaCocycleSum, map_sum]
  change (∑ h : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker,
      (towerQuotientUnitsRepIsoOfCoeff R i).hom.hom
        ((towerQuotientUnitsRepIsoOfCoeff R i).inv.hom
          (cE (towerAutQuotientEquiv i h,
            towerAutQuotientEquiv i q)))) =
    ∑ h : E ≃ₐ[K] E, cE (h, towerAutQuotientEquiv i q)
  calc
    _ = ∑ h : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker,
        cE (towerAutQuotientEquiv i h, towerAutQuotientEquiv i q) := by
      apply Finset.sum_congr rfl
      intro h _
      exact Rep.hom_inv_apply
        (A := ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker))
        (B := Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnitsOfCoeff R K E))
        (towerQuotientUnitsRepIsoOfCoeff R i) _
    _ = _ := Equiv.sum_comp (towerAutQuotientEquiv i).toEquiv
      (fun h : E ≃ₐ[K] E => cE (h, towerAutQuotientEquiv i q))

/-- **The explicit Nakayama cocycle map respects Akizuki--Witt descent in a finite Galois tower**,
over an arbitrary integer coefficient ring.  This is `nakayamaCocycleMap_tower_aw₂` for a base
field in any universe. -/
theorem nakayamaCocycleMap_tower_aw₂OfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M]
    (cM : groupCohomology.cocycles₂ (galUnitsOfCoeff R K M))
    (hcM : IsAkizukiWittAdmissible (galUnitsOfCoeff R K M)
      (towerAutHom (IsScalarTower.toAlgHom K E M)).ker cM)
    (cE : groupCohomology.cocycles₂ (galUnitsOfCoeff R K E))
    (hAW :
      aw₂ (galUnitsOfCoeff R K M)
          (towerAutHom (IsScalarTower.toAlgHom K E M)).ker cM hcM =
        groupCohomology.mapCocycles₂
          (towerAutQuotientEquiv
            (IsScalarTower.toAlgHom K E M)).toMonoidHom
          (towerQuotientUnitsRepIsoOfCoeff R
            (IsScalarTower.toAlgHom K E M)).inv cE) :
    ∀ a : Additive (Abelianization (M ≃ₐ[K] M)),
      nakayamaCocycleMap (galUnitsOfCoeff R K E) cE
          ((Abelianization.map
            (towerAutHom (IsScalarTower.toAlgHom K E M))).toAdditive a) =
        tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
          (nakayamaCocycleMap (galUnitsOfCoeff R K M) cM a) := by
  intro a
  induction a using Additive.rec with
  | ofMul a =>
      refine QuotientGroup.induction_on a ?_
      intro g
      change nakayamaCocycleMap (galUnitsOfCoeff R K E) cE
          (Additive.ofMul (Abelianization.of
            (towerAutHom (IsScalarTower.toAlgHom K E M) g))) =
        tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
          (nakayamaCocycleMap (galUnitsOfCoeff R K M) cM
            (Additive.ofMul (Abelianization.of g)))
      let i := IsScalarTower.toAlgHom K E M
      let A := galUnitsOfCoeff R K M
      let N := (towerAutHom i).ker
      let AQ := A.quotientToInvariants N
      let B := galUnitsOfCoeff R K E
      let eG := towerAutQuotientEquiv i
      let eRep := towerQuotientUnitsRepIsoOfCoeff R i
      let cQ := aw₂ A N cM hcM
      let qg := QuotientGroup.mk' N g
      let sM : AQ :=
        ⟨nakayamaCocycleSum A cM g,
          fun n => nakayamaCocycleSum_mem_invariants A cM g
            (n : M ≃ₐ[K] M)⟩
      let sMInv : AQ.ρ.invariants := by
        refine ⟨sM, ?_⟩
        intro q
        refine QuotientGroup.induction_on q ?_
        intro h
        apply Subtype.ext
        exact nakayamaCocycleSum_mem_invariants A cM g h
      let xM : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 A).g) :=
        ⟨nakayamaCocycleSum A cM g, by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact nakayamaCocycleSum_mem_invariants A cM g⟩
      let xS : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 B).g) :=
        ⟨eRep.hom.hom sM, by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          intro h
          rw [← eG.apply_symm_apply h]
          change (Rep.res eG.toMonoidHom B).ρ (eG.symm h)
              (eRep.hom.hom sM) = eRep.hom.hom sM
          rw [← Rep.hom_comm_apply eRep.hom]
          exact congrArg eRep.hom.hom (sMInv.2 (eG.symm h))⟩
      let xE : LinearMap.ker
          (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 B).g) :=
        ⟨nakayamaCocycleSum B cE (towerAutHom i g), by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact nakayamaCocycleSum_mem_invariants B cE (towerAutHom i g)⟩
      let hPair := isAkizukiWitt₂Pair_aw₂ A N cM hcM
      let zQ : AQ :=
        akizukiWittKernelSumInvariant A N cM cQ hPair g
      let zE : B := eRep.hom.hom zQ
      have hnormQ :
          (Rep.norm AQ).hom zQ =
            sM - nakayamaCocycleSum AQ cQ qg := by
        exact nakayamaCocycleSum_sub_aw₂_eq_norm A N cM cQ hPair g
      have hnormReindex :
          (Rep.norm B).hom zE =
            (Rep.norm (Rep.res eG.toMonoidHom B)).hom zE := by
        rw [Rep.norm_apply, Rep.norm_apply]
        simp only [Representation.norm, LinearMap.sum_apply]
        exact (Equiv.sum_comp eG.toEquiv
          (fun h : E ≃ₐ[K] E => B.ρ h zE)).symm
      have hnormE :
          (Rep.norm B).hom zE =
            eRep.hom.hom sM -
              nakayamaCocycleSum B cE (towerAutHom i g) := by
        calc
          (Rep.norm B).hom zE =
              (Rep.norm (Rep.res eG.toMonoidHom B)).hom zE :=
            hnormReindex
          _ = eRep.hom.hom ((Rep.norm AQ).hom zQ) :=
            congrArg (fun q : AQ ⟶ Rep.res eG.toMonoidHom B => q.hom zQ)
              (Rep.norm_comm eRep.hom)
          _ = eRep.hom.hom
              (sM - nakayamaCocycleSum AQ cQ qg) := by
            rw [hnormQ]
          _ = eRep.hom.hom sM -
              eRep.hom.hom (nakayamaCocycleSum AQ cQ qg) := by
            rw [map_sub]
          _ = eRep.hom.hom sM -
              nakayamaCocycleSum B cE (towerAutHom i g) := by
            rw [show cQ =
              groupCohomology.mapCocycles₂ eG.toMonoidHom eRep.inv cE by
                exact hAW]
            rw [nakayamaCocycleSum_mapIsoOfCoeff R i cE qg]
            rfl
      have hclass :
          Rep.TateLowDegree.tateH0π B xS =
            Rep.TateLowDegree.tateH0π B xE := by
        rw [← sub_eq_zero, ← map_sub]
        apply (Rep.TateLowDegree.tateH0π_eq_zero_iff B (xS - xE)).2
        refine ⟨zE, ?_⟩
        change (Rep.norm B).hom zE =
          eRep.hom.hom sM -
            nakayamaCocycleSum B cE (towerAutHom i g)
        exact hnormE
      have hcarrier :
          Units.map i.toMonoidHom
              (Additive.toMul (α := Eˣ) xS.1) =
            Additive.toMul (α := Mˣ) xM.1 := by
        exact towerQuotientUnitsRepIsoOfCoeff_hom_toMul R i sM
      have hendpoint :
          Rep.TateLowDegree.tateH0π B xS =
            tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
              (Rep.TateLowDegree.tateH0π A xM) :=
        towerTateH0_of_representativesOfCoeff R xM xS hcarrier
      change Rep.TateLowDegree.tateH0π B xE =
        tateZeroUnitsDeflationOfCoeff R (K := K) (E := E) (M := M)
          (Rep.TateLowDegree.tateH0π A xM)
      exact hclass.symm.trans hendpoint

end OfCoeff

end LocalFieldBasics
