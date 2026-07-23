import Otriangle.LFB.Tate.Nakayama

/-!
# The raw degree minus two Nakayama generator

This file identifies the inverse image of an abelianization generator under
`tateMinusTwoTrivialIsoAbelianization` with its raw degree `-2` Tate cycle.
The raw coefficient is `+ ULift.up 1`; the private coefficient change used by
`nakayamaDimensionShift` subsequently sends it to `-1`.

This file stays over `ℤ` at `Type 0`: every statement concerns the trivial *integral*
representation and `tateMinusTwoTrivialIsoAbelianization`, which are fixed at integral
coefficients.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

namespace LocalFieldBasics

/-- The raw degree `-2` chain with coefficient `+ ULift.up 1` is a Tate cycle. -/
private lemma tateMinusTwoGenerator_raw_cycle
    {G : Type} [Group G] [Fintype G] (g : G) :
    (tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).d (-2) (-1)
        ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
          (Finsupp.single g (ULift.up 1))) = 0 := by
  change (inhomogeneousChains (Rep.trivial ℤ G (ULift.{0} ℤ))).d 1 0
      ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
        (Finsupp.single g (ULift.up 1))) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  simp

/-- The raw Tate generator maps to the standard degree-one group-homology generator. -/
private lemma tateMinusTwoGenerator_raw_to_H1
    {G : Type} [Group G] [Fintype G] (g : G)
    (hmn : (-2 : ℤ) = -(1 + 1 : ℕ)) :
    (TateCohomology.isoGroupHomology (-2) 1 hmn).hom.app
        (Rep.trivial ℤ G (ULift.{0} ℤ))
        ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).homologyπ (-2)
          ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
              (Finsupp.single g (ULift.up 1))) (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat ℤ) Ab).map
                ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).d (-2) (-1)))
                  ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                    (Finsupp.single g (ULift.up 1))) = 0
              exact tateMinusTwoGenerator_raw_cycle g))) =
      groupHomology.H1π (Rep.trivial ℤ G (ULift.{0} ℤ))
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
            (Finsupp.single g (ULift.up 1))) := by
  let M : Rep ℤ G := Rep.trivial ℤ G (ULift.{0} ℤ)
  let K := (tateComplexConnectData M).cochainComplex
  let q : K.cycles (-2) :=
    K.cyclesMk (i := -2)
      ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) (-1) (by simp)
      (by
        change ((forget₂ (ModuleCat ℤ) Ab).map (K.d (-2) (-1)))
          ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) = 0
        exact tateMinusTwoGenerator_raw_cycle g)
  simp only [TateCohomology.isoGroupHomology]
  change ((tateComplexConnectData (Rep.trivial ℤ G (ULift.{0} ℤ))).homologyIsoNeg
      1 (-2) hmn).hom (K.homologyπ (-2) q) = _
  dsimp only [CochainComplex.ConnectData.homologyIsoNeg, Iso.trans_hom,
    ShortComplex.homologyMapIso_hom]
  rw [Iso.trans_hom, Iso.symm_hom]
  rw [ConcreteCategory.comp_apply]
  have hResMorph := HomologicalComplex.homologyπ_restrictionHomologyIso_inv
    K (ComplexShape.embeddingUpIntLE (-1))
      (1 + 1) 1 (1 - 1) (by simp) (by simp)
      (i' := (-2 : ℤ) - 1) (j' := (-2 : ℤ)) (k' := (-2 : ℤ) + 1)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  have hRes := ConcreteCategory.congr_hom hResMorph q
  simp only [ConcreteCategory.comp_apply] at hRes
  dsimp only [K] at hRes ⊢
  rw [hRes]
  let r : (K.restriction (ComplexShape.embeddingUpIntLE (-1))).cycles 1 :=
    (K.restrictionCyclesIso (ComplexShape.embeddingUpIntLE (-1)) 1 (1 - 1)
      (j' := (-2 : ℤ)) (k' := (-1 : ℤ))
      (by simp) (by simp) (by simp) (by simp)).inv q
  change
    ((HomologicalComplex.homologyMapIso
      (tateComplexConnectData M).restrictionLEIso 1).hom)
        ((K.restriction (ComplexShape.embeddingUpIntLE (-1))).homologyπ 1 r) =
      groupHomology.H1π M
        ((groupHomology.cycles₁IsoOfIsTrivial M).inv
          (Finsupp.single g (ULift.up 1)))
  have hNatMorph := HomologicalComplex.homologyπ_naturality
    (i := 1) (tateComplexConnectData M).restrictionLEIso.hom
  have hNat := ConcreteCategory.congr_hom hNatMorph r
  simp only [ConcreteCategory.comp_apply] at hNat
  dsimp only [HomologicalComplex.homologyMapIso]
  rw [hNat]
  change
    (inhomogeneousChains M).homologyπ 1
        ((HomologicalComplex.cyclesMap
          (tateComplexConnectData M).restrictionLEIso.hom 1) r) =
      (inhomogeneousChains M).homologyπ 1
        ((groupHomology.isoCycles₁ M).inv
          ((groupHomology.cycles₁IsoOfIsTrivial M).inv
            (Finsupp.single g (ULift.up 1))))
  congr 1
  apply (ModuleCat.mono_iff_injective <|
    (inhomogeneousChains M).iCycles 1).1 inferInstance
  have hCycleMap := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      (i := 1) (tateComplexConnectData M).restrictionLEIso.hom) r
  have hIsoCycles := ConcreteCategory.congr_hom
    (groupHomology.isoCycles₁_inv_comp_iCycles M)
    ((groupHomology.cycles₁IsoOfIsTrivial M).inv
      (Finsupp.single g (ULift.up 1)))
  simp only [ConcreteCategory.comp_apply] at hCycleMap hIsoCycles
  rw [hCycleMap, hIsoCycles]
  have hRestriction := ConcreteCategory.congr_hom
    (K.restrictionCyclesIso_inv_iCycles
      (ComplexShape.embeddingUpIntLE (-1)) 1 (1 - 1)
      (j' := (-2 : ℤ)) (k' := (-1 : ℤ))
      (by simp) (by simp) (by simp) (by simp)) q
  simp only [ConcreteCategory.comp_apply] at hRestriction
  change
    ((tateComplexConnectData M).restrictionLEIso.hom.f 1)
        ((K.restriction (ComplexShape.embeddingUpIntLE (-1))).iCycles 1 r) = _
  rw [show
    (K.restriction (ComplexShape.embeddingUpIntLE (-1))).iCycles 1 r =
      (K.restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
        (i := 1) (i' := (-2 : ℤ)) (by simp)).inv (K.iCycles (-2) q) by
      exact hRestriction]
  change
    (K.restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
      (i := 1) (i' := (-2 : ℤ)) (by simp)).hom
        ((K.restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
          (i := 1) (i' := (-2 : ℤ)) (by simp)).inv (K.iCycles (-2) q)) =
      (chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))
  rw [Iso.inv_hom_id_apply]
  change K.iCycles (-2)
    (K.cyclesMk ((chainsIso₁ M).inv
      (Finsupp.single g (ULift.up 1))) (-1) (by simp) _) = _
  apply K.i_cyclesMk

/-- The inverse image of an abelianization generator is represented in Tate degree `-2` by
the raw chain at `g` with coefficient `+ ULift.up 1`. -/
theorem tateMinusTwoTrivialIsoAbelianization_symm_of
    {G : Type} [Group G] [Fintype G] (g : G) :
    tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g)) =
      (tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).homologyπ (-2)
        ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
            (Finsupp.single g (ULift.up 1))) (-1) (by simp)
          (by
            change ((forget₂ (ModuleCat ℤ) Ab).map
              ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).d (-2) (-1)))
                ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                  (Finsupp.single g (ULift.up 1))) = 0
            exact tateMinusTwoGenerator_raw_cycle g)) := by
  apply tateMinusTwoTrivialIsoAbelianization.injective
  simp [tateMinusTwoTrivialIsoAbelianization]
  rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul]
  rw [tateMinusTwoGenerator_raw_to_H1 g (by norm_num)]
  let e := groupHomology.mapIso
    (A := Rep.trivial ℤ G (ULift.{0} ℤ)) (B := Rep.trivial ℤ G ℤ)
    (MulEquiv.refl G) ULift.moduleEquiv
    (by intro g; ext x; rfl) 1
  change e.toLinearEquiv.symm
      (groupHomology.H1π (Rep.trivial ℤ G ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial ℤ G ℤ)).inv (Finsupp.single g 1))) =
    groupHomology.H1π (Rep.trivial ℤ G (ULift.{0} ℤ))
      ((groupHomology.cycles₁IsoOfIsTrivial
        (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
          (Finsupp.single g (ULift.up 1)))
  apply e.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change e.hom
      (groupHomology.H1π (Rep.trivial ℤ G (ULift.{0} ℤ))
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
            (Finsupp.single g (ULift.up 1)))) = _
  dsimp only [e, groupHomology.mapIso]
  rw [← ConcreteCategory.comp_apply, groupHomology.H1π_comp_map]
  rw [ConcreteCategory.comp_apply]
  congr 1
  apply Subtype.ext
  let φ : Rep.trivial ℤ G (ULift.{0} ℤ) ⟶ Rep.trivial ℤ G ℤ :=
    Rep.ofHom ⟨ULift.moduleEquiv.toLinearMap, by intro g; ext x; rfl⟩
  change
    ((groupHomology.mapCycles₁ (MonoidHom.id G) φ
      ((groupHomology.cycles₁IsoOfIsTrivial
        (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
          (Finsupp.single g (ULift.up 1)))).1) =
      (((groupHomology.cycles₁IsoOfIsTrivial
        (Rep.trivial ℤ G ℤ)).inv (Finsupp.single g 1)).1)
  rw [groupHomology.coe_mapCycles₁]
  simp [φ]
  rw [groupHomology.cycles₁IsoOfIsTrivial_inv_apply,
    groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
  simp

end LocalFieldBasics
