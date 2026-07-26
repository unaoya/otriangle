import Otriangle.LFB.Tate.Nakayama

/-!
# The raw degree minus two Nakayama generator

This file identifies the inverse image of an abelianization generator under
`tateMinusTwoTrivialIsoAbelianization` with its raw degree `-2` Tate cycle.
The raw coefficient is `+ ULift.up 1`; the private coefficient change used by
`nakayamaDimensionShift` subsequently sends it to `-1`.

## Coefficients and universes

Everything is proved for `{R G : Type u}` against
`tateMinusTwoTrivialIsoAbelianizationGeneral`, the coefficient ring being required to be an
`IsIntegerRing` only where the degree `-2` comparison itself is: the raw cycle, its image in
degree-one group homology and the transport from `ULift R` to `R` are plain
`CommRing` statements.  The integral form
`tateMinusTwoTrivialIsoAbelianization_symm_of`, consumed by the naturality layers, is the
instance `R := ℤ`, `u := 0` transported along `tateMinusTwoTrivialIsoAbelianizationGeneral_int`.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

universe u

namespace LocalFieldBasics

section GeneralGenerator

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The raw degree `-2` chain with coefficient `+ ULift.up 1` is a Tate cycle. -/
private lemma tateMinusTwoGenerator_raw_cycle (g : G) :
    (tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)
        ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
          (Finsupp.single g (ULift.up 1))) = 0 := by
  change (inhomogeneousChains (Rep.trivial R G (ULift.{u} R))).d 1 0
      ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
        (Finsupp.single g (ULift.up 1))) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  simp

/-- The raw Tate generator maps to the standard degree-one group-homology generator. -/
private lemma tateMinusTwoGenerator_raw_to_H1 (g : G)
    (hmn : (-2 : ℤ) = -(1 + 1 : ℕ)) :
    ((TateCohomology.isoGroupHomology (-2) 1 hmn).app
        (Rep.trivial R G (ULift.{u} R))).toLinearEquiv.toAddEquiv
        ((tateComplex (Rep.trivial R G (ULift.{u} R))).homologyπ (-2)
          ((tateComplex (Rep.trivial R G (ULift.{u} R))).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
              (Finsupp.single g (ULift.up 1))) (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat R) Ab).map
                ((tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)))
                  ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                    (Finsupp.single g (ULift.up 1))) = 0
              exact tateMinusTwoGenerator_raw_cycle g))) =
      groupHomology.H1π (Rep.trivial R G (ULift.{u} R))
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial R G (ULift.{u} R))).inv
            (Finsupp.single g (ULift.up 1))) := by
  let M : Rep R G := Rep.trivial R G (ULift.{u} R)
  let K := (tateComplexConnectData M).cochainComplex
  let q : K.cycles (-2) :=
    K.cyclesMk (i := -2)
      ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) (-1) (by simp)
      (by
        change ((forget₂ (ModuleCat R) Ab).map (K.d (-2) (-1)))
          ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) = 0
        exact tateMinusTwoGenerator_raw_cycle g)
  simp only [TateCohomology.isoGroupHomology]
  change ((tateComplexConnectData (Rep.trivial R G (ULift.{u} R))).homologyIsoNeg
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

/-- Transporting the degree-one homology generator from `ULift R` coefficients to `R`
coefficients keeps it the degree-one homology generator. -/
private lemma tateMinusTwoGenerator_transport (g : G) :
    (groupHomology.mapIso (A := Rep.trivial R G (ULift.{u} R)) (B := Rep.trivial R G R)
        (MulEquiv.refl G) ULift.moduleEquiv
        (by intro g; ext x; rfl) 1).toLinearEquiv.toAddEquiv
      (groupHomology.H1π (Rep.trivial R G (ULift.{u} R))
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial R G (ULift.{u} R))).inv (Finsupp.single g (ULift.up 1)))) =
      groupHomology.H1π (Rep.trivial R G R)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial R G R)).inv
          (Finsupp.single g 1)) := by
  let e := groupHomology.mapIso
    (A := Rep.trivial R G (ULift.{u} R)) (B := Rep.trivial R G R)
    (MulEquiv.refl G) ULift.moduleEquiv
    (by intro g; ext x; rfl) 1
  change e.hom
      (groupHomology.H1π (Rep.trivial R G (ULift.{u} R))
        ((groupHomology.cycles₁IsoOfIsTrivial
          (Rep.trivial R G (ULift.{u} R))).inv
            (Finsupp.single g (ULift.up 1)))) = _
  dsimp only [e, groupHomology.mapIso]
  rw [← ConcreteCategory.comp_apply, groupHomology.H1π_comp_map]
  rw [ConcreteCategory.comp_apply]
  congr 1
  apply Subtype.ext
  let φ : Rep.trivial R G (ULift.{u} R) ⟶ Rep.trivial R G R :=
    Rep.ofHom ⟨ULift.moduleEquiv.toLinearMap, by intro g; ext x; rfl⟩
  change
    ((groupHomology.mapCycles₁ (MonoidHom.id G) φ
      ((groupHomology.cycles₁IsoOfIsTrivial
        (Rep.trivial R G (ULift.{u} R))).inv
          (Finsupp.single g (ULift.up 1)))).1) =
      (((groupHomology.cycles₁IsoOfIsTrivial
        (Rep.trivial R G R)).inv (Finsupp.single g 1)).1)
  rw [groupHomology.coe_mapCycles₁]
  simp [φ]
  rw [groupHomology.cycles₁IsoOfIsTrivial_inv_apply,
    groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
  simp

variable [IsIntegerRing R]

/-- The universe-polymorphic degree `-2` comparison sends the raw chain at `g` with
coefficient `+ ULift.up 1` to the corresponding abelianization generator. -/
private lemma tateMinusTwoTrivialIsoAbelianizationGeneral_raw (g : G) :
    tateMinusTwoTrivialIsoAbelianizationGeneral
      ((tateComplex (Rep.trivial R G (ULift.{u} R))).homologyπ (-2)
        ((tateComplex (Rep.trivial R G (ULift.{u} R))).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
            (Finsupp.single g (ULift.up 1))) (-1) (by simp)
          (by
            change ((forget₂ (ModuleCat R) Ab).map
              ((tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)))
                ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                  (Finsupp.single g (ULift.up 1))) = 0
            exact tateMinusTwoGenerator_raw_cycle g))) =
      Additive.ofMul (Abelianization.of g) := by
  simp only [tateMinusTwoTrivialIsoAbelianizationGeneral, AddEquiv.trans_apply]
  rw [tateMinusTwoGenerator_raw_to_H1 g (by norm_num)]
  refine Eq.trans (congrArg (fun z =>
    (TensorProduct.rid ℤ (Additive (Abelianization G))).toAddEquiv
      ((TensorProduct.congr (LinearEquiv.refl ℤ (Additive (Abelianization G)))
        (intRingEquiv R).toAddEquiv.toIntLinearEquiv).toAddEquiv
        (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial R G R) z)))
      (tateMinusTwoGenerator_transport (R := R) g)) ?_
  rw [groupHomology.H1AddEquivOfIsTrivial_single]
  simp

/-- The inverse image of an abelianization generator is represented in Tate degree `-2` by
the raw chain at `g` with coefficient `+ ULift.up 1`, over any integer coefficient ring. -/
theorem tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of (g : G) :
    tateMinusTwoTrivialIsoAbelianizationGeneral.symm
        (Additive.ofMul (Abelianization.of g)) =
      (tateComplex (Rep.trivial R G (ULift.{u} R))).homologyπ (-2)
        ((tateComplex (Rep.trivial R G (ULift.{u} R))).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
            (Finsupp.single g (ULift.up 1))) (-1) (by simp)
          (by
            change ((forget₂ (ModuleCat R) Ab).map
              ((tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)))
                ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                  (Finsupp.single g (ULift.up 1))) = 0
            exact tateMinusTwoGenerator_raw_cycle g)) := by
  rw [← tateMinusTwoTrivialIsoAbelianizationGeneral_raw (R := R) g]
  exact tateMinusTwoTrivialIsoAbelianizationGeneral.symm_apply_apply _

end GeneralGenerator

section IntegralGenerator

/-!
At integral coefficients the general statements above specialize to the integral ones consumed
by the naturality layers; the two degree `-2` comparisons agree by
`tateMinusTwoTrivialIsoAbelianizationGeneral_int`, hence so do their inverses.
-/

variable {G : Type} [Group G] [Fintype G]

/-- At integral coefficients the inverse of the universe-polymorphic degree `-2` comparison is
the inverse of the integral one. -/
theorem tateMinusTwoTrivialIsoAbelianizationGeneral_symm_int
    (y : Additive (Abelianization G)) :
    (tateMinusTwoTrivialIsoAbelianizationGeneral
        (R := ℤ) (G := G)).symm y =
      tateMinusTwoTrivialIsoAbelianization.symm y := by
  apply tateMinusTwoTrivialIsoAbelianization.injective
  rw [AddEquiv.apply_symm_apply, ← tateMinusTwoTrivialIsoAbelianizationGeneral_int,
    AddEquiv.apply_symm_apply]

/-- The inverse image of an abelianization generator is represented in Tate degree `-2` by
the raw chain at `g` with coefficient `+ ULift.up 1`. -/
theorem tateMinusTwoTrivialIsoAbelianization_symm_of (g : G) :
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
  rw [← tateMinusTwoTrivialIsoAbelianizationGeneral_symm_int]
  exact tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of g

end IntegralGenerator

end LocalFieldBasics
