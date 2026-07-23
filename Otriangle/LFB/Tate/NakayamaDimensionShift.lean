import Otriangle.LFB.Tate.NakayamaGenerator

/-!
# The explicit Nakayama map and dimension shift

This file proves that the explicit cocycle formula for the Nakayama map agrees with the
two-step connecting morphism through the augmentation and class-module short exact sequences.

This file stays over `ℤ` at `Type 0`: it is stated against `nakayamaMap`,
`nakayamaDimensionShift` and the class-module machinery, whose interfaces are fixed at integral
coefficients.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

noncomputable section

namespace LocalFieldBasics

/-- The class-module dimension shift sends an abelianization generator to the corresponding
Nakayama cocycle sum. -/
private theorem nakayamaDimensionShift_generator
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) (g : G) :
    nakayamaDimensionShift A u
        (tateMinusTwoTrivialIsoAbelianization.symm
          (Additive.ofMul (Abelianization.of g))) =
      nakayamaCocycleGeneratorHom A (tateH2Representative A u)
        (Additive.ofMul g) := by
  rw [tateMinusTwoTrivialIsoAbelianization_symm_of g]
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let phi : Rep.trivial ℤ G (ULift.{0} ℤ) ⟶ Rep.trivial ℤ G ℤ :=
    Rep.ofHom ⟨-ULift.moduleEquiv.toLinearMap, by intro x; ext y; rfl⟩
  have hphi :
      (tateCohomologyFunctor (-2)).map phi
          ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).homologyπ (-2)
            ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).cyclesMk (i := -2)
              ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                (Finsupp.single g (ULift.up 1))) (-1) (by simp)
              (by
                change ((forget₂ (ModuleCat ℤ) Ab).map
                  ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).d (-2) (-1)))
                    ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                change (inhomogeneousChains (Rep.trivial ℤ G (ULift.{0} ℤ))).d 1 0
                    ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
                simp))) =
        (tateComplex (Rep.trivial ℤ G ℤ)).homologyπ (-2)
          ((tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
              (Finsupp.single g (-1))) (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat ℤ) Ab).map
                ((tateComplex (Rep.trivial ℤ G ℤ)).d (-2) (-1)))
                  ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
                    (Finsupp.single g (-1))) = 0
              change (inhomogeneousChains (Rep.trivial ℤ G ℤ)).d 1 0
                  ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
                    (Finsupp.single g (-1))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
              simp)) := by
    let M : Rep ℤ G := Rep.trivial ℤ G (ULift.{0} ℤ)
    let N : Rep ℤ G := Rep.trivial ℤ G ℤ
    let qM : (tateComplex M).cycles (-2) :=
      (tateComplex M).cyclesMk (i := -2)
        ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) (-1) (by simp)
        (by
          change (inhomogeneousChains M).d 1 0
              ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) = 0
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
          simp)
    let qN : (tateComplex N).cycles (-2) :=
      (tateComplex N).cyclesMk (i := -2)
        ((chainsIso₁ N).inv (Finsupp.single g (-1))) (-1) (by simp)
        (by
          change (inhomogeneousChains N).d 1 0
              ((chainsIso₁ N).inv (Finsupp.single g (-1))) = 0
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
          simp)
    change (HomologicalComplex.homologyMap (tateComplex.map phi) (-2))
        ((tateComplex M).homologyπ (-2) qM) =
      (tateComplex N).homologyπ (-2) qN
    have hNatMorph := HomologicalComplex.homologyπ_naturality
      (i := (-2 : ℤ)) (tateComplex.map phi)
    have hNat := ConcreteCategory.congr_hom hNatMorph qM
    simp only [ConcreteCategory.comp_apply] at hNat
    rw [hNat]
    congr 1
    apply (ModuleCat.mono_iff_injective ((tateComplex N).iCycles (-2))).1 inferInstance
    have hCycleMap := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (i := (-2 : ℤ)) (tateComplex.map phi)) qM
    simp only [ConcreteCategory.comp_apply] at hCycleMap
    rw [hCycleMap]
    have hiM : (tateComplex M).iCycles (-2) qM =
        (chainsIso₁ M).inv (Finsupp.single g (ULift.up 1)) := by
      dsimp only [qM]
      apply (tateComplex M).i_cyclesMk
    have hiN : (tateComplex N).iCycles (-2) qN =
        (chainsIso₁ N).inv (Finsupp.single g (-1)) := by
      dsimp only [qN]
      apply (tateComplex N).i_cyclesMk
    rw [hiM, hiN]
    change (chainsMap (MonoidHom.id G) phi).f 1
        ((chainsIso₁ M).inv (Finsupp.single g (ULift.up 1))) =
      (chainsIso₁ N).inv (Finsupp.single g (-1))
    apply (ModuleCat.mono_iff_injective (chainsIso₁ N).hom).1 inferInstance
    rw [chainsMap_f_1_comp_chainsIso₁_apply]
    simp only [Iso.inv_hom_id_apply]
    ext x
    simp [phi]
    change (Finsupp.single g 1) x = (Finsupp.single g 1) x
    rfl
  unfold nakayamaDimensionShift
  simp only [ConcreteCategory.comp_apply]
  change TateCohomology.δ (tateClassModuleShortExact A c) (-1)
      (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
        ((tateCohomologyFunctor (-2)).map phi
          ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).homologyπ (-2)
            ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).cyclesMk (i := -2)
              ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                (Finsupp.single g (ULift.up 1))) (-1) (by simp)
              (by
                change ((forget₂ (ModuleCat ℤ) Ab).map
                  ((tateComplex (Rep.trivial ℤ G (ULift.{0} ℤ))).d (-2) (-1)))
                    ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                change (inhomogeneousChains (Rep.trivial ℤ G (ULift.{0} ℤ))).d 1 0
                    ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
                simp))))) = _
  rw [hphi]
  rw [augmentation_delta_raw_generator g]
  have hinv : ∀ x : G,
      A.ρ x (∑ h : G, c (h, g)) = ∑ h : G, c (h, g) := by
    simpa only [nakayamaCocycleSum] using
      nakayamaCocycleSum_mem_invariants A c g
  rw [classModule_delta_augmentationHm1Generator A c g hinv]
  change Rep.TateLowDegree.tateH0π A
      ⟨∑ h : G, c (h, g), _⟩ =
    Rep.TateLowDegree.tateH0π A
      ⟨nakayamaCocycleSum A c g, _⟩
  congr 1

/-- The explicit Nakayama map sends an abelianization generator to the corresponding cocycle
sum. -/
private theorem nakayamaMap_generator
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) (g : G) :
    nakayamaMap A u
        (tateMinusTwoTrivialIsoAbelianization.symm
          (Additive.ofMul (Abelianization.of g))) =
      nakayamaCocycleGeneratorHom A (tateH2Representative A u)
        (Additive.ofMul g) := by
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let f := (nakayamaCocycleMap A c).comp
    tateMinusTwoTrivialIsoAbelianization.toAddMonoidHom
  let F : ↥(tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) →ₗ[ℤ]
      ↥(tateCohomology A 0) :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro m x
        convert! f.map_zsmul m x using 1
        · exact congrArg f (int_smul_eq_zsmul _ _ _)
        · exact int_smul_eq_zsmul _ _ _ }
  change (ModuleCat.ofHom F).hom
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g))) =
    nakayamaCocycleGeneratorHom A c (Additive.ofMul g)
  rw [ModuleCat.hom_ofHom]
  have hF : F
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g))) =
      f (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g))) := rfl
  rw [hF]
  dsimp only [f]
  rw [AddMonoidHom.comp_apply]
  have he : tateMinusTwoTrivialIsoAbelianization.toAddMonoidHom
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g))) =
      Additive.ofMul (Abelianization.of g) :=
    tateMinusTwoTrivialIsoAbelianization.apply_symm_apply _
  rw [he]
  change nakayamaCocycleMap A c (Additive.ofMul (Abelianization.of g)) = _
  rfl

/-- Equality on the images of group elements in the abelianization determines equality of the
two Nakayama morphisms. -/
private theorem nakayamaMap_eq_dimensionShift_of_generator
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
    (hgen : ∀ g : G,
      nakayamaDimensionShift A u
          (tateMinusTwoTrivialIsoAbelianization.symm
            (Additive.ofMul (Abelianization.of g))) =
        nakayamaMap A u
          (tateMinusTwoTrivialIsoAbelianization.symm
            (Additive.ofMul (Abelianization.of g)))) :
    nakayamaMap A u = nakayamaDimensionShift A u := by
  ext x
  obtain ⟨y, rfl⟩ := tateMinusTwoTrivialIsoAbelianization.symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  change nakayamaMap A u
      (tateMinusTwoTrivialIsoAbelianization.symm (Additive.ofMul y.toMul)) =
    nakayamaDimensionShift A u
      (tateMinusTwoTrivialIsoAbelianization.symm (Additive.ofMul y.toMul))
  rw [← hg]
  exact (hgen g).symm

/-- The explicit Nakayama map agrees with the two-step class-module dimension shift. -/
theorem nakayamaMap_eq_dimensionShift
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) :
    nakayamaMap A u = nakayamaDimensionShift A u := by
  apply nakayamaMap_eq_dimensionShift_of_generator A u
  intro g
  rw [nakayamaDimensionShift_generator A u g, nakayamaMap_generator A u g]

end LocalFieldBasics
