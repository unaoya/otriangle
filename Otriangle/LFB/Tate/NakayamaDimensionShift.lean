import Otriangle.LFB.Tate.NakayamaGenerator

/-!
# The explicit Nakayama map and dimension shift

This file proves that the explicit cocycle formula for the Nakayama map agrees with the
two-step connecting morphism through the augmentation and class-module short exact sequences.

## Coefficients and universes

The comparison is proved for `{R G : Type u}` between `nakayamaMapGeneral` and
`nakayamaDimensionShift`, the coefficient ring being an `IsIntegerRing`; consequently
`nakayamaMapGeneral` inherits the bijectivity criteria of `nakayamaDimensionShift`.  The
integral form `nakayamaMap_eq_dimensionShift`, consumed by the naturality layers, is the
instance `R := ℤ`, `u := 0` transported along `nakayamaMapGeneral_int`.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

noncomputable section

universe u

namespace LocalFieldBasics

section GeneralComparison

variable {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]

/-- The class-module dimension shift sends an abelianization generator to the corresponding
Nakayama cocycle sum. -/
private theorem nakayamaDimensionShift_generator
    (A : Rep R G) (u : ↥(tateCohomology A 2)) (g : G) :
    nakayamaDimensionShift A u
        (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
          (Additive.ofMul (Abelianization.of g))) =
      nakayamaCocycleGeneratorHom A (tateH2Representative A u)
        (Additive.ofMul g) := by
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of g]
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let phi : Rep.trivial R G (ULift.{u} R) ⟶ Rep.trivial R G R :=
    Rep.ofHom ⟨-ULift.moduleEquiv.toLinearMap, by intro x; ext y; rfl⟩
  have hphi :
      (tateCohomologyFunctor (-2)).map phi
          ((tateComplex (Rep.trivial R G (ULift.{u} R))).homologyπ (-2)
            ((tateComplex (Rep.trivial R G (ULift.{u} R))).cyclesMk (i := -2)
              ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                (Finsupp.single g (ULift.up 1))) (-1) (by simp)
              (by
                change ((forget₂ (ModuleCat R) Ab).map
                  ((tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)))
                    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                change (inhomogeneousChains (Rep.trivial R G (ULift.{u} R))).d 1 0
                    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
                simp))) =
        (tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-1))) (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat R) Ab).map
                ((tateComplex (Rep.trivial R G R)).d (-2) (-1)))
                  ((chainsIso₁ (Rep.trivial R G R)).inv
                    (Finsupp.single g (-1))) = 0
              change (inhomogeneousChains (Rep.trivial R G R)).d 1 0
                  ((chainsIso₁ (Rep.trivial R G R)).inv
                    (Finsupp.single g (-1))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
              simp)) := by
    let M : Rep R G := Rep.trivial R G (ULift.{u} R)
    let N : Rep R G := Rep.trivial R G R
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
    change (Finsupp.single g (1 : R)) x = (Finsupp.single g (1 : R)) x
    rfl
  unfold nakayamaDimensionShift
  simp only [ConcreteCategory.comp_apply]
  change TateCohomology.δ (tateClassModuleShortExact A c) (-1)
      (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
        ((tateCohomologyFunctor (-2)).map phi
          ((tateComplex (Rep.trivial R G (ULift.{u} R))).homologyπ (-2)
            ((tateComplex (Rep.trivial R G (ULift.{u} R))).cyclesMk (i := -2)
              ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                (Finsupp.single g (ULift.up 1))) (-1) (by simp)
              (by
                change ((forget₂ (ModuleCat R) Ab).map
                  ((tateComplex (Rep.trivial R G (ULift.{u} R))).d (-2) (-1)))
                    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
                      (Finsupp.single g (ULift.up 1))) = 0
                change (inhomogeneousChains (Rep.trivial R G (ULift.{u} R))).d 1 0
                    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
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
private theorem nakayamaMapGeneral_generator
    (A : Rep R G) (u : ↥(tateCohomology A 2)) (g : G) :
    nakayamaMapGeneral A u
        (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
          (Additive.ofMul (Abelianization.of g))) =
      nakayamaCocycleGeneratorHom A (tateH2Representative A u)
        (Additive.ofMul g) := by
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let f := (nakayamaCocycleMap A c).comp
    (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R)).toAddMonoidHom
  have hF : nakayamaMapGeneral A u
      (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
        (Additive.ofMul (Abelianization.of g))) =
      f (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
        (Additive.ofMul (Abelianization.of g))) := rfl
  rw [hF]
  dsimp only [f]
  rw [AddMonoidHom.comp_apply]
  have he : (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R)).toAddMonoidHom
      (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
        (Additive.ofMul (Abelianization.of g))) =
      Additive.ofMul (Abelianization.of g) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral.apply_symm_apply _
  rw [he]
  change nakayamaCocycleMap A c (Additive.ofMul (Abelianization.of g)) = _
  rfl

/-- Equality on the images of group elements in the abelianization determines equality of the
two Nakayama morphisms. -/
private theorem nakayamaMapGeneral_eq_dimensionShift_of_generator
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (hgen : ∀ g : G,
      nakayamaDimensionShift A u
          (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
            (Additive.ofMul (Abelianization.of g))) =
        nakayamaMapGeneral A u
          (tateMinusTwoTrivialIsoAbelianizationGeneral.symm
            (Additive.ofMul (Abelianization.of g)))) :
    nakayamaMapGeneral A u = nakayamaDimensionShift A u := by
  ext x
  obtain ⟨y, rfl⟩ := tateMinusTwoTrivialIsoAbelianizationGeneral.symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  change nakayamaMapGeneral A u
      (tateMinusTwoTrivialIsoAbelianizationGeneral.symm (Additive.ofMul y.toMul)) =
    nakayamaDimensionShift A u
      (tateMinusTwoTrivialIsoAbelianizationGeneral.symm (Additive.ofMul y.toMul))
  rw [← hg]
  exact (hgen g).symm

/-- The explicit Nakayama map agrees with the two-step class-module dimension shift, over any
integer coefficient ring. -/
theorem nakayamaMapGeneral_eq_dimensionShift
    (A : Rep R G) (u : ↥(tateCohomology A 2)) :
    nakayamaMapGeneral A u = nakayamaDimensionShift A u := by
  apply nakayamaMapGeneral_eq_dimensionShift_of_generator A u
  intro g
  rw [nakayamaDimensionShift_generator A u g, nakayamaMapGeneral_generator A u g]

/-! ## Bijectivity of the explicit Nakayama morphism -/

/-- The explicit Nakayama morphism attached to a Tate fundamental class over a solvable group
with additive cyclic-order identifications in degree two is bijective. -/
theorem nakayamaMapGeneral_bijective_of_addEquiv [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (↥(tateCohomology (Rep.res H.subtype A) 2) ≃+ ZMod (Fintype.card H)))
    (hu : IsTateFundamentalClass A u) :
    Function.Bijective (nakayamaMapGeneral A u) := by
  rw [nakayamaMapGeneral_eq_dimensionShift A u]
  exact nakayamaDimensionShift_bijective_of_addEquiv A u h1 h2 hu

/-- The explicit Nakayama morphism is bijective when every restricted fundamental class has
order equal to the corresponding subgroup cardinality, for a Tate fundamental class. -/
theorem nakayamaMapGeneral_bijective_of_restrictionOrder [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H)
    (hu : IsTateFundamentalClass A u) :
    Function.Bijective (nakayamaMapGeneral A u) := by
  rw [nakayamaMapGeneral_eq_dimensionShift A u]
  exact nakayamaDimensionShift_bijective_of_restrictionOrder A u h1 hord hu

/-- The explicit Nakayama morphism is bijective under restricted-order hypotheses together with
degree-two cardinality upper bounds; no separate fundamental-class generator hypothesis is
needed. -/
theorem nakayamaMapGeneral_bijective_of_restrictionOrder_of_card_le [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H) :
    Function.Bijective (nakayamaMapGeneral A u) := by
  rw [nakayamaMapGeneral_eq_dimensionShift A u]
  exact nakayamaDimensionShift_bijective_of_restrictionOrder_of_card_le
    A u h1 hfinite hcard hord

end GeneralComparison

section IntegralComparison

/-!
At integral coefficients the general comparison specializes to the integral one consumed by the
naturality layers, the two Nakayama morphisms agreeing by `nakayamaMapGeneral_int`.
-/

variable {G : Type} [Group G] [Fintype G]

/-- The explicit Nakayama map agrees with the two-step class-module dimension shift. -/
theorem nakayamaMap_eq_dimensionShift
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) :
    nakayamaMap A u = nakayamaDimensionShift A u := by
  rw [← nakayamaMapGeneral_int A u]
  exact nakayamaMapGeneral_eq_dimensionShift A u

end IntegralComparison

end LocalFieldBasics
