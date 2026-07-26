import Otriangle.LFB.Tate.AugmentationComparison
import Otriangle.LFB.Tate.NakayamaDimensionShift
import Otriangle.LFB.Tate.NakayamaRepresentative
import Otriangle.LFB.Tate.TateRestrictionLowDegree
import Otriangle.LFB.Tate.VerlagerungNaturality

/-!
# Transfer naturality of the Nakayama map

This file connects the degree-minus-two transfer computation with the two-step Nakayama
dimension shift.  The restricted shift stays in the restriction of the ambient augmentation and
class-module short exact sequences; it is identified with the usual Nakayama map by evaluating on
the standard abelianization generators.  The resulting square says that transfer in degree minus
two corresponds to restriction in degree zero.

## Main results

* `LocalFieldBasics.nakayamaMapGeneral_transfer_restriction`: transfer naturality of the
  Nakayama map over an integer coefficient ring in an arbitrary universe.
* `LocalFieldBasics.nakayamaMap_transfer_restriction`: the same at integral coefficients.

## Coefficients and universes

Everything up to the main square is stated for `{R G : Type u}` over an integer coefficient
ring, in the abelianization coordinates of `tateMinusTwoTrivialIsoAbelianizationGeneral` and
against `nakayamaMapGeneral` and `tateMinusTwoTrivialTransferGeneral`.  Instantiating `R := ℤ`
at `u = 0` and transporting along `nakayamaMapGeneral_int` and
`tateMinusTwoTrivialTransferGeneral_int` gives the integral statement
`nakayamaMap_transfer_restriction`, whose wording is unchanged.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

noncomputable section

namespace LocalFieldBasics

universe u

/-- A finite-index subgroup has a finite quotient; this feeds the explicit degree `-1`
restriction, whose statements are indexed by a `Fintype` structure on `G ⧸ H`. -/
local instance fintypeQuotientOfFiniteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : Fintype (G ⧸ H) := Fintype.ofFinite _

/-- The signed `ULift R`-to-`R` coefficient morphism in the Nakayama convention. -/
private def negTrivULiftToIntHom (R : Type u) [CommRing R] (G : Type u) [Group G] :
    Rep.trivial R G (ULift.{u} R) ⟶ Rep.trivial R G R :=
  -(trivULiftToIntHom R G)

/-- The signed coefficient morphism after restricting the ambient trivial representation. -/
private def negResTrivULiftToIntHom {R G : Type u} [CommRing R] [Group G]
    (H : Subgroup G) :
    Rep.trivial R ↥H (ULift.{u} R) ⟶
      Rep.res H.subtype (Rep.trivial R G R) :=
  -(resTrivULiftToIntHom (R := R) H)

/-- The Nakayama dimension shift factors through the signed coefficient map and two connecting
morphisms. -/
private theorem nakayamaDimensionShift_factorization
    {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2)) :
    nakayamaDimensionShift A u =
      (tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom R G) ≫
        TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2) ≫
          eqToHom (by rfl) ≫
            TateCohomology.δ
              (tateClassModuleShortExact A (tateH2Representative A u)) (-1) := by
  rfl

/-- The restriction to `H` of the chosen cocycle representing the ambient Tate two-class. -/
private noncomputable def restrictedNakayamaCocycle
    {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2)) (H : Subgroup G) :
    groupCohomology.cocycles₂ (Rep.res H.subtype A) :=
  groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A))
    (tateH2Representative A u)

/-- The restricted chosen cocycle represents the Tate restriction of the ambient class. -/
private theorem restrictedNakayamaCocycle_represents
    {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    ((TateCohomology.isoGroupCohomology
      (R := R) (G := H) 2).app (Rep.res H.subtype A)).inv
        (groupCohomology.H2π (Rep.res H.subtype A)
          (restrictedNakayamaCocycle A u H)) =
      tateRes2 A H u := by
  apply congrArg ((TateCohomology.isoGroupCohomology
    (R := R) (G := H) 2).app (Rep.res H.subtype A)).inv
  calc
    _ = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 2
        (groupCohomology.H2π A (tateH2Representative A u).1) := by
      symm
      simpa only [restrictedNakayamaCocycle] using
        (groupCohomology.H2π_comp_map_apply (f := H.subtype)
          (φ := 𝟙 (Rep.res H.subtype A)) (tateH2Representative A u).1)
    _ = (groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A
        (groupCohomology.H2π A (tateH2Representative A u).1) := rfl
    _ = _ := congrArg
      ((groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A)
      (tateH2Representative A u).property

/-- A single one-chain is a degree-minus-two cycle for the restricted trivial
representation. -/
private lemma restrictedIntTrivialRawCycle
    {R G : Type u} [CommRing R] [Group G] (H : Subgroup G) [Fintype H]
    (k : H) (n : R) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)))
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k n)) = 0 := by
  change (inhomogeneousChains
      (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k n)) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (ModuleCat.Hom.hom
      (d₁₀ (Rep.res H.subtype (Rep.trivial R G R))))
      (Finsupp.single k n) = 0 from by
    rw [d₁₀_single]
    change n - n = 0
    simp]
  simp

/-- The signed restricted coefficient map sends the standard `+1` chain to the `-1` chain. -/
private theorem negResTrivULiftToIntHom_chains
    {R G : Type u} [CommRing R] [Group G] (H : Subgroup G) [Fintype H] (k : H) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex.map (negResTrivULiftToIntHom (R := R) H)).f (-2)))
      ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
      (Finsupp.single k (-1 : R)) := by
  change (chainsMap (MonoidHom.id ↥H) (negResTrivULiftToIntHom (R := R) H)).f 1
      ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
      (Finsupp.single k (-1 : R))
  have hc : (negResTrivULiftToIntHom (R := R) H).hom (ULift.up 1) = (-1 : R) := by
    change -(ULift.moduleEquiv (R := R))
      (ULift.up 1 : ULift.{u} R) = (-1 : R)
    rfl
  apply (ModuleCat.mono_iff_injective
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).hom).1 inferInstance
  rw [chainsMap_f_1_comp_chainsIso₁_apply]
  simp only [Iso.inv_hom_id_apply]
  ext x
  simp [hc]

/-- Transporting an abelianization generator through the signed restricted coefficient map gives
the raw `-1` cycle. -/
private theorem negResTrivULift_transport_isoAb_symm
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G]
    (H : Subgroup G) [Fintype H] (k : H) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (negResTrivULiftToIntHom (R := R) H))
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul (Abelianization.of k))) =
    (tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
        (i := -2)
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (-1 : R)))
        (-1) (by simp) (restrictedIntTrivialRawCycle H k (-1))) := by
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of (R := R) k]
  rw [tateMap_raw_minusTwo (negResTrivULiftToIntHom (R := R) H)
    ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
      (Finsupp.single k (ULift.up 1)))
    (by exact trivULift_raw_cycle k)
    (by
      rw [negResTrivULiftToIntHom_chains]
      exact restrictedIntTrivialRawCycle H k (-1))]
  exact raw_minusTwo_congr _ _ _
    (negResTrivULiftToIntHom_chains H k) _ _

/-- The two-step Nakayama dimension shift formed from the restrictions of the ambient
augmentation and class-module sequences. -/
private noncomputable def restrictedNakayamaDimensionShift
    {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    tateCohomology (Rep.trivial R ↥H (ULift.{u} R)) (-2) ⟶
      tateCohomology (Rep.res H.subtype A) 0 :=
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let bridge :
      tateCohomology
          ((groupRingAugmentationShortComplex (R := R) G).map
            (Rep.resFunctor H.subtype)).X₁ (-1) ⟶
        tateCohomology
          ((tateClassModuleShortComplex A c).map
            (Rep.resFunctor H.subtype)).X₃ (-1) :=
    eqToHom (by rfl)
  (tateCohomologyFunctor (-2)).map (negResTrivULiftToIntHom (R := R) H) ≫
    TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (groupRingAugmentationShortExact (R := R) G)) (-2) ≫
      bridge ≫ TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)) (-1)

/-- The restricted dimension shift evaluates on a standard abelianization generator as the
restricted Nakayama cocycle sum. -/
private theorem restrictedNakayamaDimensionShift_generator
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] (k : H) :
    restrictedNakayamaDimensionShift A u H
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
          (Additive.ofMul (Abelianization.of k))) =
      nakayamaCocycleGeneratorHom (Rep.res H.subtype A)
        (restrictedNakayamaCocycle A u H) (Additive.ofMul k) := by
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let cH := restrictedNakayamaCocycle A u H
  unfold restrictedNakayamaDimensionShift
  simp only [ConcreteCategory.comp_apply]
  rw [negResTrivULift_transport_isoAb_symm H k]
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)) (-1)
        (restrictedAugmentationHm1Generator H k) =
    nakayamaCocycleGeneratorHom (Rep.res H.subtype A) cH (Additive.ofMul k)
  have hinv : ∀ x : H,
      A.ρ (x : G) (∑ h : H, c ((h : G), (k : G))) =
        ∑ h : H, c ((h : G), (k : G)) := by
    intro x
    have hx := nakayamaCocycleSum_mem_invariants
      (Rep.res H.subtype A) cH k x
    change A.ρ (x : G) (∑ h : H, c ((h : G), (k : G))) =
      ∑ h : H, c ((h : G), (k : G))
    convert hx using 1 <;> rfl
  rw [restrictedClassModule_delta_augmentationHm1Generator A c H k hinv]
  change Rep.TateLowDegree.tateH0π (Rep.res H.subtype A)
      ⟨∑ h : H, c ((h : G), (k : G)), _⟩ =
    Rep.TateLowDegree.tateH0π (Rep.res H.subtype A)
      ⟨nakayamaCocycleSum (Rep.res H.subtype A) cH k, _⟩
  congr 1

/-- The restricted ambient dimension shift is the Nakayama map of the restricted Tate class. -/
private theorem restrictedNakayamaDimensionShift_eq_nakayamaMap
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    restrictedNakayamaDimensionShift A u H =
      nakayamaMapGeneral (Rep.res H.subtype A) (tateRes2 A H u) := by
  ext x
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm.surjective x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of k) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of k)
    rw [← hk]
    rfl
  change restrictedNakayamaDimensionShift A u H
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul y.toMul)) =
    nakayamaMapGeneral (Rep.res H.subtype A) (tateRes2 A H u)
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul y.toMul))
  rw [hy]
  change restrictedNakayamaDimensionShift A u H
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul (Abelianization.of k))) =
    nakayamaMapGeneral (Rep.res H.subtype A) (tateRes2 A H u)
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul (Abelianization.of k)))
  rw [restrictedNakayamaDimensionShift_generator A u H k]
  symm
  rw [← restrictedNakayamaCocycle_represents A u H]
  rw [nakayamaMapGeneral_apply_of_representative]
  rw [AddEquiv.apply_symm_apply]
  change nakayamaCocycleMap (Rep.res H.subtype A)
      (restrictedNakayamaCocycle A u H)
        (Additive.ofMul (Abelianization.of k)) =
    nakayamaCocycleGeneratorHom (Rep.res H.subtype A)
      (restrictedNakayamaCocycle A u H) (Additive.ofMul k)
  rfl

/-- A single one-chain is a degree-minus-two cycle for a trivial representation. -/
private lemma negBridgeIntTrivialRawCycle
    {R K : Type u} [CommRing R] [Group K] [Fintype K] (k : K) (n : R) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R K R)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R K R)).inv
        (Finsupp.single k n)) = 0 := by
  change (inhomogeneousChains (Rep.trivial R K R)).d 1 0
      ((chainsIso₁ (Rep.trivial R K R)).inv
        (Finsupp.single k n)) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  simp

/-- The signed ambient coefficient map sends the standard `+1` chain to the `-1` chain. -/
private theorem negTrivULiftToIntHom_chains
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (g : G) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex.map (negTrivULiftToIntHom R G)).f (-2)))
      ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial R G R)).inv
      (Finsupp.single g (-1 : R)) := by
  change (chainsMap (MonoidHom.id G) (negTrivULiftToIntHom R G)).f 1
      ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial R G R)).inv
      (Finsupp.single g (-1 : R))
  have hc : (negTrivULiftToIntHom R G).hom (ULift.up 1) = (-1 : R) := by
    change -(ULift.moduleEquiv (R := R))
      (ULift.up 1 : ULift.{u} R) = (-1 : R)
    rfl
  apply (ModuleCat.mono_iff_injective
    (chainsIso₁ (Rep.trivial R G R)).hom).1 inferInstance
  rw [chainsMap_f_1_comp_chainsIso₁_apply]
  simp only [Iso.inv_hom_id_apply]
  ext x
  simp [hc]

/-- Transporting an abelianization generator through the signed ambient coefficient map gives the
raw `-1` cycle. -/
private theorem negTrivULift_transport_isoAb_symm
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G] (g : G) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom R G))
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
        (Additive.ofMul (Abelianization.of g))) =
    (tateComplex (Rep.trivial R G R)).homologyπ (-2)
      ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.trivial R G R)).inv
          (Finsupp.single g (-1 : R)))
        (-1) (by simp) (negBridgeIntTrivialRawCycle g (-1))) := by
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of (R := R) g]
  rw [tateMap_raw_minusTwo (negTrivULiftToIntHom R G)
    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
      (Finsupp.single g (ULift.up 1)))
    (by exact trivULift_raw_cycle g)
    (by
      rw [negTrivULiftToIntHom_chains]
      exact negBridgeIntTrivialRawCycle g (-1))]
  exact raw_minusTwo_congr _ _ _
    (negTrivULiftToIntHom_chains g) _ _

/-- On degree-minus-two classes, the signed ambient augmentation connecting map is the negative of
the unsigned one. -/
private theorem neg_augmentation_delta_apply
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
    (x : tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) :
    TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        (((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom R G)) x) =
      -TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        (((tateCohomologyFunctor (-2)).map (trivULiftToIntHom R G)) x) := by
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of g) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of g)
    rw [← hg]
    rfl
  rw [hy, negTrivULift_transport_isoAb_symm g,
    trivULift_transport_isoAb_symm g (negBridgeIntTrivialRawCycle g 1)]
  have hraw := raw_single_one_eq_neg (Rep.trivial R G R) g (1 : R)
    (negBridgeIntTrivialRawCycle g 1) (negBridgeIntTrivialRawCycle g (-1))
  have hraw' := congrArg Neg.neg hraw
  rw [show (tateComplex (Rep.trivial R G R)).homologyπ (-2)
      ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.trivial R G R)).inv
          (Finsupp.single g (-1 : R))) (-1) (by simp)
            (negBridgeIntTrivialRawCycle g (-1))) =
      -((tateComplex (Rep.trivial R G R)).homologyπ (-2)
        ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial R G R)).inv
            (Finsupp.single g (1 : R))) (-1) (by simp)
              (negBridgeIntTrivialRawCycle g 1))) from by
        simpa using hraw'.symm]
  exact map_neg _ _

/-- On restricted degree-minus-two classes, the signed augmentation connecting map is the negative
of the unsigned one. -/
private theorem neg_res_augmentation_delta_apply
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G]
    (H : Subgroup G) [Fintype H]
    (x : tateCohomology (Rep.trivial R ↥H (ULift.{u} R)) (-2)) :
    TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom (R := R) H)) x) =
      -TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
        (((tateCohomologyFunctor (-2)).map
          (resTrivULiftToIntHom (R := R) H)) x) := by
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm.surjective x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of k) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of k)
    rw [← hk]
    rfl
  rw [hy, negResTrivULift_transport_isoAb_symm H k,
    resTrivULift_transport_isoAb_symm H k (restrictedIntTrivialRawCycle H k 1)]
  have hraw := raw_single_one_eq_neg
    (Rep.res H.subtype (Rep.trivial R G R)) k (1 : R)
      (restrictedIntTrivialRawCycle H k 1)
      (restrictedIntTrivialRawCycle H k (-1))
  have hraw' := congrArg Neg.neg hraw
  rw [show (tateComplex
      (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
      ((tateComplex
        (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (-1 : R))) (-1) (by simp)
            (restrictedIntTrivialRawCycle H k (-1))) =
      -((tateComplex
        (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
        ((tateComplex
          (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
            (Finsupp.single k (1 : R))) (-1) (by simp)
              (restrictedIntTrivialRawCycle H k 1))) from by
        simpa using hraw'.symm]
  exact map_neg _ _

/-- The explicit augmentation transfer square with the signed Nakayama coefficient convention. -/
private theorem tateHm1Res_delta_transfer_neg_hom
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex] :
    ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom R G) ≫
        TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)) ≫
        tateHm1Res (augmentationIdealRep R G) H =
      (tateMinusTwoTrivialTransferGeneral H ≫
        (tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom (R := R) H)) ≫
        TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hG := neg_augmentation_delta_apply x
  have hH := neg_res_augmentation_delta_apply H
    (tateMinusTwoTrivialTransferGeneral H x)
  have hpos := ConcreteCategory.congr_hom
    (tateHm1Res_delta_transfer_hom H) x
  simp only [ConcreteCategory.comp_apply] at hpos ⊢
  calc
    tateHm1Res (augmentationIdealRep R G) H
        (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom R G)) x)) =
      tateHm1Res (augmentationIdealRep R G) H
        (-(TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (trivULiftToIntHom R G)) x))) := by rw [hG]
    _ = -(tateHm1Res (augmentationIdealRep R G) H
        (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (trivULiftToIntHom R G)) x))) := map_neg _ _
    _ = -(TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
          (((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom (R := R) H))
            (tateMinusTwoTrivialTransferGeneral H x))) := congrArg Neg.neg hpos
    _ = TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negResTrivULiftToIntHom (R := R) H))
              (tateMinusTwoTrivialTransferGeneral H x)) := hH.symm

/-- The signed augmentation transfer square transported to the categorical augmentation ideal. -/
private theorem categorical_augmentation_transfer
    {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex] :
    ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom R G) ≫
        TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)) ≫
        tateHm1Res (groupRingAugmentationIdeal (R := R) G) H =
      (tateMinusTwoTrivialTransferGeneral H ≫
        (tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom (R := R) H)) ≫
        TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2
            (groupRingAugmentationShortExact (R := R) G)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hcG := ConcreteCategory.congr_hom
    (augmentation_delta_comparison (R := R) G)
    (((tateCohomologyFunctor (-2)).map
      (negTrivULiftToIntHom R G)) x)
  have hnat := ConcreteCategory.congr_hom
    (tateHm1Res_naturality (augmentationIdealComparisonIso (R := R) G).hom H)
    (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negTrivULiftToIntHom R G)) x))
  have htr := ConcreteCategory.congr_hom
    (tateHm1Res_delta_transfer_neg_hom H) x
  have hcH := ConcreteCategory.congr_hom
    (res_augmentation_delta_comparison (R := R) G H)
    (((tateCohomologyFunctor (-2)).map
      (negResTrivULiftToIntHom (R := R) H))
        (tateMinusTwoTrivialTransferGeneral H x))
  simp only [ConcreteCategory.comp_apply] at hcG hnat htr hcH ⊢
  calc
    _ = tateHm1Res (groupRingAugmentationIdeal (R := R) G) H
        (((tateCohomologyFunctor (-1)).map
          (augmentationIdealComparisonIso (R := R) G).hom)
            (TateCohomology.δ
              (augmentationShortComplex_shortExact R G) (-2)
                (((tateCohomologyFunctor (-2)).map
                  (negTrivULiftToIntHom R G)) x))) :=
      congrArg (fun y ↦ tateHm1Res (groupRingAugmentationIdeal (R := R) G) H y)
        hcG.symm
    _ = ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso (R := R) G).hom))
        (tateHm1Res (augmentationIdealRep R G) H
          (TateCohomology.δ
            (augmentationShortComplex_shortExact R G) (-2)
              (((tateCohomologyFunctor (-2)).map
                (negTrivULiftToIntHom R G)) x))) := hnat
    _ = ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso (R := R) G).hom))
        (TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
            (((tateCohomologyFunctor (-2)).map
              (negResTrivULiftToIntHom (R := R) H))
                (tateMinusTwoTrivialTransferGeneral H x))) :=
      congrArg
        (fun y ↦ ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso (R := R) G).hom)) y) htr
    _ = _ := hcH

section GeneralTransferSquare

variable {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
variable (A : Rep R G) (u : ↥(tateCohomology A 2))
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- Transfer in degree minus two followed by the restricted Nakayama map equals the ambient
Nakayama map followed by restriction in degree zero, over an integer coefficient ring.

Proved by combining the explicit transfer square `tateHm1Res_delta_transfer_hom`, naturality of
the class-module connecting morphism `tateHm1Res_delta_naturality`, and the comparison
`nakayamaMapGeneral_eq_dimensionShift`. -/
theorem nakayamaMapGeneral_transfer_restriction :
    tateMinusTwoTrivialTransferGeneral H ≫
        nakayamaMapGeneral (Rep.res H.subtype A) (tateRes2 A H u) =
      nakayamaMapGeneral A u ≫ tateH0Res A H := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hres := ConcreteCategory.congr_hom
    (restrictedNakayamaDimensionShift_eq_nakayamaMap A u H)
    (tateMinusTwoTrivialTransferGeneral H x)
  have hamb := ConcreteCategory.congr_hom
    (nakayamaMapGeneral_eq_dimensionShift A u) x
  have hfac := ConcreteCategory.congr_hom (nakayamaDimensionShift_factorization A u) x
  have hcat := ConcreteCategory.congr_hom
    (categorical_augmentation_transfer (R := R) H) x
  have hclass := ConcreteCategory.congr_hom
    (tateHm1Res_delta_naturality H
      (tateClassModuleShortExact A (tateH2Representative A u)))
    (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negTrivULiftToIntHom R G)) x))
  simp only [ConcreteCategory.comp_apply] at hres hamb hfac hcat hclass ⊢
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (tateClassModuleShortExact A (tateH2Representative A u))) (-1)
      (TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2
          (groupRingAugmentationShortExact (R := R) G)) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom (R := R) H))
            (tateMinusTwoTrivialTransferGeneral H x))) =
    nakayamaMapGeneral (Rep.res H.subtype A) (tateRes2 A H u)
      (tateMinusTwoTrivialTransferGeneral H x) at hres
  change tateHm1Res (groupRingAugmentationIdeal (R := R) G) H
      (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negTrivULiftToIntHom R G)) x)) =
    TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (groupRingAugmentationShortExact (R := R) G)) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negResTrivULiftToIntHom (R := R) H))
          (tateMinusTwoTrivialTransferGeneral H x)) at hcat
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (tateClassModuleShortExact A (tateH2Representative A u))) (-1)
      (tateHm1Res (groupRingAugmentationIdeal (R := R) G) H
        (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom R G)) x))) =
    tateH0Res A H
      (TateCohomology.δ
        (tateClassModuleShortExact A (tateH2Representative A u)) (-1)
        (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom R G)) x))) at hclass
  change nakayamaDimensionShift A u x =
    TateCohomology.δ
      (tateClassModuleShortExact A (tateH2Representative A u)) (-1)
      (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negTrivULiftToIntHom R G)) x)) at hfac
  rw [← hres]
  rw [← hcat]
  rw [hclass]
  rw [← hfac]
  rw [← hamb]

end GeneralTransferSquare

section IntegralTransferSquare

variable {G : Type} [Group G] [Fintype G]
variable (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- Transfer in degree minus two followed by the restricted Nakayama map equals the ambient
Nakayama map followed by restriction in degree zero.

Proved by combining the explicit transfer square `tateHm1Res_delta_transfer_hom`, naturality of
the class-module connecting morphism `tateHm1Res_delta_naturality`, and the comparison
`nakayamaMap_eq_dimensionShift`. -/
theorem nakayamaMap_transfer_restriction :
    tateMinusTwoTrivialTransfer H ≫
        nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u) =
      nakayamaMap A u ≫ tateH0Res A H := by
  rw [← tateMinusTwoTrivialTransferGeneral_int, ← nakayamaMapGeneral_int,
    ← nakayamaMapGeneral_int]
  exact nakayamaMapGeneral_transfer_restriction A u H

end IntegralTransferSquare

end LocalFieldBasics
