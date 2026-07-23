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

* `LocalFieldBasics.nakayamaMap_transfer_restriction`: transfer naturality of the Nakayama map.

This file stays over `ℤ` at `Type 0`: it is stated against `nakayamaDimensionShift`, the
class-module short exact sequences and the `ULift ℤ` abelianization coordinates, whose
interfaces are fixed at integral coefficients.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

noncomputable section

namespace LocalFieldBasics

/-- The signed `ULift ℤ`-to-`ℤ` coefficient morphism in the Nakayama convention. -/
private def negTrivULiftToIntHom (G : Type) [Group G] :
    Rep.trivial ℤ G (ULift.{0} ℤ) ⟶ Rep.trivial ℤ G ℤ :=
  -(trivULiftToIntHom G)

/-- The signed coefficient morphism after restricting the ambient trivial representation. -/
private def negResTrivULiftToIntHom {G : Type} [Group G] (H : Subgroup G) :
    Rep.trivial ℤ H (ULift.{0} ℤ) ⟶
      Rep.res H.subtype (Rep.trivial ℤ G ℤ) :=
  -(resTrivULiftToIntHom H)

/-- The Nakayama dimension shift factors through the signed coefficient map and two connecting
morphisms. -/
private theorem nakayamaDimensionShift_factorization
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) :
    nakayamaDimensionShift A u =
      (tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom G) ≫
        TateCohomology.δ (groupRingAugmentationShortExact G) (-2) ≫
          eqToHom (by rfl) ≫
            TateCohomology.δ
              (tateClassModuleShortExact A (tateH2Representative A u)) (-1) := by
  rfl

/-- The restriction to `H` of the chosen cocycle representing the ambient Tate two-class. -/
private noncomputable def restrictedNakayamaCocycle
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) (H : Subgroup G) :
    groupCohomology.cocycles₂ (Rep.res H.subtype A) :=
  groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A))
    (tateH2Representative A u)

/-- The restricted chosen cocycle represents the Tate restriction of the ambient class. -/
private theorem restrictedNakayamaCocycle_represents
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    ((TateCohomology.isoGroupCohomology
      (R := ℤ) (G := H) 2).app (Rep.res H.subtype A)).inv
        (groupCohomology.H2π (Rep.res H.subtype A)
          (restrictedNakayamaCocycle A u H)) =
      tateRes2 A H u := by
  apply congrArg ((TateCohomology.isoGroupCohomology
    (R := ℤ) (G := H) 2).app (Rep.res H.subtype A)).inv
  calc
    _ = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 2
        (groupCohomology.H2π A (tateH2Representative A u).1) := by
      symm
      simpa only [restrictedNakayamaCocycle] using
        (groupCohomology.H2π_comp_map_apply (f := H.subtype)
          (φ := 𝟙 (Rep.res H.subtype A)) (tateH2Representative A u).1)
    _ = (groupCohomology.resNatTrans (k := ℤ) (f := H.subtype) 2).app A
        (groupCohomology.H2π A (tateH2Representative A u).1) := rfl
    _ = _ := congrArg
      ((groupCohomology.resNatTrans (k := ℤ) (f := H.subtype) 2).app A)
      (tateH2Representative A u).property

/-- A single integral one-chain is a degree-minus-two cycle for the restricted trivial
representation. -/
private lemma restrictedIntTrivialRawCycle
    {G : Type} [Group G] (H : Subgroup G) [Fintype H]
    (k : H) (n : ℤ) :
    ((forget₂ (ModuleCat ℤ) Ab).map
      ((tateComplex (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).d (-2) (-1)))
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
        (Finsupp.single k n)) = 0 := by
  change (inhomogeneousChains
      (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).d 1 0
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
        (Finsupp.single k n)) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (ModuleCat.Hom.hom
      (d₁₀ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))))
      (Finsupp.single k n) = 0 from by
    rw [d₁₀_single]
    show n - n = 0
    simp]
  simp

/-- The signed restricted coefficient map sends the standard `+1` chain to the `-1` chain. -/
private theorem negResTrivULiftToIntHom_chains
    {G : Type} [Group G] (H : Subgroup G) [Fintype H] (k : H) :
    ((forget₂ (ModuleCat ℤ) Ab).map
      ((tateComplex.map (negResTrivULiftToIntHom H)).f (-2)))
      ((chainsIso₁ (Rep.trivial ℤ H (ULift.{0} ℤ))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
      (Finsupp.single k (-1 : ℤ)) := by
  change (chainsMap (MonoidHom.id H) (negResTrivULiftToIntHom H)).f 1
      ((chainsIso₁ (Rep.trivial ℤ H (ULift.{0} ℤ))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
      (Finsupp.single k (-1 : ℤ))
  have hc : (negResTrivULiftToIntHom H).hom (ULift.up 1) = (-1 : ℤ) := by
    change -(ULift.moduleEquiv (R := ℤ))
      (ULift.up 1 : ULift.{0} ℤ) = (-1 : ℤ)
    rfl
  apply (ModuleCat.mono_iff_injective
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).hom).1 inferInstance
  rw [chainsMap_f_1_comp_chainsIso₁_apply]
  simp only [Iso.inv_hom_id_apply]
  ext x
  simp [hc]

/-- Transporting an abelianization generator through the signed restricted coefficient map gives
the raw `-1` cycle. -/
private theorem negResTrivULift_transport_isoAb_symm
    {G : Type} [Group G] (H : Subgroup G) [Fintype H] (k : H) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (negResTrivULiftToIntHom H))
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of k))) =
    (tateComplex (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).homologyπ (-2)
      ((tateComplex (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).cyclesMk
        (i := -2)
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
          (Finsupp.single k (-1 : ℤ)))
        (-1) (by simp) (restrictedIntTrivialRawCycle H k (-1))) := by
  rw [tateMinusTwoTrivialIsoAbelianization_symm_of k]
  rw [tateMap_raw_minusTwo (negResTrivULiftToIntHom H)
    ((chainsIso₁ (Rep.trivial ℤ H (ULift.{0} ℤ))).inv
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
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2) ⟶
      tateCohomology (Rep.res H.subtype A) 0 :=
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let bridge :
      tateCohomology
          ((groupRingAugmentationShortComplex G).map
            (Rep.resFunctor H.subtype)).X₁ (-1) ⟶
        tateCohomology
          ((tateClassModuleShortComplex A c).map
            (Rep.resFunctor H.subtype)).X₃ (-1) :=
    eqToHom (by rfl)
  (tateCohomologyFunctor (-2)).map (negResTrivULiftToIntHom H) ≫
    TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact G)) (-2) ≫
      bridge ≫ TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)) (-1)

/-- The restricted dimension shift evaluates on a standard abelianization generator as the
restricted Nakayama cocycle sum. -/
private theorem restrictedNakayamaDimensionShift_generator
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] (k : H) :
    restrictedNakayamaDimensionShift A u H
        (tateMinusTwoTrivialIsoAbelianization.symm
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
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
    (H : Subgroup G) [Fintype H] :
    restrictedNakayamaDimensionShift A u H =
      nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u) := by
  ext x
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianization (G := H)).symm.surjective x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of k) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of k)
    rw [← hk]
    rfl
  change restrictedNakayamaDimensionShift A u H
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul y.toMul)) =
    nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u)
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul y.toMul))
  rw [hy]
  change restrictedNakayamaDimensionShift A u H
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of k))) =
    nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u)
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of k)))
  rw [restrictedNakayamaDimensionShift_generator A u H k]
  symm
  rw [← restrictedNakayamaCocycle_represents A u H]
  rw [nakayamaMap_apply_of_representative]
  rw [AddEquiv.apply_symm_apply]
  change nakayamaCocycleMap (Rep.res H.subtype A)
      (restrictedNakayamaCocycle A u H)
        (Additive.ofMul (Abelianization.of k)) =
    nakayamaCocycleGeneratorHom (Rep.res H.subtype A)
      (restrictedNakayamaCocycle A u H) (Additive.ofMul k)
  rfl

/-- A single integral one-chain is a degree-minus-two cycle for a trivial representation. -/
private lemma negBridgeIntTrivialRawCycle
    {K : Type} [Group K] [Fintype K] (k : K) (n : ℤ) :
    ((forget₂ (ModuleCat ℤ) Ab).map
      ((tateComplex (Rep.trivial ℤ K ℤ)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial ℤ K ℤ)).inv
        (Finsupp.single k n)) = 0 := by
  change (inhomogeneousChains (Rep.trivial ℤ K ℤ)).d 1 0
      ((chainsIso₁ (Rep.trivial ℤ K ℤ)).inv
        (Finsupp.single k n)) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  simp

/-- The signed ambient coefficient map sends the standard `+1` chain to the `-1` chain. -/
private theorem negTrivULiftToIntHom_chains
    {G : Type} [Group G] [Fintype G] (g : G) :
    ((forget₂ (ModuleCat ℤ) Ab).map
      ((tateComplex.map (negTrivULiftToIntHom G)).f (-2)))
      ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
      (Finsupp.single g (-1 : ℤ)) := by
  change (chainsMap (MonoidHom.id G) (negTrivULiftToIntHom G)).f 1
      ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
      (Finsupp.single g (-1 : ℤ))
  have hc : (negTrivULiftToIntHom G).hom (ULift.up 1) = (-1 : ℤ) := by
    change -(ULift.moduleEquiv (R := ℤ))
      (ULift.up 1 : ULift.{0} ℤ) = (-1 : ℤ)
    rfl
  apply (ModuleCat.mono_iff_injective
    (chainsIso₁ (Rep.trivial ℤ G ℤ)).hom).1 inferInstance
  rw [chainsMap_f_1_comp_chainsIso₁_apply]
  simp only [Iso.inv_hom_id_apply]
  ext x
  simp [hc]

/-- Transporting an abelianization generator through the signed ambient coefficient map gives the
raw `-1` cycle. -/
private theorem negTrivULift_transport_isoAb_symm
    {G : Type} [Group G] [Fintype G] (g : G) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom G))
      (tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul (Abelianization.of g))) =
    (tateComplex (Rep.trivial ℤ G ℤ)).homologyπ (-2)
      ((tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
          (Finsupp.single g (-1 : ℤ)))
        (-1) (by simp) (negBridgeIntTrivialRawCycle g (-1))) := by
  rw [tateMinusTwoTrivialIsoAbelianization_symm_of g]
  rw [tateMap_raw_minusTwo (negTrivULiftToIntHom G)
    ((chainsIso₁ (Rep.trivial ℤ G (ULift.{0} ℤ))).inv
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
    {G : Type} [Group G] [Fintype G]
    (x : tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) :
    TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
        (((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom G)) x) =
      -TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
        (((tateCohomologyFunctor (-2)).map (trivULiftToIntHom G)) x) := by
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianization (G := G)).symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of g) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of g)
    rw [← hg]
    rfl
  rw [hy, negTrivULift_transport_isoAb_symm g,
    trivULift_transport_isoAb_symm g (negBridgeIntTrivialRawCycle g 1)]
  have hraw := raw_single_one_eq_neg (Rep.trivial ℤ G ℤ) g (1 : ℤ)
    (negBridgeIntTrivialRawCycle g 1) (negBridgeIntTrivialRawCycle g (-1))
  have hraw' := congrArg Neg.neg hraw
  rw [show (tateComplex (Rep.trivial ℤ G ℤ)).homologyπ (-2)
      ((tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
          (Finsupp.single g (-1 : ℤ))) (-1) (by simp)
            (negBridgeIntTrivialRawCycle g (-1))) =
      -((tateComplex (Rep.trivial ℤ G ℤ)).homologyπ (-2)
        ((tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial ℤ G ℤ)).inv
            (Finsupp.single g (1 : ℤ))) (-1) (by simp)
              (negBridgeIntTrivialRawCycle g 1))) from by
        simpa using hraw'.symm]
  exact map_neg _ _

/-- On restricted degree-minus-two classes, the signed augmentation connecting map is the negative
of the unsigned one. -/
private theorem neg_res_augmentation_delta_apply
    {G : Type} [Group G] (H : Subgroup G) [Fintype H]
    (x : tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2)) :
    TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom H)) x) =
      -TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
        (((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom H)) x) := by
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianization (G := H)).symm.surjective x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of k) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of k)
    rw [← hk]
    rfl
  rw [hy, negResTrivULift_transport_isoAb_symm H k,
    resTrivULift_transport_isoAb_symm H k (restrictedIntTrivialRawCycle H k 1)]
  have hraw := raw_single_one_eq_neg
    (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) k (1 : ℤ)
      (restrictedIntTrivialRawCycle H k 1)
      (restrictedIntTrivialRawCycle H k (-1))
  have hraw' := congrArg Neg.neg hraw
  rw [show (tateComplex
      (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).homologyπ (-2)
      ((tateComplex
        (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
          (Finsupp.single k (-1 : ℤ))) (-1) (by simp)
            (restrictedIntTrivialRawCycle H k (-1))) =
      -((tateComplex
        (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).homologyπ (-2)
        ((tateComplex
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).inv
            (Finsupp.single k (1 : ℤ))) (-1) (by simp)
              (restrictedIntTrivialRawCycle H k 1))) from by
        simpa using hraw'.symm]
  exact map_neg _ _

/-- The explicit augmentation transfer square with the signed Nakayama coefficient convention. -/
private theorem tateHm1Res_delta_transfer_neg_hom
    {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex] :
    ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom G) ≫
        TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)) ≫
        tateHm1Res (augmentationIdealRep ℤ G) H =
      (tateMinusTwoTrivialTransfer H ≫
        (tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom H)) ≫
        TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hG := neg_augmentation_delta_apply x
  have hH := neg_res_augmentation_delta_apply H
    (tateMinusTwoTrivialTransfer H x)
  have hpos := ConcreteCategory.congr_hom
    (tateHm1Res_delta_transfer_hom H) x
  simp only [ConcreteCategory.comp_apply] at hpos ⊢
  calc
    tateHm1Res (augmentationIdealRep ℤ G) H
        (TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom G)) x)) =
      tateHm1Res (augmentationIdealRep ℤ G) H
        (-(TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (trivULiftToIntHom G)) x))) := by rw [hG]
    _ = -(tateHm1Res (augmentationIdealRep ℤ G) H
        (TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (trivULiftToIntHom G)) x))) := map_neg _ _
    _ = -(TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
          (((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom H))
            (tateMinusTwoTrivialTransfer H x))) := congrArg Neg.neg hpos
    _ = TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negResTrivULiftToIntHom H))
              (tateMinusTwoTrivialTransfer H x)) := hH.symm

/-- The signed augmentation transfer square transported to the categorical augmentation ideal. -/
private theorem categorical_augmentation_transfer
    {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex] :
    ((tateCohomologyFunctor (-2)).map (negTrivULiftToIntHom G) ≫
        TateCohomology.δ (groupRingAugmentationShortExact G) (-2)) ≫
        tateHm1Res (groupRingAugmentationIdeal G) H =
      (tateMinusTwoTrivialTransfer H ≫
        (tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom H)) ≫
        TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2
            (groupRingAugmentationShortExact G)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hcG := ConcreteCategory.congr_hom
    (augmentation_delta_comparison G)
    (((tateCohomologyFunctor (-2)).map
      (negTrivULiftToIntHom G)) x)
  have hnat := ConcreteCategory.congr_hom
    (tateHm1Res_naturality (augmentationIdealComparisonIso G).hom H)
    (TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negTrivULiftToIntHom G)) x))
  have htr := ConcreteCategory.congr_hom
    (tateHm1Res_delta_transfer_neg_hom H) x
  have hcH := ConcreteCategory.congr_hom
    (res_augmentation_delta_comparison G H)
    (((tateCohomologyFunctor (-2)).map
      (negResTrivULiftToIntHom H))
        (tateMinusTwoTrivialTransfer H x))
  simp only [ConcreteCategory.comp_apply] at hcG hnat htr hcH ⊢
  calc
    _ = tateHm1Res (groupRingAugmentationIdeal G) H
        (((tateCohomologyFunctor (-1)).map
          (augmentationIdealComparisonIso G).hom)
            (TateCohomology.δ
              (augmentationShortComplex_shortExact ℤ G) (-2)
                (((tateCohomologyFunctor (-2)).map
                  (negTrivULiftToIntHom G)) x))) :=
      congrArg (fun y ↦ tateHm1Res (groupRingAugmentationIdeal G) H y)
        hcG.symm
    _ = ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso G).hom))
        (tateHm1Res (augmentationIdealRep ℤ G) H
          (TateCohomology.δ
            (augmentationShortComplex_shortExact ℤ G) (-2)
              (((tateCohomologyFunctor (-2)).map
                (negTrivULiftToIntHom G)) x))) := hnat
    _ = ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso G).hom))
        (TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
            (((tateCohomologyFunctor (-2)).map
              (negResTrivULiftToIntHom H))
                (tateMinusTwoTrivialTransfer H x))) :=
      congrArg
        (fun y ↦ ((tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso G).hom)) y) htr
    _ = _ := hcH

section

variable {G : Type} [Group G] [Fintype G]
variable (A : Rep ℤ G) (u : ↥(tateCohomology A 2))
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

local instance : Fintype (G ⧸ H) := Fintype.ofFinite _

/-- Transfer in degree minus two followed by the restricted Nakayama map equals the ambient
Nakayama map followed by restriction in degree zero.

Proved by combining the explicit transfer square `tateHm1Res_delta_transfer_hom`, naturality of
the class-module connecting morphism `tateHm1Res_delta_naturality`, and the comparison
`nakayamaMap_eq_dimensionShift`. -/
theorem nakayamaMap_transfer_restriction :
    tateMinusTwoTrivialTransfer H ≫
        nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u) =
      nakayamaMap A u ≫ tateH0Res A H := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hres := ConcreteCategory.congr_hom
    (restrictedNakayamaDimensionShift_eq_nakayamaMap A u H)
    (tateMinusTwoTrivialTransfer H x)
  have hamb := ConcreteCategory.congr_hom
    (nakayamaMap_eq_dimensionShift A u) x
  have hfac := ConcreteCategory.congr_hom (nakayamaDimensionShift_factorization A u) x
  have hcat := ConcreteCategory.congr_hom
    (categorical_augmentation_transfer H) x
  have hclass := ConcreteCategory.congr_hom
    (tateHm1Res_delta_naturality H
      (tateClassModuleShortExact A (tateH2Representative A u)))
    (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negTrivULiftToIntHom G)) x))
  simp only [ConcreteCategory.comp_apply] at hres hamb hfac hcat hclass ⊢
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (tateClassModuleShortExact A (tateH2Representative A u))) (-1)
      (TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2
          (groupRingAugmentationShortExact G)) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negResTrivULiftToIntHom H))
            (tateMinusTwoTrivialTransfer H x))) =
    nakayamaMap (Rep.res H.subtype A) (tateRes2 A H u)
      (tateMinusTwoTrivialTransfer H x) at hres
  change tateHm1Res (groupRingAugmentationIdeal G) H
      (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negTrivULiftToIntHom G)) x)) =
    TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (groupRingAugmentationShortExact G)) (-2)
      (((tateCohomologyFunctor (-2)).map
        (negResTrivULiftToIntHom H))
          (tateMinusTwoTrivialTransfer H x)) at hcat
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2
        (tateClassModuleShortExact A (tateH2Representative A u))) (-1)
      (tateHm1Res (groupRingAugmentationIdeal G) H
        (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom G)) x))) =
    tateH0Res A H
      (TateCohomology.δ
        (tateClassModuleShortExact A (tateH2Representative A u)) (-1)
        (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
          (((tateCohomologyFunctor (-2)).map
            (negTrivULiftToIntHom G)) x))) at hclass
  change nakayamaDimensionShift A u x =
    TateCohomology.δ
      (tateClassModuleShortExact A (tateH2Representative A u)) (-1)
      (TateCohomology.δ (groupRingAugmentationShortExact G) (-2)
        (((tateCohomologyFunctor (-2)).map
          (negTrivULiftToIntHom G)) x)) at hfac
  rw [← hres]
  rw [← hcat]
  rw [hclass]
  rw [← hfac]
  rw [← hamb]

end

end LocalFieldBasics
