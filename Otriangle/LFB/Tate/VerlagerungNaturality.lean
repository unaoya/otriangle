import Otriangle.LFB.Tate.VerlagerungKey
import Otriangle.LFB.Tate.NakayamaNaturalityEndpoints

/-!
# Verlagerung in degree minus two

This file packages the generator-level Verlagerung computation as a morphism on Tate
cohomology.  The endpoint is defined entirely in the standard abelianization coordinates, and
the main comparison removes the raw-cycle side conditions from
`tateHm1Res_delta_transfer`.

This file stays over `ℤ` at `Type 0`: every statement concerns the trivial *integral*
representation on `ULift ℤ` and `tateMinusTwoTrivialIsoAbelianization`, which are fixed at
integral coefficients.
-/

open CategoryTheory groupHomology Rep

noncomputable section

namespace LocalFieldBasics

section TransferEndpoint

variable {G : Type} [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- The additive transfer endpoint in the standard degree-minus-two coordinates. -/
private noncomputable def tateMinusTwoTrivialTransferAdd :
    ↑(tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) →+
      ↑(tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2)) :=
  let eG := tateMinusTwoTrivialIsoAbelianization (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianization (G := H)
  let tr : G →* Abelianization H :=
    MonoidHom.transfer (Abelianization.of (G := H))
  let trAb : Abelianization G →* Abelianization H := Abelianization.lift tr
  eH.symm.toAddMonoidHom.comp (trAb.toAdditive.comp eG.toAddMonoidHom)

/-- The integral-linear transfer endpoint in the standard degree-minus-two coordinates. -/
private noncomputable def tateMinusTwoTrivialTransferLinear :
    ↑(tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) →ₗ[ℤ]
      ↑(tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2)) :=
  { toFun := tateMinusTwoTrivialTransferAdd H
    map_add' := (tateMinusTwoTrivialTransferAdd H).map_add
    map_smul' := by
      intro n x
      convert! (tateMinusTwoTrivialTransferAdd H).map_zsmul n x using 1
      · exact congrArg (tateMinusTwoTrivialTransferAdd H)
          (int_smul_eq_zsmul _ _ _)
      · exact int_smul_eq_zsmul _ _ _ }

/-- The transfer map on degree-minus-two Tate cohomology, defined in abelianization
coordinates. -/
noncomputable def tateMinusTwoTrivialTransfer :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2) ⟶
      tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2) :=
  ModuleCat.ofHom (tateMinusTwoTrivialTransferLinear H)

/-- In the standard degree-minus-two coordinates, the Tate transfer is the lift of the
group-theoretic transfer to abelianizations. -/
theorem tateMinusTwoTrivialTransfer_isoAb
    (x : tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) :
    tateMinusTwoTrivialIsoAbelianization
        (tateMinusTwoTrivialTransfer H x) =
      (Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := H)))).toAdditive
          (tateMinusTwoTrivialIsoAbelianization x) := by
  change tateMinusTwoTrivialIsoAbelianization
      (ModuleCat.Hom.hom (tateMinusTwoTrivialTransfer H) x) = _
  rw [show tateMinusTwoTrivialTransfer H =
      ModuleCat.ofHom (tateMinusTwoTrivialTransferLinear H) from rfl]
  rw [ModuleCat.hom_ofHom]
  change tateMinusTwoTrivialIsoAbelianization
      (tateMinusTwoTrivialTransferAdd H x) = _
  unfold tateMinusTwoTrivialTransferAdd
  simp only [AddMonoidHom.comp_apply]
  exact tateMinusTwoTrivialIsoAbelianization.apply_symm_apply _

/-- The Tate transfer sends the inverse image of an ambient group generator to the inverse image
of its group-theoretic transfer. -/
theorem tateMinusTwoTrivialTransfer_symm_of (g : G) :
    tateMinusTwoTrivialTransfer H
        (tateMinusTwoTrivialIsoAbelianization.symm
          (Additive.ofMul (Abelianization.of g))) =
      tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul
          (MonoidHom.transfer (Abelianization.of (G := H)) g)) := by
  apply tateMinusTwoTrivialIsoAbelianization.injective
  rw [tateMinusTwoTrivialTransfer_isoAb H]
  rw [AddEquiv.apply_symm_apply]
  change Additive.ofMul
      (Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := H)))
          (Abelianization.of g)) = _
  rw [Abelianization.lift_apply_of]
  rw [AddEquiv.apply_symm_apply]

end TransferEndpoint

section CycleConditions

/-- Every raw generator with integral trivial coefficients is a degree-minus-two cycle. -/
private lemma intTrivial_raw_cycle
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

/-- Every raw generator for a restricted trivial coefficient is a degree-minus-two cycle. -/
private lemma resIntTrivial_raw_cycle
    {G : Type} [Group G] (H : Subgroup G) [Fintype H] (k : H) (n : ℤ) :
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

end CycleConditions

section DimensionShiftComparison

variable {G : Type} [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex]

/-- The explicit degree-minus-one restriction conjugates the augmentation connecting maps to
the group-theoretic transfer on all degree-minus-two Tate classes. -/
theorem tateHm1Res_delta_transfer_hom :
    ((tateCohomologyFunctor (-2)).map (trivULiftToIntHom G) ≫
        TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)) ≫
        tateHm1Res (augmentationIdealRep ℤ G) H =
      (tateMinusTwoTrivialTransfer H ≫
        (tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom H)) ≫
        TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianization (G := G)).symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of g) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of g)
    rw [← hg]
    rfl
  rw [hy]
  change tateHm1Res (augmentationIdealRep ℤ G) H
      (TateCohomology.δ (augmentationShortComplex_shortExact ℤ G) (-2)
        (((tateCohomologyFunctor (-2)).map (trivULiftToIntHom G))
          (tateMinusTwoTrivialIsoAbelianization.symm
            (Additive.ofMul (Abelianization.of g))))) =
    TateCohomology.δ
      (resAugmentationShortComplex_shortExact (H := H) (R := ℤ)) (-2)
      (((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom H))
        (tateMinusTwoTrivialTransfer H
          (tateMinusTwoTrivialIsoAbelianization.symm
            (Additive.ofMul (Abelianization.of g)))))
  rw [tateMinusTwoTrivialTransfer_symm_of H g]
  exact tateHm1Res_delta_transfer H g
    (intTrivial_raw_cycle g 1)
    (intTrivial_raw_cycle g (-1))
    (fun k => resIntTrivial_raw_cycle H k 1)
    (fun k => resIntTrivial_raw_cycle H k (-1))

end DimensionShiftComparison

section TransferAlongEquivalence

variable {G J : Type} [Group G] [Fintype G] [Group J] [Fintype J]
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- The degree-minus-two transfer transported from a literal subgroup to an equivalent target
group. -/
noncomputable def tateMinusTwoTrivialTransferOfMulEquiv (e : H ≃* J) :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2) ⟶
      tateCohomology (Rep.trivial ℤ J (ULift.{0} ℤ)) (-2) :=
  tateMinusTwoTrivialTransfer H ≫ tateMinusTwoTrivialMap e.toMonoidHom

/-- On ambient generators, transfer followed by a subgroup equivalence is the induced map on
the transferred abelianization class. -/
theorem tateMinusTwoTrivialTransferOfMulEquiv_symm_of
    (e : H ≃* J) (g : G) :
    tateMinusTwoTrivialTransferOfMulEquiv H e
        (tateMinusTwoTrivialIsoAbelianization.symm
          (Additive.ofMul (Abelianization.of g))) =
      tateMinusTwoTrivialIsoAbelianization.symm
        (Additive.ofMul
          (Abelianization.map e.toMonoidHom
            (MonoidHom.transfer (Abelianization.of (G := H)) g))) := by
  change tateMinusTwoTrivialMap e.toMonoidHom
      (tateMinusTwoTrivialTransfer H
        (tateMinusTwoTrivialIsoAbelianization.symm
          (Additive.ofMul (Abelianization.of g)))) = _
  rw [tateMinusTwoTrivialTransfer_symm_of H g]
  apply tateMinusTwoTrivialIsoAbelianization.injective
  rw [tateMinusTwoTrivialIsoAbelianization_map]
  rw [AddEquiv.apply_symm_apply]
  rw [AddEquiv.apply_symm_apply]
  change Additive.ofMul _ = Additive.ofMul _
  rfl

end TransferAlongEquivalence

end LocalFieldBasics
