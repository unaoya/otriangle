import Otriangle.LFB.Tate.VerlagerungKey
import Otriangle.LFB.Tate.NakayamaNaturalityEndpoints

/-!
# Verlagerung in degree minus two

This file packages the generator-level Verlagerung computation as a morphism on Tate
cohomology.  The endpoint is defined entirely in the standard abelianization coordinates, and
the main comparison removes the raw-cycle side conditions from
`tateHm1Res_delta_transfer`.

## Coefficients and universes

The transfer endpoint comes in two shapes.  `tateMinusTwoTrivialTransferGeneral` is stated for
`{R G : Type u}` over an integer coefficient ring, in the abelianization coordinates of
`tateMinusTwoTrivialIsoAbelianizationGeneral`; `tateMinusTwoTrivialTransfer` keeps the former
`Type 0` integral form, which the finite-layer Artin naturality files unfold definitionally.
The two agree at `R := ℤ` by `tateMinusTwoTrivialTransferGeneral_int`.
-/

open CategoryTheory groupHomology Rep

noncomputable section

namespace LocalFieldBasics

universe u

section GeneralTransferEndpoint

variable {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- The additive transfer endpoint in the standard degree-minus-two coordinates, over an
integer coefficient ring. -/
private noncomputable def tateMinusTwoTrivialTransferAddGeneral :
    ↑(tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) →+
      ↑(tateCohomology (Rep.trivial R ↥H (ULift.{u} R)) (-2)) :=
  let eG := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)
  let tr : G →* Abelianization ↥H :=
    MonoidHom.transfer (Abelianization.of (G := ↥H))
  let trAb : Abelianization G →* Abelianization ↥H := Abelianization.lift tr
  eH.symm.toAddMonoidHom.comp (trAb.toAdditive.comp eG.toAddMonoidHom)

/-- The `R`-linear transfer endpoint in the standard degree-minus-two coordinates. -/
private noncomputable def tateMinusTwoTrivialTransferLinearGeneral :
    ↑(tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) →ₗ[R]
      ↑(tateCohomology (Rep.trivial R ↥H (ULift.{u} R)) (-2)) :=
  { toFun := tateMinusTwoTrivialTransferAddGeneral H
    map_add' := (tateMinusTwoTrivialTransferAddGeneral H).map_add
    map_smul' := by
      intro r x
      change tateMinusTwoTrivialTransferAddGeneral H (r • x) =
        r • tateMinusTwoTrivialTransferAddGeneral H x
      rw [smul_eq_intRingEquiv_zsmul r x,
        smul_eq_intRingEquiv_zsmul r (tateMinusTwoTrivialTransferAddGeneral H x)]
      exact (tateMinusTwoTrivialTransferAddGeneral H).map_zsmul _ x }

/-- The transfer map on degree-minus-two Tate cohomology over an integer coefficient ring,
defined in abelianization coordinates. -/
noncomputable def tateMinusTwoTrivialTransferGeneral :
    tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2) ⟶
      tateCohomology (Rep.trivial R ↥H (ULift.{u} R)) (-2) :=
  ModuleCat.ofHom (tateMinusTwoTrivialTransferLinearGeneral H)

/-- In the standard degree-minus-two coordinates, the Tate transfer is the lift of the
group-theoretic transfer to abelianizations. -/
theorem tateMinusTwoTrivialTransferGeneral_isoAb
    (x : tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) :
    tateMinusTwoTrivialIsoAbelianizationGeneral
        (tateMinusTwoTrivialTransferGeneral H x) =
      (Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := ↥H)))).toAdditive
          (tateMinusTwoTrivialIsoAbelianizationGeneral x) := by
  change tateMinusTwoTrivialIsoAbelianizationGeneral
      (ModuleCat.Hom.hom (tateMinusTwoTrivialTransferGeneral H) x) = _
  rw [show tateMinusTwoTrivialTransferGeneral H =
      ModuleCat.ofHom (tateMinusTwoTrivialTransferLinearGeneral H) from rfl]
  rw [ModuleCat.hom_ofHom]
  change tateMinusTwoTrivialIsoAbelianizationGeneral
      (tateMinusTwoTrivialTransferAddGeneral H x) = _
  unfold tateMinusTwoTrivialTransferAddGeneral
  simp only [AddMonoidHom.comp_apply]
  exact tateMinusTwoTrivialIsoAbelianizationGeneral.apply_symm_apply _

/-- The Tate transfer sends the inverse image of an ambient group generator to the inverse image
of its group-theoretic transfer. -/
theorem tateMinusTwoTrivialTransferGeneral_symm_of (g : G) :
    tateMinusTwoTrivialTransferGeneral H
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
          (Additive.ofMul (Abelianization.of g))) =
      (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul
          (MonoidHom.transfer (Abelianization.of (G := ↥H)) g)) := by
  apply tateMinusTwoTrivialIsoAbelianizationGeneral.injective
  rw [tateMinusTwoTrivialTransferGeneral_isoAb H]
  rw [AddEquiv.apply_symm_apply]
  change Additive.ofMul
      (Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := ↥H)))
          (Abelianization.of g)) = _
  rw [Abelianization.lift_apply_of]
  rw [AddEquiv.apply_symm_apply]

end GeneralTransferEndpoint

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

/-- At integral coefficients the universe-polymorphic degree-minus-two transfer is the integral
one. -/
theorem tateMinusTwoTrivialTransferGeneral_int :
    tateMinusTwoTrivialTransferGeneral (R := ℤ) H =
      tateMinusTwoTrivialTransfer H := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (tateMinusTwoTrivialIsoAbelianizationGeneral (R := ℤ) (G := ↥H)).symm
      ((Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := ↥H)))).toAdditive
          (tateMinusTwoTrivialIsoAbelianizationGeneral x)) =
    tateMinusTwoTrivialIsoAbelianization.symm
      ((Abelianization.lift
        (MonoidHom.transfer (Abelianization.of (G := ↥H)))).toAdditive
          (tateMinusTwoTrivialIsoAbelianization x))
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_int,
    tateMinusTwoTrivialIsoAbelianizationGeneral_symm_int]

end TransferEndpoint

section CycleConditions

variable {R : Type u} [CommRing R]

/-- Every raw generator with trivial coefficients is a degree-minus-two cycle. -/
private lemma intTrivial_raw_cycle
    {K : Type u} [Group K] [Fintype K] (k : K) (n : R) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R K R)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R K R)).inv
        (Finsupp.single k n)) = 0 := by
  change (inhomogeneousChains (Rep.trivial R K R)).d 1 0
      ((chainsIso₁ (Rep.trivial R K R)).inv
        (Finsupp.single k n)) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  simp

/-- Every raw generator for a restricted trivial coefficient is a degree-minus-two cycle. -/
private lemma resIntTrivial_raw_cycle
    {G : Type u} [Group G] (H : Subgroup G) [Fintype H] (k : H) (n : R) :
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
    show n - n = 0
    simp]
  simp

end CycleConditions

section DimensionShiftComparison

variable {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] [H.FiniteIndex]

/-- The explicit degree-minus-one restriction conjugates the augmentation connecting maps to
the group-theoretic transfer on all degree-minus-two Tate classes. -/
theorem tateHm1Res_delta_transfer_hom :
    ((tateCohomologyFunctor (-2)).map (trivULiftToIntHom R G) ≫
        TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)) ≫
        tateHm1Res (augmentationIdealRep R G) H =
      (tateMinusTwoTrivialTransferGeneral H ≫
        (tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom (R := R) H)) ≫
        TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm.surjective x
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y.toMul
  have hy : y = Additive.ofMul (Abelianization.of g) := by
    change Additive.ofMul y.toMul = Additive.ofMul (Abelianization.of g)
    rw [← hg]
    rfl
  rw [hy]
  change tateHm1Res (augmentationIdealRep R G) H
      (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        (((tateCohomologyFunctor (-2)).map (trivULiftToIntHom R G))
          ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
            (Additive.ofMul (Abelianization.of g))))) =
    TateCohomology.δ
      (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
      (((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom (R := R) H))
        (tateMinusTwoTrivialTransferGeneral H
          ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
            (Additive.ofMul (Abelianization.of g)))))
  rw [tateMinusTwoTrivialTransferGeneral_symm_of H g]
  exact tateHm1Res_delta_transfer H g
    (intTrivial_raw_cycle g 1)
    (intTrivial_raw_cycle g (-1))
    (fun k => resIntTrivial_raw_cycle H k 1)
    (fun k => resIntTrivial_raw_cycle H k (-1))

end DimensionShiftComparison

section GeneralTransferAlongEquivalence

variable {R G J : Type u} [CommRing R] [IsIntegerRing R]
  [Group G] [Fintype G] [Group J] [Fintype J]
variable (H : Subgroup G) [Fintype H] [H.FiniteIndex]

/-- The degree-minus-two transfer transported from a literal subgroup to an equivalent target
group, over an integer coefficient ring. -/
noncomputable def tateMinusTwoTrivialTransferOfMulEquivGeneral (e : H ≃* J) :
    tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2) ⟶
      tateCohomology (Rep.trivial R J (ULift.{u} R)) (-2) :=
  tateMinusTwoTrivialTransferGeneral H ≫
    tateMinusTwoTrivialMapGeneral e.toMonoidHom

/-- On ambient generators, transfer followed by a subgroup equivalence is the induced map on
the transferred abelianization class. -/
theorem tateMinusTwoTrivialTransferOfMulEquivGeneral_symm_of
    (e : H ≃* J) (g : G) :
    tateMinusTwoTrivialTransferOfMulEquivGeneral H e
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
          (Additive.ofMul (Abelianization.of g))) =
      (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := J)).symm
        (Additive.ofMul
          (Abelianization.map e.toMonoidHom
            (MonoidHom.transfer (Abelianization.of (G := ↥H)) g))) := by
  change tateMinusTwoTrivialMapGeneral e.toMonoidHom
      (tateMinusTwoTrivialTransferGeneral H
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
          (Additive.ofMul (Abelianization.of g)))) = _
  rw [tateMinusTwoTrivialTransferGeneral_symm_of H g]
  apply tateMinusTwoTrivialIsoAbelianizationGeneral.injective
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_map]
  rw [AddEquiv.apply_symm_apply]
  rw [AddEquiv.apply_symm_apply]
  change Additive.ofMul _ = Additive.ofMul _
  rfl

end GeneralTransferAlongEquivalence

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

/-- At integral coefficients the universe-polymorphic transported transfer is the integral
one. -/
theorem tateMinusTwoTrivialTransferOfMulEquivGeneral_int (e : H ≃* J) :
    tateMinusTwoTrivialTransferOfMulEquivGeneral (R := ℤ) H e =
      tateMinusTwoTrivialTransferOfMulEquiv H e := by
  change tateMinusTwoTrivialTransferGeneral (R := ℤ) H ≫
      tateMinusTwoTrivialMapGeneral (R := ℤ) e.toMonoidHom =
    tateMinusTwoTrivialTransfer H ≫ tateMinusTwoTrivialMap e.toMonoidHom
  rw [tateMinusTwoTrivialTransferGeneral_int, tateMinusTwoTrivialMapGeneral_int]

end TransferAlongEquivalence

end LocalFieldBasics
