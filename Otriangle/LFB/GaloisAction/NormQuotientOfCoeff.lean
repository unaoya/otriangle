import Otriangle.LFB.GaloisAction.UnramifiedIntegerUnitsOfCoeff

/-!
# The degree-zero unit endpoint over an arbitrary integer coefficient ring

`tate_zero_units_iso_normQuotient` identifies the degree-zero Tate cohomology of the Galois-unit
representation with the quotient of the base-field unit group by the image of the field norm.
Its statement passes through `tateCohomology`, hence pins the base field to `Type 0` as long as
the coefficient ring is `ℤ`.  This module rebuilds the identification with the coefficient ring
as a parameter, so that a base field in any universe becomes available.

The construction is the one of `GaloisDeepUnits`, with the representation norm computed through
`toMul_norm_repOfCoeff` rather than through mathlib's `Type 0`-fixed
`groupCohomology.norm_ofAlgebraAutOnUnits_eq`.

## Main results

* `LocalFieldBasics.repNorm_eq_algebraNormOfCoeff`: the representation norm is the field norm.
* `LocalFieldBasics.tate_zero_units_iso_normQuotientOfCoeff`: the degree-zero identification.
* `LocalFieldBasics.tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff`: its representative
  formula.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-- An additive subgroup of a module over an integer coefficient ring is a submodule: scalar
multiplication is integral multiplication transported along the chosen isomorphism. -/
def coeffAddSubgroupSubmodule {R : Type u} [CommRing R] [IsIntegerRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (H : AddSubgroup M) : Submodule R M where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' r x hx := by
    rw [smul_eq_intRingEquiv_zsmul (R := R)]
    exact H.zsmul_mem hx _

section NormQuotientOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]

/-- **The representation norm on Galois units is the field norm**, over an arbitrary integer
coefficient ring.  This is `repNorm_eq_algebraNorm` without the `Type 0` restriction that
mathlib's `groupCohomology.norm_ofAlgebraAutOnUnits_eq` imposes. -/
theorem repNorm_eq_algebraNormOfCoeff (x : Lˣ) :
    (galUnitsOfCoeff R k L).norm.hom (Additive.ofMul x) =
      Additive.ofMul (Units.map (algebraMap k L).toMonoidHom
        (fieldNormUnits (k := k) (L := L) x)) := by
  have key : Additive.toMul (α := Lˣ)
      ((galUnitsOfCoeff R k L).ρ.norm (Additive.ofMul (α := Lˣ) x)) =
      Units.map (algebraMap k L).toMonoidHom (fieldNormUnits (k := k) (L := L) x) := by
    apply Units.ext
    have hnorm :
        ((galUnitsOfCoeff R k L).ρ.norm (Additive.ofMul (α := Lˣ) x) : Additive Lˣ) =
          ∑ σ : L ≃ₐ[k] L, (Additive.ofMul (α := Lˣ) (σ • x)) := by
      simp only [Representation.norm]
      exact LinearMap.sum_apply _ _ _
    rw [hnorm, toMul_sum]
    change (∏ σ : L ≃ₐ[k] L, (σ • x : Lˣ) : Lˣ).val =
      algebraMap k L (Algebra.norm k ((x : Lˣ) : L))
    rw [← Units.coeHom_apply, map_prod, Algebra.norm_eq_prod_automorphisms]
    rfl
  exact (Additive.toMul (α := Lˣ)).injective key

/-- The additive group of Galois-invariant units is the additive group of base-field units, over
an arbitrary integer coefficient ring. -/
private noncomputable def galUnitsInvariantsAddEquivOfCoeff :
    Representation.invariants (galUnitsOfCoeff R k L).ρ ≃+ Additive kˣ := by
  let eTop : Representation.invariants (galUnitsOfCoeff R k L).ρ ≃+
      Representation.invariants
        ((galUnitsOfCoeff R k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) :=
    { toFun := fun x => ⟨x.1, fun g => x.2 g.1⟩
      invFun := fun x => ⟨x.1, fun g => x.2 ⟨g, Subgroup.mem_top g⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl }
  let hff : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) =
      (⊥ : IntermediateField k L) := IsGalois.fixedField_top
  let eField : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) ≃ₐ[k] k :=
    (IntermediateField.equivOfEq hff).trans (IntermediateField.botEquiv k L)
  let eMulTop : Multiplicative (Representation.invariants
      ((galUnitsOfCoeff R k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype)) ≃* kˣ :=
    (units_fixedPoints_eq_fixedField_units (k := k) (L := L)
      (⊤ : Subgroup (L ≃ₐ[k] L))).trans (Units.mapEquiv eField.toMulEquiv)
  let eAddTop : Representation.invariants
      ((galUnitsOfCoeff R k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) ≃+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (eMulTop (Multiplicative.ofAdd x))
      invFun := fun v => (eMulTop.symm (Additive.toMul (α := kˣ) v)).toAdd
      left_inv := fun x =>
        congrArg Multiplicative.toAdd (eMulTop.left_inv (Multiplicative.ofAdd x))
      right_inv := fun v =>
        congrArg Additive.ofMul (eMulTop.right_inv (Additive.toMul (α := kˣ) v))
      map_add' := fun x y => by
        apply (Additive.toMul (α := kˣ)).injective
        exact eMulTop.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
  exact eTop.trans eAddTop

/-- Extending an invariant base-field unit back to `L` recovers its ambient Galois-invariant
unit, over an arbitrary integer coefficient ring. -/
private lemma algebraMap_galUnitsInvariantsAddEquivOfCoeff
    (x : Representation.invariants (galUnitsOfCoeff R k L).ρ) :
    algebraMap k L
        ((Additive.toMul (α := kˣ)
          (galUnitsInvariantsAddEquivOfCoeff R (k := k) (L := L) x) : kˣ) : k) =
      ((Additive.toMul (show Additive Lˣ from x.1) : Lˣ) : L) := by
  let xTop : Representation.invariants
      ((galUnitsOfCoeff R k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) :=
    ⟨x.1, fun g => x.2 g.1⟩
  let hff : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) =
      (⊥ : IntermediateField k L) := IsGalois.fixedField_top
  let eField : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) ≃ₐ[k] k :=
    (IntermediateField.equivOfEq hff).trans (IntermediateField.botEquiv k L)
  let v := units_fixedPoints_eq_fixedField_units (k := k) (L := L)
    (⊤ : Subgroup (L ≃ₐ[k] L)) (Multiplicative.ofAdd xTop)
  have heField (z : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L))) :
      algebraMap k L (eField z) = (z : L) := by
    let y : (⊥ : IntermediateField k L) := IntermediateField.equivOfEq hff z
    have hy := congrArg (fun w : (⊥ : IntermediateField k L) => (w : L))
      ((IntermediateField.botEquiv k L).symm_apply_apply y)
    change algebraMap k L (IntermediateField.botEquiv k L y) = (y : L) at hy
    change algebraMap k L
      (IntermediateField.botEquiv k L (IntermediateField.equivOfEq hff z)) = (z : L)
    exact hy
  change algebraMap k L ((Units.mapEquiv eField.toMulEquiv v : kˣ) : k) = _
  rw [Units.coe_mapEquiv]
  exact heField v.val

/-- The concrete invariant kernel in the Tate `H⁰` short complex is linearly equivalent to the
additive group of base-field units, over an arbitrary integer coefficient ring. -/
private noncomputable def galUnitsInvariantsLinearEquivOfCoeff :
    LinearMap.ker (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).g) ≃ₗ[R] Additive kˣ :=
  (LinearEquiv.ofEq _ _
      (Rep.TateLowDegree.tateH0_ker_eq_invariants (galUnitsOfCoeff R k L))).trans
    (coeffAddLinearEquiv (galUnitsInvariantsAddEquivOfCoeff R (k := k) (L := L)))

/-- Under `galUnitsInvariantsLinearEquivOfCoeff`, the representation norm is the field norm. -/
private lemma galUnitsInvariantsLinearEquivOfCoeff_norm (x : Additive Lˣ) :
    Additive.toMul (α := kˣ)
        (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L)
          ((Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).moduleCatToCycles x)) =
      fieldNormUnits (k := k) (L := L) (Additive.toMul (α := Lˣ) x) := by
  apply Units.ext
  apply (algebraMap k L).injective
  have hnorm := congrArg (fun z : Additive Lˣ => ((Additive.toMul (α := Lˣ) z : Lˣ) : L))
    (repNorm_eq_algebraNormOfCoeff R (k := k) (L := L) (Additive.toMul (α := Lˣ) x))
  refine Eq.trans ?_ hnorm
  exact algebraMap_galUnitsInvariantsAddEquivOfCoeff R (k := k) (L := L)
    ((LinearEquiv.ofEq _ _
      (Rep.TateLowDegree.tateH0_ker_eq_invariants (galUnitsOfCoeff R k L)))
      ((Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).moduleCatToCycles x))

/-- The `R`-linear quotient map onto the field-norm quotient of the base-field unit group. -/
private noncomputable def normQuotientMkOfCoeff :
    Additive kˣ →ₗ[R] Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range) :=
  coeffAddLinearMap
    (M := Additive kˣ)
    (N := Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range))
    (MonoidHom.toAdditive
      (QuotientGroup.mk' (fieldNormUnits (k := k) (L := L)).range))

/-- The composite of the invariant identification with the field-norm quotient map. -/
private noncomputable def normQuotientLiftOfCoeff :
    LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).g) →ₗ[R]
      Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range) :=
  (normQuotientMkOfCoeff R (k := k) (L := L)).comp
    (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L)).toLinearMap

private lemma normQuotientLiftOfCoeff_apply
    (x : LinearMap.ker (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).g)) :
    normQuotientLiftOfCoeff R (k := k) (L := L) x =
      Additive.ofMul ((QuotientGroup.mk' (fieldNormUnits (k := k) (L := L)).range)
        (Additive.toMul (α := kˣ)
          (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L) x))) := rfl

private lemma normQuotientLiftOfCoeff_surjective :
    Function.Surjective (normQuotientLiftOfCoeff R (k := k) (L := L)) := by
  intro y
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (α := kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range) y)
  refine ⟨(galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L)).symm
    (Additive.ofMul w), ?_⟩
  rw [normQuotientLiftOfCoeff_apply, LinearEquiv.apply_symm_apply]
  change Additive.ofMul ((QuotientGroup.mk' _) w) = y
  rw [QuotientGroup.mk'_apply, hw]
  rfl

private lemma normQuotientLiftOfCoeff_ker :
    LinearMap.ker (normQuotientLiftOfCoeff R (k := k) (L := L)) =
      LinearMap.range
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).moduleCatToCycles := by
  classical
  ext z
  constructor
  · intro hz
    rw [LinearMap.mem_ker, normQuotientLiftOfCoeff_apply] at hz
    have hz' : (QuotientGroup.mk' (fieldNormUnits (k := k) (L := L)).range)
        (Additive.toMul (α := kˣ)
          (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L) z)) = 1 :=
      congrArg (Additive.toMul
        (α := kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range)) hz
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hz'
    obtain ⟨y, hy⟩ := hz'
    refine ⟨Additive.ofMul y, ?_⟩
    apply (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L)).injective
    apply (Additive.toMul (α := kˣ)).injective
    rw [galUnitsInvariantsLinearEquivOfCoeff_norm]
    exact hy
  · rintro ⟨w, rfl⟩
    have hmem : Additive.toMul (α := kˣ)
        (galUnitsInvariantsLinearEquivOfCoeff R (k := k) (L := L)
          ((Rep.TateLowDegree.shortComplexH0
            (galUnitsOfCoeff R k L)).moduleCatToCycles w)) ∈
        (fieldNormUnits (k := k) (L := L)).range := by
      rw [galUnitsInvariantsLinearEquivOfCoeff_norm]
      exact ⟨_, rfl⟩
    rw [LinearMap.mem_ker, normQuotientLiftOfCoeff_apply]
    change Additive.ofMul ((QuotientGroup.mk' _) _) =
      Additive.ofMul (1 : kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range)
    exact congrArg Additive.ofMul
      ((QuotientGroup.eq_one_iff _).2 hmem)

/-- The field-norm quotient presentation of the concrete degree-zero left-homology module. -/
private noncomputable def normQuotientHomologyIsoOfCoeff :
    (Rep.TateLowDegree.shortComplexH0
        (galUnitsOfCoeff R k L)).moduleCatLeftHomologyData.H ≅
      ModuleCat.of R (Additive (kˣ ⧸
        (Units.map (Algebra.norm k : L →* k)).range)) :=
  LinearEquiv.toModuleIso
    (LinearEquiv.ofBijective
      (Submodule.liftQ
        (R₂ := R)
        (M₂ := Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range))
        (τ₁₂ := RingHom.id R)
        (LinearMap.range (Rep.TateLowDegree.shortComplexH0
          (galUnitsOfCoeff R k L)).moduleCatToCycles)
        (normQuotientLiftOfCoeff R (k := k) (L := L))
        (le_of_eq (normQuotientLiftOfCoeff_ker R (k := k) (L := L)).symm))
      ⟨by
        exact LinearMap.ker_eq_bot.mp
          (Submodule.ker_liftQ_eq_bot _ _ _
            (le_of_eq (normQuotientLiftOfCoeff_ker R (k := k) (L := L)))),
       by
        intro y
        obtain ⟨x, hx⟩ := normQuotientLiftOfCoeff_surjective R (k := k) (L := L) y
        exact ⟨Submodule.Quotient.mk x, hx⟩⟩)

private lemma normQuotientHomologyIsoOfCoeff_mk
    (x : LinearMap.ker (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).g)) :
    (normQuotientHomologyIsoOfCoeff R (k := k) (L := L)).hom
        (Submodule.Quotient.mk x) =
      normQuotientLiftOfCoeff R (k := k) (L := L) x := rfl

/-- **The degree-zero Tate cohomology of the Galois-unit representation is the quotient of the
base-field unit group by the image of the field norm**, over an arbitrary integer coefficient
ring.  This is `tate_zero_units_iso_normQuotient` for a base field in any universe. -/
noncomputable def tate_zero_units_iso_normQuotientOfCoeff :
    tateCohomology (galUnitsOfCoeff R k L) 0 ≅
      ModuleCat.of R (Additive (kˣ ⧸
        (Units.map (Algebra.norm k : L →* k)).range)) :=
  Rep.TateLowDegree.tateH0Iso (galUnitsOfCoeff R k L) ≪≫
    normQuotientHomologyIsoOfCoeff R (k := k) (L := L)

private lemma tate_zero_units_iso_normQuotientOfCoeff_hom_apply
    (y : tateCohomology (galUnitsOfCoeff R k L) 0) :
    (tate_zero_units_iso_normQuotientOfCoeff R (k := k) (L := L)).hom y =
      (normQuotientHomologyIsoOfCoeff R (k := k) (L := L)).hom
        ((Rep.TateLowDegree.tateH0Iso (galUnitsOfCoeff R k L)).hom y) := rfl

/-- Every degree-zero Tate class represented by an invariant Galois unit is sent to the class of
the corresponding base-field unit in norm-quotient coordinates, over an arbitrary integer
coefficient ring. -/
theorem tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff
    (x : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)).g)) :
    ∃ v : kˣ,
      Units.map (algebraMap k L).toMonoidHom v =
          Additive.toMul (show Additive Lˣ from x.1) ∧
      (tate_zero_units_iso_normQuotientOfCoeff R (k := k) (L := L)).hom
          (Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R k L) x) =
        Additive.ofMul
          ((QuotientGroup.mk'
            (Units.map (Algebra.norm k : L →* k)).range) v) := by
  let S := Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R k L)
  let xInv : Representation.invariants (galUnitsOfCoeff R k L).ρ :=
    ⟨x.1, by
      rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact x.2⟩
  refine ⟨Additive.toMul (α := kˣ)
    (galUnitsInvariantsAddEquivOfCoeff R (k := k) (L := L) xInv), ?_, ?_⟩
  · apply Units.ext
    simpa using
      algebraMap_galUnitsInvariantsAddEquivOfCoeff R (k := k) (L := L) xInv
  · have htate :
        (Rep.TateLowDegree.tateH0Iso (galUnitsOfCoeff R k L)).hom
            (Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R k L) x) =
          Submodule.Quotient.mk x := by
      change ModuleCat.Hom.hom S.moduleCatHomologyIso.hom
          (ModuleCat.Hom.hom
            (Rep.TateLowDegree.tateH0IsoHomology (galUnitsOfCoeff R k L)).hom
            (ModuleCat.Hom.hom
              (Rep.TateLowDegree.tateH0IsoHomology (galUnitsOfCoeff R k L)).inv
              (S.homologyπ (S.moduleCatCyclesIso.inv x)))) = _
      rw [Iso.inv_hom_id_apply]
      change ModuleCat.Hom.hom
          (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫
            S.moduleCatHomologyIso.hom) x = _
      rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [tate_zero_units_iso_normQuotientOfCoeff_hom_apply, htate,
      normQuotientHomologyIsoOfCoeff_mk, normQuotientLiftOfCoeff_apply]
    rfl

end NormQuotientOfCoeff

end LocalFieldBasics
