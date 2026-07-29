import Otriangle.LFB.GaloisAction.GaloisDeepUnits
import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Quotients in finite Galois towers and invariant units

For an algebra embedding `i : E →ₐ[K] M`, this module identifies the quotient of
`Gal(M/K)` by the kernel of restriction with `Gal(E/K)`.  It also transports the units fixed by
that kernel to the natural unit representation of `Gal(E/K)`.

The construction passes through the field range of `i` and the fixed-field unit representation.
It is independent of the cohomological fundamental-class and Akizuki--Witt layers.

## Main results

* `LocalFieldBasics.towerAutHom_surjective`: restriction along a finite Galois embedding is
  surjective.
* `LocalFieldBasics.towerAutHom_ker_eq_fixingSubgroup`: its kernel is the fixing subgroup of the
  embedded field range.
* `LocalFieldBasics.fixedField_towerAutHom_ker`: the corresponding fixed field is that field
  range.
* `LocalFieldBasics.towerAutQuotientEquiv`: the quotient by the kernel is `Gal(E/K)`.
* `LocalFieldBasics.towerQuotientUnitsRepIso`: kernel-invariant top-field units form the
  middle-field unit representation.
-/

open CategoryTheory

noncomputable section

namespace LocalFieldBasics

universe u

/-- Restriction of automorphisms along a finite Galois field embedding is surjective. -/
theorem towerAutHom_surjective
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) : Function.Surjective (towerAutHom i) := by
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  change Function.Surjective
    ((AlgEquiv.autCongr e.symm).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom F))
  exact (AlgEquiv.autCongr e.symm).surjective.comp
    (AlgEquiv.restrictNormalHom_surjective M)

/-- The kernel of tower restriction is the subgroup fixing the embedded field range. -/
theorem towerAutHom_ker_eq_fixingSubgroup
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [IsGalois K E]
    (i : E →ₐ[K] M) :
    (towerAutHom i).ker = i.fieldRange.fixingSubgroup := by
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  change (((AlgEquiv.autCongr e.symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom F)).ker = F.fixingSubgroup)
  rw [MonoidHom.ker_comp_of_injective _ _
    (AlgEquiv.autCongr e.symm).injective]
  exact IntermediateField.restrictNormalHom_ker F

/-- The fixed field of the tower-restriction kernel is the field range of the embedding. -/
theorem fixedField_towerAutHom_ker
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    IntermediateField.fixedField (towerAutHom i).ker = i.fieldRange := by
  rw [towerAutHom_ker_eq_fixingSubgroup i]
  exact IsGalois.fixedField_fixingSubgroup i.fieldRange

/-- The quotient of the top Galois group by the restriction kernel is the middle Galois group. -/
noncomputable def towerAutQuotientEquiv
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker ≃* (E ≃ₐ[K] E) :=
  QuotientGroup.quotientKerEquivOfSurjective (towerAutHom i)
    (towerAutHom_surjective i)

/-- The fixed field of the restriction kernel, transported back to the source field of `i`. -/
private noncomputable def towerFixedFieldEquiv
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    ↥(IntermediateField.fixedField (towerAutHom i).ker) ≃ₐ[K] E :=
  (IntermediateField.equivOfEq (fixedField_towerAutHom_ker i)).trans
    i.equivFieldRange.symm

/-- Applying `towerFixedFieldEquiv` and then embedding into the top field recovers the original
fixed-field element. -/
private theorem towerFixedFieldEquiv_commutes
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : ↥(IntermediateField.fixedField (towerAutHom i).ker)) :
    i (towerFixedFieldEquiv i x) = (x : M) := by
  simp only [towerFixedFieldEquiv, AlgEquiv.trans_apply,
    IntermediateField.equivOfEq_apply]
  change ((i.equivFieldRange
    (i.equivFieldRange.symm ⟨(x : M), _⟩) : i.fieldRange) : M) = (x : M)
  rw [i.equivFieldRange.apply_symm_apply]

/-- The inverse fixed-field transport embeds into the top field as the original embedding. -/
private theorem towerFixedFieldEquiv_symm_commutes
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) (x : E) :
    (((towerFixedFieldEquiv i).symm x :
      ↥(IntermediateField.fixedField (towerAutHom i).ker)) : M) = i x := by
  have h := towerFixedFieldEquiv_commutes i ((towerFixedFieldEquiv i).symm x)
  rw [(towerFixedFieldEquiv i).apply_symm_apply] at h
  exact h.symm

/-- Restriction through a field embedding commutes with that embedding. -/
private theorem towerAutHom_commutes_internal
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [IsGalois K E]
    (i : E →ₐ[K] M) (g : M ≃ₐ[K] M) (x : E) :
    i (towerAutHom i g x) = g (i x) := by
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.autCongr_apply]
  change ((i.equivFieldRange
      (i.equivFieldRange.symm
        ((AlgEquiv.restrictNormalHom i.fieldRange g)
          (i.equivFieldRange x))) : i.fieldRange) : M) = _
  rw [i.equivFieldRange.apply_symm_apply]
  exact AlgEquiv.restrictNormalHom_apply i.fieldRange g (i.equivFieldRange x)

/-- The unit-carrier linear equivalence induced by an algebra equivalence. -/
private noncomputable def unitsCarrierLinearEquiv
    {K A B : Type u} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₐ[K] B) :
    (galUnits K A).V ≃ₗ[ℤ] (galUnits K B).V := by
  let fA : Additive Aˣ →+ Additive Bˣ :=
    MonoidHom.toAdditive (Units.map e.toMonoidHom)
  let gA : Additive Bˣ →+ Additive Aˣ :=
    MonoidHom.toAdditive (Units.map e.symm.toMonoidHom)
  let fL : (galUnits K A).V →ₗ[ℤ] (galUnits K B).V := fA.toIntLinearMap
  let gL : (galUnits K B).V →ₗ[ℤ] (galUnits K A).V := gA.toIntLinearMap
  exact
    { toFun := fL
      invFun := gL
      left_inv := by
        intro x
        apply Additive.toMul.injective
        apply Units.ext
        exact e.symm_apply_apply _
      right_inv := by
        intro x
        apply Additive.toMul.injective
        apply Units.ext
        exact e.apply_symm_apply _
      map_add' := fL.map_add
      map_smul' := fL.map_smul }

/-- The unit-carrier equivalence intertwines the conjugate Galois actions. -/
private theorem unitsCarrierLinearEquiv_intertwines
    {K A B : Type u} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₐ[K] B) (g : A ≃ₐ[K] A) :
    (unitsCarrierLinearEquiv e).toLinearMap.comp ((galUnits K A).ρ g) =
      ((galUnits K B).ρ ((AlgEquiv.autCongr e) g)).comp
        (unitsCarrierLinearEquiv e).toLinearMap := by
  apply LinearMap.ext
  intro x
  change (unitsCarrierLinearEquiv e) (((galUnits K A).ρ g) x) =
    (galUnits K B).ρ ((AlgEquiv.autCongr e) g) (unitsCarrierLinearEquiv e x)
  apply Additive.toMul.injective
  apply Units.ext
  change e (g (((show Additive Aˣ from x).toMul : Aˣ) : A)) =
    e (g (e.symm (e (((show Additive Aˣ from x).toMul : Aˣ) : A))))
  rw [e.symm_apply_apply]

/-- The quotient equivalence agrees with fixed-field restriction after transport back to `E`. -/
private theorem towerAutQuotientEquiv_coherence
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) (q : (M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) :
    (AlgEquiv.autCongr (towerFixedFieldEquiv i))
        (IsGalois.normalAutEquivQuotient (towerAutHom i).ker q) =
      towerAutQuotientEquiv i q := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
      rw [IsGalois.normalAutEquivQuotient_apply]
      apply AlgEquiv.ext
      intro x
      change (towerFixedFieldEquiv i)
        ((AlgEquiv.restrictNormalHom
            (IntermediateField.fixedField (towerAutHom i).ker) g)
          ((towerFixedFieldEquiv i).symm x)) = towerAutHom i g x
      apply i.injective
      calc
        i ((towerFixedFieldEquiv i)
            ((AlgEquiv.restrictNormalHom
                (IntermediateField.fixedField (towerAutHom i).ker) g)
              ((towerFixedFieldEquiv i).symm x))) =
            (((AlgEquiv.restrictNormalHom
                (IntermediateField.fixedField (towerAutHom i).ker) g)
              ((towerFixedFieldEquiv i).symm x) :
                IntermediateField.fixedField (towerAutHom i).ker) : M) :=
          towerFixedFieldEquiv_commutes i _
        _ = g ((((towerFixedFieldEquiv i).symm x :
              IntermediateField.fixedField (towerAutHom i).ker)) : M) :=
          AlgEquiv.restrictNormalHom_apply
            (IntermediateField.fixedField (towerAutHom i).ker) g _
        _ = g (i x) := congrArg g (towerFixedFieldEquiv_symm_commutes i x)
        _ = i (towerAutHom i g x) := (towerAutHom_commutes_internal i g x).symm

/-- Fixed-field units transported to `E` intertwine the two quotient-group actions. -/
private noncomputable def towerFixedFieldUnitsRepIso
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    Rep.res
        (IsGalois.normalAutEquivQuotient (towerAutHom i).ker).toMonoidHom
        (galUnits K ↥(IntermediateField.fixedField (towerAutHom i).ker)) ≅
      Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnits K E) := by
  let e := towerFixedFieldEquiv i
  exact Rep.mkIso <| Representation.Equiv.mk
    (unitsCarrierLinearEquiv e) (by
      intro q
      have h := unitsCarrierLinearEquiv_intertwines e
        (IsGalois.normalAutEquivQuotient (towerAutHom i).ker q)
      rw [towerAutQuotientEquiv_coherence i q] at h
      exact h)

/-- Units of the top field fixed by the restriction kernel are the middle-field unit
representation, after restricting along the canonical quotient equivalence. -/
noncomputable def towerQuotientUnitsRepIso
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    (galUnits K M).quotientToInvariants (towerAutHom i).ker ≅
      Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnits K E) :=
  galUnits_quotientToInvariantsIso_fixedField (towerAutHom i).ker ≪≫
    towerFixedFieldUnitsRepIso i

/-- The quotient-units representation isomorphism sends a fixed top-field unit to the
middle-field unit whose extension along `i` is the original unit. -/
theorem towerQuotientUnitsRepIso_hom_toMul
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : (galUnits K M).quotientToInvariants (towerAutHom i).ker) :
    Units.map i.toMonoidHom
        (show Additive Eˣ from
          (towerQuotientUnitsRepIso i).hom x).toMul =
      (show Additive Mˣ from x.1).toMul := by
  apply Units.ext
  let y : Additive
      (IntermediateField.fixedField (towerAutHom i).ker)ˣ :=
    (galUnits_quotientToInvariantsIso_fixedField (towerAutHom i).ker).hom x
  change i (towerFixedFieldEquiv i
      ((show Additive
        (IntermediateField.fixedField (towerAutHom i).ker)ˣ from y).toMul :
          IntermediateField.fixedField (towerAutHom i).ker)) =
    ((show Additive Mˣ from x.1).toMul : M)
  rw [towerFixedFieldEquiv_commutes]
  rfl


/-! ## Quotient units over an arbitrary integer coefficient ring

`groupCohomology` and `tateCohomology` force the coefficient ring, the Galois group and the unit
module into one universe, so `galUnits` (whose coefficients are `ℤ : Type 0`) can only be used
cohomologically for a base field in `Type 0`.  The companions below rebuild the quotient-unit
identification over an arbitrary `IsIntegerCoeffRing`. -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- The unit-carrier linear equivalence induced by an algebra equivalence, over an integer
coefficient ring. -/
private noncomputable def unitsCarrierLinearEquivOfCoeff
    {K A B : Type u} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₐ[K] B) :
    (galUnitsOfCoeff R K A).V ≃ₗ[R] (galUnitsOfCoeff R K B).V := by
  let fA : Additive Aˣ →+ Additive Bˣ :=
    MonoidHom.toAdditive (Units.map e.toMonoidHom)
  let gA : Additive Bˣ →+ Additive Aˣ :=
    MonoidHom.toAdditive (Units.map e.symm.toMonoidHom)
  let fL : (galUnitsOfCoeff R K A).V →ₗ[R] (galUnitsOfCoeff R K B).V :=
    coeffAddLinearMap fA
  let gL : (galUnitsOfCoeff R K B).V →ₗ[R] (galUnitsOfCoeff R K A).V :=
    coeffAddLinearMap gA
  exact
    { toFun := fL
      invFun := gL
      left_inv := by
        intro x
        apply (Additive.toMul (α := Aˣ)).injective
        apply Units.ext
        exact e.symm_apply_apply _
      right_inv := by
        intro x
        apply (Additive.toMul (α := Bˣ)).injective
        apply Units.ext
        exact e.apply_symm_apply _
      map_add' := fL.map_add
      map_smul' := fL.map_smul }

/-- The unit-carrier equivalence over an integer coefficient ring intertwines the conjugate
Galois actions. -/
private theorem unitsCarrierLinearEquivOfCoeff_intertwines
    {K A B : Type u} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B]
    (e : A ≃ₐ[K] B) (g : A ≃ₐ[K] A) :
    (unitsCarrierLinearEquivOfCoeff R e).toLinearMap.comp ((galUnitsOfCoeff R K A).ρ g) =
      ((galUnitsOfCoeff R K B).ρ ((AlgEquiv.autCongr e) g)).comp
        (unitsCarrierLinearEquivOfCoeff R e).toLinearMap := by
  apply LinearMap.ext
  intro x
  change (unitsCarrierLinearEquivOfCoeff R e) (((galUnitsOfCoeff R K A).ρ g) x) =
    (galUnitsOfCoeff R K B).ρ ((AlgEquiv.autCongr e) g)
      (unitsCarrierLinearEquivOfCoeff R e x)
  apply (Additive.toMul (α := Bˣ)).injective
  apply Units.ext
  change e (g ((Additive.toMul (α := Aˣ) x : Aˣ) : A)) =
    e (g (e.symm (e ((Additive.toMul (α := Aˣ) x : Aˣ) : A))))
  rw [e.symm_apply_apply]

/-- Fixed-field units transported to `E` intertwine the two quotient-group actions, over an
integer coefficient ring. -/
private noncomputable def towerFixedFieldUnitsRepIsoOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    Rep.res
        (IsGalois.normalAutEquivQuotient (towerAutHom i).ker).toMonoidHom
        (galUnitsOfCoeff R K ↥(IntermediateField.fixedField (towerAutHom i).ker)) ≅
      Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnitsOfCoeff R K E) := by
  let e := towerFixedFieldEquiv i
  exact Rep.mkIso <| Representation.Equiv.mk
    (unitsCarrierLinearEquivOfCoeff R e) (by
      intro q
      have h := unitsCarrierLinearEquivOfCoeff_intertwines R e
        (IsGalois.normalAutEquivQuotient (towerAutHom i).ker q)
      rw [towerAutQuotientEquiv_coherence i q] at h
      exact h)

/-- Units of the top field fixed by the restriction kernel are the middle-field unit
representation over an integer coefficient ring, after restricting along the canonical quotient
equivalence. -/
noncomputable def towerQuotientUnitsRepIsoOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    (galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker ≅
      Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnitsOfCoeff R K E) :=
  galUnitsOfCoeff_quotientToInvariantsIso_fixedField (R := R) (towerAutHom i).ker ≪≫
    towerFixedFieldUnitsRepIsoOfCoeff R i

/-- The quotient-units representation isomorphism over an integer coefficient ring sends a fixed
top-field unit to the middle-field unit whose extension along `i` is the original unit. -/
theorem towerQuotientUnitsRepIsoOfCoeff_hom_toMul
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : (galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker) :
    Units.map i.toMonoidHom
        (Additive.toMul (α := Eˣ) ((towerQuotientUnitsRepIsoOfCoeff R i).hom x)) =
      Additive.toMul (α := Mˣ) x.1 := by
  apply Units.ext
  let y : Additive
      (IntermediateField.fixedField (towerAutHom i).ker)ˣ :=
    (galUnitsOfCoeff_quotientToInvariantsIso_fixedField (R := R)
      (towerAutHom i).ker).hom x
  change i (towerFixedFieldEquiv i
      ((Additive.toMul (α := (IntermediateField.fixedField (towerAutHom i).ker)ˣ) y :
          (IntermediateField.fixedField (towerAutHom i).ker)ˣ) :
          IntermediateField.fixedField (towerAutHom i).ker)) =
    ((Additive.toMul (α := Mˣ) x.1 : Mˣ) : M)
  rw [towerFixedFieldEquiv_commutes]
  rfl

end OfCoeff

end LocalFieldBasics
