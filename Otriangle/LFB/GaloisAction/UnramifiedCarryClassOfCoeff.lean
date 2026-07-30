import Otriangle.LFB.GaloisAction.UnramifiedCarryClass
import Otriangle.LFB.GaloisAction.UnramifiedIntegerUnitsOfCoeff

/-!
# The explicit unramified fundamental class over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier module into one universe,
so the explicit unramified fundamental class of `UnramifiedFundamentalClassNeutral` and its
cocycle representative of `UnramifiedCarryClass` are pinned to a base field in `Type 0`.  This
module carries the whole chain — the exponent cocycle, the finite Bockstein, the integer carry and
its unit-valued image — over an arbitrary `IsIntegerCoeffRing`, hence for a base field in any
universe.

## Main definitions

* `LocalFieldBasics.unramifiedExponentCocycleOfCoeff`: the Frobenius exponent one-cocycle with
  lifted `ZMod [U : k]` coefficients.
* `LocalFieldBasics.unramifiedBocksteinGroupClassOfCoeff` /
  `LocalFieldBasics.unramifiedBocksteinIntegralClassOfCoeff`: its finite Bockstein.
* `LocalFieldBasics.explicitUnramifiedFundamentalClassOfCoeff_of_unramified`: the explicit
  unramified fundamental class over such a ring.
* `LocalFieldBasics.unramifiedCarryCocycleOfCoeff`: its explicit two-cocycle representative.

## Main results

* `LocalFieldBasics.addOrderOf_explicitUnramifiedFundamentalClassOfCoeff_of_unramified`: the
  additive order is the extension degree.
* `LocalFieldBasics.groupCohomology_valOrdHomOfCoeff_injective`: valuation is injective on
  degree-two ordinary cohomology.
* `LocalFieldBasics.explicitUnramifiedFundamentalClassOfCoeff_of_unramified_toGroupCohomology`:
  the class is represented by the carry cocycle.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## The exponent cocycle and its Bockstein -/

section Bockstein

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- **The Frobenius exponent one-cocycle over an integer coefficient ring.**  This is
`unramifiedExponentCocycle` with the lifted cyclic group `ULift (ZMod [U : k])` as coefficients,
so that the group may live in any universe. -/
noncomputable def unramifiedExponentCocycleOfCoeff (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₁
      (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} (ZMod (Module.finrank k U)))) := by
  refine ⟨fun σ => ULift.up (Multiplicative.toAdd (unramifiedGalZMod hU σ)), ?_⟩
  rw [groupCohomology.mem_cocycles₁_iff]
  intro σ τ
  apply ULift.ext
  change Multiplicative.toAdd (unramifiedGalZMod hU (σ * τ)) =
    Multiplicative.toAdd (unramifiedGalZMod hU τ) +
      Multiplicative.toAdd (unramifiedGalZMod hU σ)
  rw [map_mul]
  exact add_comm _ _

/-- The exponent cocycle over an integer coefficient ring evaluates to one on arithmetic
Frobenius. -/
theorem unramifiedExponentCocycleOfCoeff_frobenius (hU : IsUnramifiedLocalExt k U) :
    unramifiedExponentCocycleOfCoeff R hU (arithFrobenius k U hU) =
      ULift.up (1 : ZMod (Module.finrank k U)) := by
  apply ULift.ext
  change Multiplicative.toAdd
    (unramifiedGalZMod hU (arithFrobenius k U hU)) = 1
  rw [unramifiedGalZMod_frobenius]
  rfl

/-- The degree-one cohomology class of the exponent cocycle has full order `[U : k]`, over any
integer coefficient ring. -/
theorem addOrderOf_unramifiedExponentClassOfCoeff (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (groupCohomology.H1π _ (unramifiedExponentCocycleOfCoeff R hU)) =
      Module.finrank k U := by
  let A := Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} (ZMod (Module.finrank k U)))
  let x := groupCohomology.H1π A (unramifiedExponentCocycleOfCoeff R hU)
  let e := groupCohomology.H1IsoOfIsTrivial A
  have heval :
      zmodAddEquiv (Module.finrank k U) (ULift.{u} (ZMod (Module.finrank k U)))
        (e.hom x (Additive.ofMul (arithFrobenius k U hU))) = 1 := by
    dsimp only [e, x, A]
    rw [groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
    change zmodAddEquiv (Module.finrank k U) (ULift.{u} (ZMod (Module.finrank k U)))
      (unramifiedExponentCocycleOfCoeff R hU (arithFrobenius k U hU)) = 1
    rw [unramifiedExponentCocycleOfCoeff_frobenius]
    rfl
  calc
    addOrderOf x = addOrderOf (e.hom x) :=
      (e.toLinearEquiv.toAddEquiv.addOrderOf_eq x).symm
    _ = Module.finrank k U :=
      addOrderOf_addHom_toZModGroup_of_apply_eq_one
        (e.hom x) (Additive.ofMul (arithFrobenius k U hU)) heval

/-- The canonical representation isomorphism between an integer coefficient ring and the lifted
integers, both with trivial action. -/
noncomputable def trivialIntULiftIsoOfCoeff (G : Type u) [Group G] :
    Rep.trivial R G R ≅ Rep.trivial R G (ULift.{u} ℤ) where
  hom := Rep.ofHom ⟨(uliftIntLinearEquivOfCoeff R).symm.toLinearMap, by
    intro g
    rfl⟩
  inv := Rep.ofHom ⟨(uliftIntLinearEquivOfCoeff R).toLinearMap, by
    intro g
    rfl⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact (uliftIntLinearEquivOfCoeff R).apply_symm_apply x
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact (uliftIntLinearEquivOfCoeff R).symm_apply_apply x

/-- **The integral degree-two Bockstein of the unramified exponent cocycle, over an integer
coefficient ring.** -/
noncomputable def unramifiedBocksteinGroupClassOfCoeff (hU : IsUnramifiedLocalExt k U) :
    ↥(groupCohomology.H2 (Rep.trivial R (U ≃ₐ[k] U) R)) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact finiteBocksteinClass (R := R)
    (S := ULift.{u} (ZMod (Module.finrank k U))) (U ≃ₐ[k] U) (Module.finrank k U)
    (unramifiedExponentCocycleOfCoeff R hU)

/-- The unramified integral Bockstein class over an integer coefficient ring has full order
`[U : k]`. -/
theorem addOrderOf_unramifiedBocksteinGroupClassOfCoeff (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (unramifiedBocksteinGroupClassOfCoeff R hU) = Module.finrank k U := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  change addOrderOf (finiteBocksteinClass (R := R)
    (S := ULift.{u} (ZMod (Module.finrank k U))) (U ≃ₐ[k] U) (Module.finrank k U)
    (unramifiedExponentCocycleOfCoeff R hU)) = Module.finrank k U
  rw [finiteBocksteinClass_addOrderOf, addOrderOf_unramifiedExponentClassOfCoeff]

/-- The unramified Bockstein class transported to Tate cohomology with lifted integer
coefficients, over an integer coefficient ring. -/
noncomputable def unramifiedBocksteinIntegralClassOfCoeff (hU : IsUnramifiedLocalExt k U) :
    ↥(tateCohomology
      (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2) :=
  ((tateCohomologyFunctor 2).mapIso (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U))).hom
    ((TateCohomology.isoGroupCohomology 2).inv.app _
      (unramifiedBocksteinGroupClassOfCoeff R hU))

/-- The transported integral Tate class over an integer coefficient ring retains full order
`[U : k]`. -/
theorem addOrderOf_unramifiedBocksteinIntegralClassOfCoeff (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (unramifiedBocksteinIntegralClassOfCoeff R hU) = Module.finrank k U := by
  change addOrderOf
    (((tateCohomologyFunctor 2).mapIso (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U))).hom
      ((TateCohomology.isoGroupCohomology 2).inv.app _
        (unramifiedBocksteinGroupClassOfCoeff R hU))) = Module.finrank k U
  calc
    _ = addOrderOf ((TateCohomology.isoGroupCohomology 2).inv.app _
        (unramifiedBocksteinGroupClassOfCoeff R hU)) :=
      (((tateCohomologyFunctor 2).mapIso
        (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U))).toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = addOrderOf (unramifiedBocksteinGroupClassOfCoeff R hU) :=
      (((TateCohomology.isoGroupCohomology 2).app
        _).symm.toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = Module.finrank k U := addOrderOf_unramifiedBocksteinGroupClassOfCoeff R hU

/-- **The explicit Frobenius-normalized unramified fundamental class over an integer coefficient
ring.**  This is `explicitUnramifiedFundamentalClass_of_unramified` for a base field in any
universe. -/
noncomputable def explicitUnramifiedFundamentalClassOfCoeff_of_unramified
    (hU : IsUnramifiedLocalExt k U) :
    ↥(tateCohomology (galUnitsOfCoeff R k U) 2) :=
  (tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).inv
    (unramifiedBocksteinIntegralClassOfCoeff R hU)

/-- The explicit unramified fundamental class over an integer coefficient ring has additive order
exactly the degree of the extension. -/
theorem addOrderOf_explicitUnramifiedFundamentalClassOfCoeff_of_unramified
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) =
      Module.finrank k U := by
  change addOrderOf ((tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).inv
    (unramifiedBocksteinIntegralClassOfCoeff R hU)) = Module.finrank k U
  calc
    _ = addOrderOf (unramifiedBocksteinIntegralClassOfCoeff R hU) :=
      ((tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).symm.toLinearEquiv.toAddEquiv.addOrderOf_eq
        _)
    _ = Module.finrank k U := addOrderOf_unramifiedBocksteinIntegralClassOfCoeff R hU

end Bockstein

/-! ## The integer carry over an integer coefficient ring -/

section IntegerCarry

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

variable {R}

/-- The standard integer lift of the Frobenius exponent, read in `ℤ`.  The carry construction
divides by the extension degree, which only the integers themselves support, so the whole
computation is carried out here and transported to the coefficient ring afterwards. -/
private noncomputable def carryExponentLiftInt (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) → ℤ :=
  fun σ => ((Multiplicative.toAdd (unramifiedGalZMod hU σ)).val : ℤ)

/-- The integral coboundary numerator of the standard exponent lift. -/
private noncomputable def carryNumeratorInt (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) × (U ≃ₐ[k] U) → ℤ :=
  fun st => carryExponentLiftInt hU st.2 - carryExponentLiftInt hU (st.1 * st.2) +
    carryExponentLiftInt hU st.1

/-- The degree divides every value of the coboundary numerator. -/
private theorem finrank_dvd_carryNumeratorInt (hU : IsUnramifiedLocalExt k U) (st) :
    (Module.finrank k U : ℤ) ∣ carryNumeratorInt hU st := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp [carryNumeratorInt, carryExponentLiftInt]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  have hc : Multiplicative.toAdd (unramifiedGalZMod hU (st.1 * st.2)) =
      Multiplicative.toAdd (unramifiedGalZMod hU st.2) +
        Multiplicative.toAdd (unramifiedGalZMod hU st.1) := by
    rw [map_mul]
    exact add_comm _ _
  rw [hc]
  abel

/-- The integer carry obtained by dividing the exponent-lift coboundary by `[U : k]`. -/
private noncomputable def unramifiedIntegerCarryInt (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) × (U ≃ₐ[k] U) → ℤ :=
  fun st => carryNumeratorInt hU st / (Module.finrank k U : ℤ)

variable (R)

/-- The standard exponent lift, read in an integer coefficient ring. -/
noncomputable def carryExponentLiftOfCoeff (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) → R :=
  fun σ => (intRingEquiv R).symm (carryExponentLiftInt hU σ)

/-- Reduction modulo `[U : k]` sends the standard lift back to the exponent cocycle. -/
theorem carryExponentLiftOfCoeff_mod (hU : IsUnramifiedLocalExt k U) :
    (finiteBocksteinMod (R := R) (S := ULift.{u} (ZMod (Module.finrank k U)))
        (U ≃ₐ[k] U) (Module.finrank k U)).hom ∘ carryExponentLiftOfCoeff R hU =
      unramifiedExponentCocycleOfCoeff R hU := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  funext σ
  have h1 : intRingEquiv R (carryExponentLiftOfCoeff R hU σ) = carryExponentLiftInt hU σ := by
    simp [carryExponentLiftOfCoeff]
  rw [Function.comp_apply, finiteBocksteinMod_hom_apply, h1]
  apply ULift.ext
  change ((carryExponentLiftInt hU σ : ℤ) : ZMod (Module.finrank k U)) =
    Multiplicative.toAdd (unramifiedGalZMod hU σ)
  simp [carryExponentLiftInt]

/-- The integer carry, read in an integer coefficient ring. -/
noncomputable def unramifiedIntegerCarryOfCoeff (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) × (U ≃ₐ[k] U) → R :=
  fun st => (intRingEquiv R).symm (unramifiedIntegerCarryInt hU st)

/-- Multiplication by the degree recovers the coboundary of the standard exponent lift. -/
theorem finiteBocksteinMul_comp_unramifiedIntegerCarryOfCoeff
    (hU : IsUnramifiedLocalExt k U) :
    (finiteBocksteinMul (R := R) (U ≃ₐ[k] U) (Module.finrank k U)).hom ∘
        unramifiedIntegerCarryOfCoeff R hU =
      groupCohomology.d₁₂ (Rep.trivial R (U ≃ₐ[k] U) R) (carryExponentLiftOfCoeff R hU) := by
  funext st
  rw [groupCohomology.d₁₂_hom_apply]
  apply (intRingEquiv R).injective
  have hL : intRingEquiv R
      ((finiteBocksteinMul (R := R) (U ≃ₐ[k] U) (Module.finrank k U)).hom
        (unramifiedIntegerCarryOfCoeff R hU st)) = carryNumeratorInt hU st := by
    rw [finiteBocksteinMul_hom_apply]
    change intRingEquiv R ((Module.finrank k U) •
      (intRingEquiv R).symm (unramifiedIntegerCarryInt hU st)) = _
    rw [map_nsmul, RingEquiv.apply_symm_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (finrank_dvd_carryNumeratorInt hU st)
  refine hL.trans ?_
  rw [map_add, map_sub]
  change carryNumeratorInt hU st =
    intRingEquiv R ((intRingEquiv R).symm (carryExponentLiftInt hU st.2)) -
      intRingEquiv R ((intRingEquiv R).symm (carryExponentLiftInt hU (st.1 * st.2))) +
      intRingEquiv R ((intRingEquiv R).symm (carryExponentLiftInt hU st.1))
  simp [carryNumeratorInt]

/-- The integer carry over an integer coefficient ring, bundled as a degree-two cocycle. -/
noncomputable def unramifiedIntegerCarryCocycleOfCoeff (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₂ (Rep.trivial R (U ≃ₐ[k] U) R) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact ⟨unramifiedIntegerCarryOfCoeff R hU,
    groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂
      (finiteBocksteinShortExact (R := R)
        (S := ULift.{u} (ZMod (Module.finrank k U))) (U ≃ₐ[k] U) (Module.finrank k U))
      (finiteBocksteinMul_comp_unramifiedIntegerCarryOfCoeff R hU)⟩

/-- The integral Bockstein class over an integer coefficient ring is represented by the integer
carry cocycle. -/
theorem unramifiedBocksteinGroupClassOfCoeff_eq_carry (hU : IsUnramifiedLocalExt k U) :
    unramifiedBocksteinGroupClassOfCoeff R hU =
      groupCohomology.H2π _ (unramifiedIntegerCarryCocycleOfCoeff R hU) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact finiteBocksteinClass_eq_H2π_of_lift (R := R)
    (S := ULift.{u} (ZMod (Module.finrank k U))) (U ≃ₐ[k] U) (Module.finrank k U)
    (unramifiedExponentCocycleOfCoeff R hU)
    (carryExponentLiftOfCoeff R hU) (carryExponentLiftOfCoeff_mod R hU)
    (unramifiedIntegerCarryOfCoeff R hU)
    (finiteBocksteinMul_comp_unramifiedIntegerCarryOfCoeff R hU)

/-! ## The unit-valued carry cocycle over an integer coefficient ring -/

/-- The coefficient map sending `z` to the `-z`-th power of the base uniformizer, over an integer
coefficient ring. -/
noncomputable def carryIntToUnitsHomOfCoeff (hU : IsUnramifiedLocalExt k U) :
    Rep.trivial R (U ≃ₐ[k] U) R ⟶ galUnitsOfCoeff R k U := by
  let f : R →+ Additive Uˣ :=
    { toFun := fun z =>
        Additive.ofMul ((carryUniformizerUnit hU) ^ (-(intRingEquiv R z)))
      map_zero' := by simp
      map_add' := by
        intro x y
        apply (Additive.toMul (α := Uˣ)).injective
        simp only [toMul_add, toMul_ofMul, map_add]
        rw [show -(intRingEquiv R x + intRingEquiv R y) =
          -intRingEquiv R x + -intRingEquiv R y by omega, zpow_add] }
  refine Rep.ofHom ⟨coeffAddLinearMap (R := R) f, ?_⟩
  intro σ
  apply LinearMap.ext
  intro z
  apply (Additive.toMul (α := Uˣ)).injective
  change (carryUniformizerUnit hU) ^ (-(intRingEquiv R z)) =
    σ • ((carryUniformizerUnit hU) ^ (-(intRingEquiv R z)))
  symm
  change Units.map σ.toMonoidHom
      ((carryUniformizerUnit hU) ^ (-(intRingEquiv R z))) = _
  rw [map_zpow]
  change (σ • carryUniformizerUnit hU) ^ (-(intRingEquiv R z)) = _
  rw [carryUniformizerUnit_fixed]

/-- Valuation composed with the uniformizer-power section is the canonical lifted-integer
identification, over an integer coefficient ring. -/
theorem valOrdHomOfCoeff_comp_carryIntToUnitsHomOfCoeff (hU : IsUnramifiedLocalExt k U) :
    carryIntToUnitsHomOfCoeff R hU ≫ valOrdHomOfCoeff R k U =
      (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  change Multiplicative.toAdd
      (ordHom U ((carryUniformizerUnit hU) ^ (-(intRingEquiv R z)))) =
    intRingEquiv R z
  rw [map_zpow, carryUniformizerUnit_ord]
  simp

/-- **The unit-valued unramified carry two-cocycle over an integer coefficient ring.** -/
noncomputable def unramifiedCarryCocycleOfCoeff (_p : ℕ) (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₂ (galUnitsOfCoeff R k U) :=
  groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
    (carryIntToUnitsHomOfCoeff R hU) (unramifiedIntegerCarryCocycleOfCoeff R hU)

/-- The transported integral Bockstein class maps to the corresponding ordinary cohomology class
under the positive-degree Tate comparison, over an integer coefficient ring. -/
private theorem unramifiedBocksteinIntegralClassOfCoeff_toGroupCohomology
    (hU : IsUnramifiedLocalExt k U) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))).hom
      (unramifiedBocksteinIntegralClassOfCoeff R hU) =
    groupCohomology.map (MonoidHom.id (U ≃ₐ[k] U))
      (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom 2
      (unramifiedBocksteinGroupClassOfCoeff R hU) := by
  let φ := (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom
  let eA := (TateCohomology.isoGroupCohomology 2).app
    (Rep.trivial R (U ≃ₐ[k] U) R)
  let x := eA.inv (unramifiedBocksteinGroupClassOfCoeff R hU)
  change ((TateCohomology.isoGroupCohomology 2).app _).hom
      ((tateCohomologyFunctor 2).map φ x) =
    (groupCohomology.functor R (U ≃ₐ[k] U) 2).map φ
      (unramifiedBocksteinGroupClassOfCoeff R hU)
  have hnat := ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x
  calc
    _ = (groupCohomology.functor R (U ≃ₐ[k] U) 2).map φ
        (eA.hom x) := hnat
    _ = _ := by rw [show eA.hom x = unramifiedBocksteinGroupClassOfCoeff R hU from
      eA.inv_hom_id_apply _]

/-- The group-cohomology valuation isomorphism obtained from the Tate valuation isomorphism, over
an integer coefficient ring. -/
private noncomputable def groupUnitsOrdIsoOfCoeff (hU : IsUnramifiedLocalExt k U) :
    groupCohomology (galUnitsOfCoeff R k U) 2 ≅
      groupCohomology
        (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2 :=
  ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).symm ≪≫
    tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2 ≪≫
    (TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))

/-- The forward map of `groupUnitsOrdIsoOfCoeff` is the ordinary cohomology map induced by
valuation. -/
private theorem groupUnitsOrdIsoOfCoeff_hom_eq_map (hU : IsUnramifiedLocalExt k U) :
    (groupUnitsOrdIsoOfCoeff R hU).hom =
      groupCohomology.map (A := galUnitsOfCoeff R k U)
        (B := Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))
        (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHomOfCoeff R k U) 2 := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).inv ≫
      (tateCohomologyFunctor 2).map (valOrdHomOfCoeff R k U) ≫
      ((TateCohomology.isoGroupCohomology 2).app _).hom =
    (groupCohomology.functor R (U ≃ₐ[k] U) 2).map (valOrdHomOfCoeff R k U)
  have hnat :=
    (TateCohomology.isoGroupCohomology 2).hom.naturality (valOrdHomOfCoeff R k U)
  have hpre := congrArg
    (fun q => ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k U)).inv ≫ q) hnat
  calc
    _ = ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).inv ≫
        ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom ≫
        (groupCohomology.functor R (U ≃ₐ[k] U) 2).map (valOrdHomOfCoeff R k U) := hpre
    _ = _ := by simp

/-- **Valuation is injective on degree-two ordinary cohomology for an unramified local extension,
over any integer coefficient ring.** -/
theorem groupCohomology_valOrdHomOfCoeff_injective (hU : IsUnramifiedLocalExt k U) :
    Function.Injective
      (groupCohomology.map (A := galUnitsOfCoeff R k U)
        (B := Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))
        (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHomOfCoeff R k U) 2) := by
  rw [← groupUnitsOrdIsoOfCoeff_hom_eq_map R hU]
  exact (groupUnitsOrdIsoOfCoeff R hU).toLinearEquiv.injective

/-- Applying valuation to the unit-valued carry recovers the lifted integer carry cocycle, over an
integer coefficient ring. -/
private theorem mapCocycles₂_valOrd_unramifiedCarryCocycleOfCoeff
    (p : ℕ) (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
        (valOrdHomOfCoeff R k U) (unramifiedCarryCocycleOfCoeff R p hU) =
      groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
        (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom
        (unramifiedIntegerCarryCocycleOfCoeff R hU) := by
  apply groupCohomology.cocycles₂_ext
  intro σ τ
  change (carryIntToUnitsHomOfCoeff R hU ≫ valOrdHomOfCoeff R k U).hom.toLinearMap
      (unramifiedIntegerCarryCocycleOfCoeff R hU (σ, τ)) =
    (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom.hom.toLinearMap
      (unramifiedIntegerCarryCocycleOfCoeff R hU (σ, τ))
  exact congrArg
    (fun f => f.hom.toLinearMap (unramifiedIntegerCarryCocycleOfCoeff R hU (σ, τ)))
    (valOrdHomOfCoeff_comp_carryIntToUnitsHomOfCoeff R hU)

/-- **The explicit unramified fundamental class over an integer coefficient ring is represented by
the unit-valued carry cocycle.** -/
theorem explicitUnramifiedFundamentalClassOfCoeff_of_unramified_toGroupCohomology
    (hU : IsUnramifiedLocalExt k U) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) =
      groupCohomology.H2π (galUnitsOfCoeff R k U)
        (unramifiedCarryCocycleOfCoeff R 0 hU) := by
  apply groupCohomology_valOrdHomOfCoeff_injective R hU
  let eA := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)
  let eB := (TateCohomology.isoGroupCohomology 2).app
    (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))
  let φ := (trivialIntULiftIsoOfCoeff R (U ≃ₐ[k] U)).hom
  let cZ := unramifiedIntegerCarryCocycleOfCoeff R hU
  let cU := unramifiedCarryCocycleOfCoeff R 0 hU
  let mVal := groupCohomology.map (A := galUnitsOfCoeff R k U)
    (B := Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))
    (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHomOfCoeff R k U) 2
  let mLift := groupCohomology.map
    (A := Rep.trivial R (U ≃ₐ[k] U) R)
    (B := Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))
    (MonoidHom.id (U ≃ₐ[k] U)) φ 2
  have hnatVal (x : ↑(tateCohomology (galUnitsOfCoeff R k U) 2)) :
      eB.hom ((tateCohomologyFunctor 2).map (valOrdHomOfCoeff R k U) x) =
        mVal (eA.hom x) := by
    exact ConcreteCategory.congr_hom
      ((TateCohomology.isoGroupCohomology 2).hom.naturality (valOrdHomOfCoeff R k U)) x
  have hH2Lift :
      mLift (groupCohomology.H2π _ cZ) =
        groupCohomology.H2π _
          (groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U)) φ cZ) := by
    simpa only [mLift] using
      (groupCohomology.H2π_comp_map_apply
        (f := MonoidHom.id (U ≃ₐ[k] U)) (φ := φ) cZ)
  have hH2Val :
      mVal (groupCohomology.H2π _ cU) =
        groupCohomology.H2π _
          (groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
            (valOrdHomOfCoeff R k U) cU) := by
    simpa only [mVal] using
      (groupCohomology.H2π_comp_map_apply
        (f := MonoidHom.id (U ≃ₐ[k] U)) (φ := valOrdHomOfCoeff R k U) cU)
  have hIntegral :
      eB.hom (unramifiedBocksteinIntegralClassOfCoeff R hU) =
        mLift (unramifiedBocksteinGroupClassOfCoeff R hU) := by
    simpa only [eB, mLift, φ] using
      (unramifiedBocksteinIntegralClassOfCoeff_toGroupCohomology
        (R := R) (k := k) (U := U) hU)
  have hLeft :
      mVal (eA.hom (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) =
        eB.hom (unramifiedBocksteinIntegralClassOfCoeff R hU) := by
    calc
      _ = eB.hom ((tateCohomologyFunctor 2).map (valOrdHomOfCoeff R k U)
          (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) :=
        (hnatVal (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)).symm
      _ = eB.hom (unramifiedBocksteinIntegralClassOfCoeff R hU) := by
        change eB.hom ((tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).hom
          ((tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).inv
            (unramifiedBocksteinIntegralClassOfCoeff R hU))) = _
        rw [(tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2).inv_hom_id_apply]
  change mVal (eA.hom (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) =
    mVal (groupCohomology.H2π (galUnitsOfCoeff R k U) cU)
  rw [hLeft, hIntegral,
    unramifiedBocksteinGroupClassOfCoeff_eq_carry R hU, hH2Lift,
    ← mapCocycles₂_valOrd_unramifiedCarryCocycleOfCoeff R 0 hU]
  exact hH2Val.symm

/-- **The valuation of the Nakayama sum of the unramified carry cocycle over an integer
coefficient ring** is the standard integer representative of the Frobenius exponent.  This is
`unramifiedCarry_nakayamaCocycleSum_val` for a base field in any universe. -/
theorem unramifiedCarry_nakayamaCocycleSum_valOfCoeff
    (p : ℕ) (hU : IsUnramifiedLocalExt k U) (g : U ≃ₐ[k] U) :
    valOrdHomOfCoeff R k U
        (nakayamaCocycleSum
          (galUnitsOfCoeff R k U) (unramifiedCarryCocycleOfCoeff R p hU) g) =
      ULift.up ((Multiplicative.toAdd (unramifiedGalZMod hU g)).val : ℤ) := by
  rw [nakayamaCocycleSum, map_sum]
  have hpoint (x : U ≃ₐ[k] U) :
      valOrdHomOfCoeff R k U ((unramifiedCarryCocycleOfCoeff R p hU) (x, g)) =
        ULift.up (unramifiedIntegerCarryInt hU (x, g)) := by
    change (carryIntToUnitsHomOfCoeff R hU ≫ valOrdHomOfCoeff R k U).hom.toLinearMap
        (unramifiedIntegerCarryCocycleOfCoeff R hU (x, g)) =
      ULift.up (unramifiedIntegerCarryInt hU (x, g))
    rw [valOrdHomOfCoeff_comp_carryIntToUnitsHomOfCoeff]
    change ULift.up
        (intRingEquiv R (unramifiedIntegerCarryOfCoeff R hU (x, g))) = _
    change ULift.up
        (intRingEquiv R
          ((intRingEquiv R).symm (unramifiedIntegerCarryInt hU (x, g)))) = _
    rw [RingEquiv.apply_symm_apply]
  simp_rw [hpoint]
  change (∑ x : U ≃ₐ[k] U,
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
        (unramifiedIntegerCarryInt hU (x, g))) =
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
      ((Multiplicative.toAdd (unramifiedGalZMod hU g)).val : ℤ)
  rw [← map_sum]
  apply congrArg (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
  have hn : (Module.finrank k U : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := k) (M := U)).ne'
  apply mul_left_cancel₀ hn
  have hperm :
      (∑ x : U ≃ₐ[k] U, carryExponentLiftInt hU (x * g)) =
        ∑ x : U ≃ₐ[k] U, carryExponentLiftInt hU x := by
    simpa using Equiv.sum_comp (Equiv.mulRight g) (carryExponentLiftInt hU)
  calc
    (Module.finrank k U : ℤ) *
        (∑ x : U ≃ₐ[k] U, unramifiedIntegerCarryInt hU (x, g)) =
      ∑ x : U ≃ₐ[k] U,
        (Module.finrank k U : ℤ) * unramifiedIntegerCarryInt hU (x, g) := by
          rw [Finset.mul_sum]
    _ = ∑ x : U ≃ₐ[k] U, carryNumeratorInt hU (x, g) := by
      apply Finset.sum_congr rfl
      intro x _
      change (Module.finrank k U : ℤ) *
          (carryNumeratorInt hU (x, g) / (Module.finrank k U : ℤ)) =
        carryNumeratorInt hU (x, g)
      exact Int.mul_ediv_cancel' (finrank_dvd_carryNumeratorInt hU (x, g))
    _ = (∑ _x : U ≃ₐ[k] U, carryExponentLiftInt hU g) -
        (∑ x : U ≃ₐ[k] U, carryExponentLiftInt hU (x * g)) +
        ∑ x : U ≃ₐ[k] U, carryExponentLiftInt hU x := by
      simp only [carryNumeratorInt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ _x : U ≃ₐ[k] U, carryExponentLiftInt hU g := by
      rw [hperm]
      abel
    _ = (Fintype.card (U ≃ₐ[k] U) : ℤ) * carryExponentLiftInt hU g := by
      simp
    _ = (Module.finrank k U : ℤ) *
        ((Multiplicative.toAdd (unramifiedGalZMod hU g)).val : ℤ) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      rfl

end IntegerCarry

end LocalFieldBasics

end
