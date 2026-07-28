import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClass
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassNeutral
import Otriangle.LFB.GaloisAction.UnramifiedUnitsOrdIso
import Otriangle.LFB.GaloisAction.UnramifiedUniformizer
import Otriangle.LFB.Tate.Nakayama

/-!
# The unit-valued unramified carry class

For a finite unramified extension `U/k`, this file realizes the explicit unramified fundamental
class by a concrete inhomogeneous two-cocycle.  The construction lifts the Frobenius exponent to
its standard integer representative, divides its coboundary by `[U : k]`, and sends the resulting
integer carry to the corresponding negative power of a base-field uniformizer.

The valuation of that negative power is the original integer carry.  Naturality of the
positive-degree Tate comparison and of `H2π` then identifies the resulting unit-valued class with
`explicitUnramifiedFundamentalClass`.  The representative calculation unfolds neither periodic/bar
coordinates nor an invariant-defined fundamental class.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## The chosen uniformizer of the carry construction

Nothing in this section mentions a representation, so the base field may live in any universe.
The declarations are used both by the integral carry cocycle below and by its
`…OfCoeff` companion. -/

section CarryUniformizer

variable {k U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- A uniformizer of `U`, chosen as the image of the distinguished base uniformizer. -/
noncomputable def carryUniformizerUnit (hU : IsUnramifiedLocalExt k U) : Uˣ :=
  Units.mk0 ((uniformizerUp hU : 𝒪[U]) : U) (by
    exact_mod_cast uniformizerUp_ne_zero hU)

/-- The chosen unit-valued uniformizer is fixed by every `k`-automorphism of `U`. -/
theorem carryUniformizerUnit_fixed (hU : IsUnramifiedLocalExt k U)
    (σ : U ≃ₐ[k] U) : σ • carryUniformizerUnit hU = carryUniformizerUnit hU := by
  apply Units.ext
  change σ (((uniformizerUp hU : 𝒪[U]) : U)) =
    ((uniformizerUp hU : 𝒪[U]) : U)
  exact congrArg Subtype.val (uniformizerUp_fixed hU σ)

/-- The chosen unit-valued uniformizer has normalized order `-1`. -/
theorem carryUniformizerUnit_ord (hU : IsUnramifiedLocalExt k U) :
    ordHom U (carryUniformizerUnit hU) = Multiplicative.ofAdd (-1 : ℤ) := by
  apply ordHom_irreducible
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
  · exact uniformizerUp_ne_zero hU
  · exact maximalIdeal_eq_span_uniformizerUp hU

end CarryUniformizer

variable {k U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The standard integer lift of the Frobenius exponent in `ZMod [U : k]`. -/
private noncomputable def carryExponentLift (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) → ℤ :=
  fun σ => (unramifiedExponentCocycle hU σ).val

/-- Reduction modulo `[U : k]` sends the standard integer lift back to the exponent cocycle. -/
private theorem carryExponentLift_mod (hU : IsUnramifiedLocalExt k U) :
    (finiteBocksteinMod (U ≃ₐ[k] U) (Module.finrank k U)).hom ∘
        carryExponentLift hU = unramifiedExponentCocycle hU := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  funext σ
  simp [Function.comp_apply, carryExponentLift, finiteBocksteinMod]

/-- The integral coboundary numerator of the standard exponent lift. -/
private noncomputable def carryNumerator (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) × (U ≃ₐ[k] U) → ℤ :=
  fun st => carryExponentLift hU st.2 - carryExponentLift hU (st.1 * st.2) +
    carryExponentLift hU st.1

/-- The degree divides every value of the coboundary numerator. -/
private theorem finrank_dvd_carryNumerator (hU : IsUnramifiedLocalExt k U) (st) :
    (Module.finrank k U : ℤ) ∣ carryNumerator hU st := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp [carryNumerator, carryExponentLift]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  have hc := (groupCohomology.mem_cocycles₁_iff
    (unramifiedExponentCocycle hU)).1 (unramifiedExponentCocycle hU).2 st.1 st.2
  change unramifiedExponentCocycle hU (st.1 * st.2) =
    unramifiedExponentCocycle hU st.2 + unramifiedExponentCocycle hU st.1 at hc
  rw [hc]
  abel

/-- The integer carry obtained by dividing the exponent-lift coboundary by `[U : k]`. -/
private noncomputable def unramifiedIntegerCarry (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) × (U ≃ₐ[k] U) → ℤ :=
  fun st => carryNumerator hU st / (Module.finrank k U : ℤ)

/-- Multiplication by the degree recovers the coboundary of the standard exponent lift. -/
private theorem finiteBocksteinMul_comp_unramifiedIntegerCarry
    (hU : IsUnramifiedLocalExt k U) :
    (finiteBocksteinMul (U ≃ₐ[k] U) (Module.finrank k U)).hom ∘
        unramifiedIntegerCarry hU =
      groupCohomology.d₁₂ (Rep.trivial ℤ (U ≃ₐ[k] U) ℤ) (carryExponentLift hU) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  funext st
  rw [groupCohomology.d₁₂_hom_apply]
  change (Module.finrank k U : ℤ) *
      (carryNumerator hU st / (Module.finrank k U : ℤ)) = _
  rw [Int.mul_ediv_cancel' (finrank_dvd_carryNumerator hU st)]
  simp [carryNumerator]

/-- The integer carry, bundled as an integral degree-two cocycle. -/
private noncomputable def unramifiedIntegerCarryCocycle
    (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₂ (Rep.trivial ℤ (U ≃ₐ[k] U) ℤ) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact ⟨unramifiedIntegerCarry hU,
    groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂
      (finiteBocksteinShortExact (S := ZMod (Module.finrank k U))
        (U ≃ₐ[k] U) (Module.finrank k U))
      (finiteBocksteinMul_comp_unramifiedIntegerCarry hU)⟩

/-- The integral Bockstein class is represented by the integer carry cocycle. -/
private theorem unramifiedBocksteinGroupClass_eq_carry
    (hU : IsUnramifiedLocalExt k U) :
    unramifiedBocksteinGroupClass hU =
      groupCohomology.H2π _ (unramifiedIntegerCarryCocycle hU) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact finiteBocksteinClass_eq_H2π_of_lift
    (U ≃ₐ[k] U) (Module.finrank k U) (unramifiedExponentCocycle hU)
    (carryExponentLift hU) (carryExponentLift_mod hU)
    (unramifiedIntegerCarry hU) (finiteBocksteinMul_comp_unramifiedIntegerCarry hU)

/-- The coefficient map sending `z` to the `-z`-th power of the base uniformizer. -/
private noncomputable def carryIntToUnitsHom (hU : IsUnramifiedLocalExt k U) :
    Rep.trivial ℤ (U ≃ₐ[k] U) ℤ ⟶ galUnits k U := by
  let f : ℤ →+ Additive Uˣ :=
    { toFun := fun z => Additive.ofMul ((carryUniformizerUnit hU) ^ (-z))
      map_zero' := by simp
      map_add' := by
        intro x y
        apply Additive.toMul.injective
        simp only [toMul_add, toMul_ofMul]
        rw [show -(x + y) = -x + -y by omega, zpow_add, zpow_neg, zpow_neg] }
  refine Rep.ofHom ⟨f.toIntLinearMap, ?_⟩
  intro σ
  apply LinearMap.ext
  intro z
  apply Additive.toMul.injective
  dsimp [f]
  change (carryUniformizerUnit hU) ^ (-z) =
    σ • ((carryUniformizerUnit hU) ^ (-z))
  symm
  change Units.map σ.toMonoidHom ((carryUniformizerUnit hU) ^ (-z)) = _
  rw [map_zpow]
  change (σ • carryUniformizerUnit hU) ^ (-z) = _
  rw [carryUniformizerUnit_fixed]

/-- Valuation composed with the uniformizer-power section is the canonical `ULift` map. -/
private theorem valOrdHom_comp_carryIntToUnitsHom (hU : IsUnramifiedLocalExt k U) :
    carryIntToUnitsHom hU ≫ valOrdHom k U =
      (trivialIntULiftIso (U ≃ₐ[k] U)).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  dsimp [carryIntToUnitsHom, valOrdHom, trivialIntULiftIso]
  change Multiplicative.toAdd
      (ordHom U ((carryUniformizerUnit hU) ^ (-z))) = z
  rw [map_zpow, carryUniformizerUnit_ord]
  simp

/-- The unit-valued unramified carry two-cocycle.

It is the image of the standard integer carry under the equivariant map sending `z` to the
`-z`-th power of a base-field uniformizer. -/
noncomputable def unramifiedCarryCocycle (_p : ℕ) (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₂ (galUnits k U) :=
  groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
    (carryIntToUnitsHom hU) (unramifiedIntegerCarryCocycle hU)

/-- The transported integral Bockstein class maps to the corresponding ordinary cohomology
class under the positive-degree Tate comparison. -/
private theorem unramifiedBocksteinIntegralClass_toGroupCohomology
    (hU : IsUnramifiedLocalExt k U) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom
      (unramifiedBocksteinIntegralClass hU) =
    groupCohomology.map (MonoidHom.id (U ≃ₐ[k] U))
      (trivialIntULiftIso (U ≃ₐ[k] U)).hom 2
      (unramifiedBocksteinGroupClass hU) := by
  let φ := (trivialIntULiftIso (U ≃ₐ[k] U)).hom
  let eA := (TateCohomology.isoGroupCohomology 2).app
    (Rep.trivial ℤ (U ≃ₐ[k] U) ℤ)
  let x := eA.inv (unramifiedBocksteinGroupClass hU)
  change ((TateCohomology.isoGroupCohomology 2).app _).hom
      ((tateCohomologyFunctor 2).map φ x) =
    (groupCohomology.functor ℤ (U ≃ₐ[k] U) 2).map φ
      (unramifiedBocksteinGroupClass hU)
  have hnat := ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x
  calc
    _ = (groupCohomology.functor ℤ (U ≃ₐ[k] U) 2).map φ
        (eA.hom x) := hnat
    _ = _ := by rw [show eA.hom x = unramifiedBocksteinGroupClass hU from
      eA.inv_hom_id_apply _]

/-- The group-cohomology valuation isomorphism obtained from the Tate valuation isomorphism. -/
private noncomputable def groupUnitsOrdIso
    (hU : IsUnramifiedLocalExt k U) :
    groupCohomology (galUnits k U) 2 ≅
      groupCohomology
        (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2 :=
  ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).symm ≪≫
    tateUnitsOrdIso_of_unramified hU 2 ≪≫
    (TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))

/-- The forward map of `groupUnitsOrdIso` is the ordinary cohomology map induced by valuation. -/
private theorem groupUnitsOrdIso_hom_eq_map
    (hU : IsUnramifiedLocalExt k U) :
    (groupUnitsOrdIso hU).hom =
      groupCohomology.map (A := galUnits k U)
        (B := Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))
        (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHom k U) 2 := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).inv ≫
      (tateCohomologyFunctor 2).map (valOrdHom k U) ≫
      ((TateCohomology.isoGroupCohomology 2).app _).hom =
    (groupCohomology.functor ℤ (U ≃ₐ[k] U) 2).map (valOrdHom k U)
  have hnat :=
    (TateCohomology.isoGroupCohomology 2).hom.naturality (valOrdHom k U)
  have hpre := congrArg
    (fun q => ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).inv ≫ q)
    hnat
  calc
    _ = ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).inv ≫
        ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom ≫
        (groupCohomology.functor ℤ (U ≃ₐ[k] U) 2).map (valOrdHom k U) := hpre
    _ = _ := by simp

/-- The ordinary degree-two cohomology map induced by valuation is injective for an unramified
local extension.

Proved by transporting the Tate-cohomology valuation isomorphism through the positive-degree
comparison with ordinary group cohomology. -/
theorem groupCohomology_valOrdHom_injective
    (hU : IsUnramifiedLocalExt k U) :
    Function.Injective
      (groupCohomology.map (A := galUnits k U)
        (B := Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))
        (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHom k U) 2) := by
  rw [← groupUnitsOrdIso_hom_eq_map hU]
  exact (groupUnitsOrdIso hU).toLinearEquiv.injective

/-- Applying valuation to the unit-valued carry recovers the lifted integer carry cocycle. -/
private theorem mapCocycles₂_valOrd_unramifiedCarryCocycle
    (p : ℕ) (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
        (valOrdHom k U) (unramifiedCarryCocycle p hU) =
      groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
        (trivialIntULiftIso (U ≃ₐ[k] U)).hom
        (unramifiedIntegerCarryCocycle hU) := by
  apply groupCohomology.cocycles₂_ext
  intro σ τ
  change (carryIntToUnitsHom hU ≫ valOrdHom k U).hom.toLinearMap
      (unramifiedIntegerCarryCocycle hU (σ, τ)) =
    (trivialIntULiftIso (U ≃ₐ[k] U)).hom.hom.toLinearMap
      (unramifiedIntegerCarryCocycle hU (σ, τ))
  exact congrArg
    (fun f => f.hom.toLinearMap (unramifiedIntegerCarryCocycle hU (σ, τ)))
    (valOrdHom_comp_carryIntToUnitsHom hU)

/-- The characteristic-neutral explicit unramified fundamental class is represented by the
unit-valued carry cocycle at the canonical dummy index. -/
theorem explicitUnramifiedFundamentalClass_of_unramified_toGroupCohomology
    (hU : IsUnramifiedLocalExt k U) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
        (explicitUnramifiedFundamentalClass_of_unramified hU) =
      groupCohomology.H2π (galUnits k U) (unramifiedCarryCocycle 0 hU) := by
  apply groupCohomology_valOrdHom_injective hU
  let eA := (TateCohomology.isoGroupCohomology 2).app (galUnits k U)
  let eB := (TateCohomology.isoGroupCohomology 2).app
    (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))
  let φ := (trivialIntULiftIso (U ≃ₐ[k] U)).hom
  let cZ := unramifiedIntegerCarryCocycle hU
  let cU := unramifiedCarryCocycle 0 hU
  let mVal := groupCohomology.map (A := galUnits k U)
    (B := Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))
    (MonoidHom.id (U ≃ₐ[k] U)) (valOrdHom k U) 2
  let mLift := groupCohomology.map
    (A := Rep.trivial ℤ (U ≃ₐ[k] U) ℤ)
    (B := Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))
    (MonoidHom.id (U ≃ₐ[k] U)) φ 2
  have hnatVal (x : ↑(tateCohomology (galUnits k U) 2)) :
      eB.hom ((tateCohomologyFunctor 2).map (valOrdHom k U) x) =
        mVal (eA.hom x) := by
    exact ConcreteCategory.congr_hom
      ((TateCohomology.isoGroupCohomology 2).hom.naturality (valOrdHom k U)) x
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
            (valOrdHom k U) cU) := by
    simpa only [mVal] using
      (groupCohomology.H2π_comp_map_apply
        (f := MonoidHom.id (U ≃ₐ[k] U)) (φ := valOrdHom k U) cU)
  have hIntegral :
      eB.hom (unramifiedBocksteinIntegralClass hU) =
        mLift (unramifiedBocksteinGroupClass hU) := by
    simpa only [eB, mLift, φ] using
      (unramifiedBocksteinIntegralClass_toGroupCohomology
        (k := k) (U := U) hU)
  have hLeft :
      mVal (eA.hom (explicitUnramifiedFundamentalClass_of_unramified hU)) =
        eB.hom (unramifiedBocksteinIntegralClass hU) := by
    calc
      _ = eB.hom ((tateCohomologyFunctor 2).map (valOrdHom k U)
          (explicitUnramifiedFundamentalClass_of_unramified hU)) :=
        (hnatVal (explicitUnramifiedFundamentalClass_of_unramified hU)).symm
      _ = eB.hom (unramifiedBocksteinIntegralClass hU) := by
        change eB.hom ((tateUnitsOrdIso_of_unramified hU 2).hom
          ((tateUnitsOrdIso_of_unramified hU 2).inv
            (unramifiedBocksteinIntegralClass hU))) = _
        rw [(tateUnitsOrdIso_of_unramified hU 2).inv_hom_id_apply]
  change mVal (eA.hom (explicitUnramifiedFundamentalClass_of_unramified hU)) =
    mVal (groupCohomology.H2π (galUnits k U) cU)
  rw [hLeft, hIntegral,
    unramifiedBocksteinGroupClass_eq_carry hU, hH2Lift,
    ← mapCocycles₂_valOrd_unramifiedCarryCocycle 0 hU]
  exact hH2Val.symm

/-- The explicit unramified fundamental class is represented by the unit-valued carry cocycle.

Proved by applying the injective valuation map, using the explicit finite Bockstein representative,
and commuting both coefficient maps with the positive-degree Tate comparison and `H2π`. -/
theorem explicitUnramifiedFundamentalClass_toGroupCohomology
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] U]
    [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U) :
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
        (explicitUnramifiedFundamentalClass p hU) =
      groupCohomology.H2π (galUnits k U) (unramifiedCarryCocycle p hU) := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified,
    unramifiedCarryCocycle] using
    (explicitUnramifiedFundamentalClass_of_unramified_toGroupCohomology hU)

/-- The valuation of the Nakayama sum of the unramified carry cocycle is the standard integer
representative of the Frobenius exponent. -/
theorem unramifiedCarry_nakayamaCocycleSum_val
    {K E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) (hE : IsUnramifiedLocalExt K E) (g : E ≃ₐ[K] E) :
    valOrdHom K E
        (nakayamaCocycleSum
          (galUnits K E) (unramifiedCarryCocycle p hE) g) =
      ULift.up ((unramifiedExponentCocycle hE g).val) := by
  rw [nakayamaCocycleSum, map_sum]
  have hpoint (x : E ≃ₐ[K] E) :
      valOrdHom K E ((unramifiedCarryCocycle p hE) (x, g)) =
        ULift.up (unramifiedIntegerCarry hE (x, g)) := by
    change (carryIntToUnitsHom hE ≫ valOrdHom K E).hom.toLinearMap
        (unramifiedIntegerCarryCocycle hE (x, g)) =
      ULift.up (unramifiedIntegerCarry hE (x, g))
    rw [valOrdHom_comp_carryIntToUnitsHom]
    rfl
  simp_rw [hpoint]
  change (∑ x : E ≃ₐ[K] E,
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
        (unramifiedIntegerCarry hE (x, g))) =
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
      ((unramifiedExponentCocycle hE g).val)
  rw [← map_sum]
  apply congrArg (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
  have hn : (Module.finrank K E : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := E)).ne'
  apply mul_left_cancel₀ hn
  have hperm :
      (∑ x : E ≃ₐ[K] E, carryExponentLift hE (x * g)) =
        ∑ x : E ≃ₐ[K] E, carryExponentLift hE x := by
    simpa using Equiv.sum_comp (Equiv.mulRight g) (carryExponentLift hE)
  calc
    (Module.finrank K E : ℤ) *
        (∑ x : E ≃ₐ[K] E, unramifiedIntegerCarry hE (x, g)) =
      ∑ x : E ≃ₐ[K] E,
        (Module.finrank K E : ℤ) * unramifiedIntegerCarry hE (x, g) := by
          rw [Finset.mul_sum]
    _ = ∑ x : E ≃ₐ[K] E, carryNumerator hE (x, g) := by
      apply Finset.sum_congr rfl
      intro x _
      change (Module.finrank K E : ℤ) *
          (carryNumerator hE (x, g) / (Module.finrank K E : ℤ)) =
        carryNumerator hE (x, g)
      exact Int.mul_ediv_cancel' (finrank_dvd_carryNumerator hE (x, g))
    _ = (∑ _x : E ≃ₐ[K] E, carryExponentLift hE g) -
        (∑ x : E ≃ₐ[K] E, carryExponentLift hE (x * g)) +
        ∑ x : E ≃ₐ[K] E, carryExponentLift hE x := by
      simp only [carryNumerator, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ _x : E ≃ₐ[K] E, carryExponentLift hE g := by
      rw [hperm]
      abel
    _ = (Fintype.card (E ≃ₐ[K] E) : ℤ) * carryExponentLift hE g := by
      simp
    _ = (Module.finrank K E : ℤ) *
        (unramifiedExponentCocycle hE g).val := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      rfl

end LocalFieldBasics
