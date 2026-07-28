import Otriangle.LFB.Extension.CompositumDegree
import Otriangle.LFB.GaloisAction.UnramifiedCarryClass
import Otriangle.LFB.GaloisAction.UnramifiedCarryClassOfCoeff

/-!
# Descent of the explicit unramified fundamental class

This file proves that the explicit unramified carry class vanishes after base change to the
same-degree compositum over the general extension.  The target valuation of the carry cocycle is
the ramification-index multiple of its source valuation.  An averaging primitive kills this
integer cocycle when the target Galois-group order divides that coefficient, and injectivity of
the valuation map returns the vanishing statement to unit coefficients.

## Main results

* `compositumCarry_val_pointwise`: pointwise valuation after compositum base change.
* `compositumCarry_val_mem_coboundaries`: the valuation cocycle is a coboundary.
* `compositumCarry_H2π_eq_zero`: the unit-valued base-changed carry class vanishes.
* `sameDegree_explicitUnramifiedFundamentalClass_baseChange_eq_zero`: the explicit unramified
  fundamental class vanishes after same-degree compositum base change.
* `sameDegree_explicitUnramifiedFundamentalClass_infU_restrict_eq_zero`: its inflated image
  restricts trivially to the subgroup fixing the general leg.
* `sameDegree_explicitUnramifiedFundamentalClass_infU_mem_range_infL`: that inflated image lies
  in the range of inflation from the general leg.
-/

open CategoryTheory Rep
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Ramification coefficient in a compositum tower -/

/-- In a local-field compositum with unramified lower and upper legs, the ramification index of
the other leg equals the ramification index of the general base extension.

Proved by applying multiplicativity of ramification indices to the two towers through the common
overfield and using that both specified unramified indices are one. -/
theorem ramificationIdx_um_eq_kl
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    [ValuativeExtension U M]
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M) :
    Ideal.ramificationIdx' 𝓂[U] 𝓂[M] =
      Ideal.ramificationIdx' 𝓂[k] 𝓂[L] := by
  letI : IsScalarTower 𝒪[k] 𝒪[L] 𝒪[M] :=
    IsScalarTower.of_algebraMap_eq fun x => by
      apply Subtype.ext
      exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq k L M) x.1
  letI : IsScalarTower 𝒪[k] 𝒪[U] 𝒪[M] :=
    IsScalarTower.of_algebraMap_eq fun x => by
      apply Subtype.ext
      exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq k U M) x.1
  have hLM : Ideal.map (algebraMap 𝒪[L] 𝒪[M]) 𝓂[L] ≤ 𝓂[M] :=
    Ideal.map_le_iff_le_comap.mpr Ideal.LiesOver.over.le
  have hUM : Ideal.map (algebraMap 𝒪[U] 𝒪[M]) 𝓂[U] ≤ 𝓂[M] :=
    Ideal.map_le_iff_le_comap.mpr Ideal.LiesOver.over.le
  have hKLM := Ideal.ramificationIdx'_algebra_tower
    (p := 𝓂[k]) (P := 𝓂[L]) (Q := 𝓂[M])
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field 𝒪[L]))
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field 𝒪[k]))
    hLM
  have hKUM := Ideal.ramificationIdx'_algebra_tower
    (p := 𝓂[k]) (P := 𝓂[U]) (Q := 𝓂[M])
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field 𝒪[U]))
    (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field 𝒪[k]))
    hUM
  rw [ramificationIdx'_eq_one_of_unramified hM, mul_one] at hKLM
  rw [ramificationIdx'_eq_one_of_unramified hU, one_mul] at hKUM
  exact hKUM.symm.trans hKLM

/-! ## Valuation of the base-changed carry -/

/-- Applying target valuation to the base-changed carry multiplies the source valuation carry by
the ramification index of the general leg.

Proved by the ramification scaling formula for normalized order and the two-tower ramification
identity above.  The two negative signs in the carry construction and the order of a uniformizer
therefore give a positive coefficient. -/
theorem compositumCarry_val_pointwise
    {k L U M : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (σ τ : M ≃ₐ[L] M) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycle p hU)
    groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
        (valOrdHom L M) cM (σ, τ) =
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) •
        groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
          (valOrdHom k U) (unramifiedCarryCocycle p hU)
          (r σ, r τ) := by
  letI : ValuativeExtension U M :=
    finiteLocalTowerValuativeExtension (k := k) (L := U) (M := M)
  have hidx := ramificationIdx_um_eq_kl (hU := hU) (hM := hM)
  change ULift.up (Multiplicative.toAdd
      (ordHom M (Units.map (algebraMap U M).toMonoidHom
        (Additive.toMul (unramifiedCarryCocycle p hU
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) σ,
           compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) τ)))))) =
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) •
      ULift.up (Multiplicative.toAdd
        (ordHom U (Additive.toMul (unramifiedCarryCocycle p hU
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) σ,
           compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) τ)))))
  apply ULift.ext
  simp only [ULift.smul_down, smul_eq_mul]
  rw [← hidx]
  exact ordHom_map_eq_ramificationIdx _

/-! ## Averaging a trivial integer cocycle -/

/-- The identity coefficient map from a restricted trivial integer representation to the literal
trivial representation of the source group. -/
private noncomputable def resTrivialIntHom
    {G H : Type} [Group G] [Group H] (r : H →* G) :
    Rep.res r (Rep.trivial ℤ G (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ H (ULift.{0} ℤ) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro h
  rfl

/-- A scalar multiple of a trivial integer two-cocycle is a coboundary when the finite group order
divides the scalar.

If e = |G| q, the primitive is g ↦ q times the sum of c(g,x) over x in G.  The cocycle identity
and the permutation x ↦ t*x give its coboundary formula. -/
private theorem mem_coboundaries_of_pointwise_smul_of_card_dvd
    {G : Type} [Group G] [Fintype G]
    (c d : groupCohomology.cocycles₂
      (Rep.trivial ℤ G (ULift.{0} ℤ)))
    (e : ℤ)
    (hcard : (Fintype.card G : ℤ) ∣ e)
    (hd : ∀ s t : G, d (s, t) = e • c (s, t)) :
    ⇑d ∈ groupCohomology.coboundaries₂
      (Rep.trivial ℤ G (ULift.{0} ℤ)) := by
  obtain ⟨q, hq⟩ := hcard
  rw [groupCohomology.coboundaries₂]
  refine ⟨fun g => q • ∑ x : G, c (g, x), ?_⟩
  funext st
  obtain ⟨s, t⟩ := st
  rw [groupCohomology.d₁₂_hom_apply]
  change q • (∑ x : G, c (t, x)) -
      q • (∑ x : G, c (s * t, x)) +
      q • (∑ x : G, c (s, x)) = d (s, t)
  rw [hd]
  have hc (x : G) :
      c (s * t, x) + c (s, t) =
        c (t, x) + c (s, t * x) := by
    simpa using
      (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 s t x
  have hsum :
      (∑ x : G, c (s * t, x)) +
          (Fintype.card G : ℕ) • c (s, t) =
        (∑ x : G, c (t, x)) + ∑ x : G, c (s, t * x) := by
    change (∑ x : G, c (s * t, x)) +
        Finset.univ.card • c (s, t) =
      (∑ x : G, c (t, x)) + ∑ x : G, c (s, t * x)
    rw [← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact hc x
  have hperm :
      (∑ x : G, c (s, t * x)) = ∑ x : G, c (s, x) := by
    exact Equiv.sum_comp (Equiv.mulLeft t) (fun x => c (s, x))
  have hprimitive :
      (Fintype.card G : ℤ) • c (s, t) =
        (∑ x : G, c (t, x)) -
          (∑ x : G, c (s * t, x)) +
          (∑ x : G, c (s, x)) := by
    rw [hperm] at hsum
    have hsum' :
        (∑ x : G, c (s * t, x)) +
            (Fintype.card G : ℤ) • c (s, t) =
          (∑ x : G, c (t, x)) + ∑ x : G, c (s, x) := by
      simpa using hsum
    calc
      (Fintype.card G : ℤ) • c (s, t) =
          ((∑ x : G, c (s * t, x)) +
            (Fintype.card G : ℤ) • c (s, t)) -
            (∑ x : G, c (s * t, x)) := by abel
      _ = ((∑ x : G, c (t, x)) + ∑ x : G, c (s, x)) -
            (∑ x : G, c (s * t, x)) := by rw [hsum']
      _ = _ := by abel
  calc
    q • (∑ x : G, c (t, x)) -
          q • (∑ x : G, c (s * t, x)) +
          q • (∑ x : G, c (s, x)) =
        q • ((∑ x : G, c (t, x)) -
          (∑ x : G, c (s * t, x)) +
          (∑ x : G, c (s, x))) := by
            simp only [smul_sub, smul_add]
    _ = q • ((Fintype.card G : ℤ) • c (s, t)) := by rw [← hprimitive]
    _ = e • c (s, t) := by
      rw [hq]
      simp only [smul_smul]
      rw [mul_comm q]

/-! ## Vanishing in ordinary group cohomology -/

/-- The valuation of the base-changed carry cocycle is a coboundary whenever the target Galois
group order divides the ramification index. -/
theorem compositumCarry_val_mem_coboundaries
    {k L U M : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycle p hU)
    let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHom L M) cM
    ⇑d ∈ groupCohomology.coboundaries₂
      (Rep.trivial ℤ (M ≃ₐ[L] M) (ULift.{0} ℤ)) := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycle p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHom L M) cM
  let c := groupCohomology.mapCocycles₂ r
    ((Rep.resFunctor r).map (valOrdHom k U) ≫ resTrivialIntHom r)
    (unramifiedCarryCocycle p hU)
  apply mem_coboundaries_of_pointwise_smul_of_card_dvd c d
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) hdiv
  intro s t
  have hp := compositumCarry_val_pointwise
    (p := p) hU hM s t
  change d (s, t) =
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) • c (s, t)
  have hc :
      c (s, t) =
        groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
          (valOrdHom k U) (unramifiedCarryCocycle p hU)
          (r s, r t) := by
    rfl
  rw [hc]
  simpa only [d, cM, r] using hp

/-- The ordinary cohomology class of the valuation of the base-changed carry is zero under the
same divisibility hypothesis. -/
theorem compositumCarry_val_H2π_eq_zero
    {k L U M : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycle p hU)
    let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHom L M) cM
    groupCohomology.H2π _ d = 0 := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycle p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHom L M) cM
  apply (groupCohomology.H2π_eq_zero_iff d).2
  exact compositumCarry_val_mem_coboundaries p hU hM hdiv

/-- The unit-valued base-changed carry class is zero when the target Galois-group order divides
the ramification index.

Proved by mapping the class through valuation, using the preceding explicit coboundary, and
applying injectivity of the valuation-induced map on second group cohomology. -/
theorem compositumCarry_H2π_eq_zero
    {k L U M : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycle p hU)
    groupCohomology.H2π _ cM = 0 := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHom (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycle p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHom L M) cM
  apply groupCohomology_valOrdHom_injective hM
  rw [map_zero]
  have hnat := groupCohomology.H2π_comp_map_apply
    (f := MonoidHom.id (M ≃ₐ[L] M)) (φ := valOrdHom L M) cM
  change groupCohomology.map (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHom L M) 2 (groupCohomology.H2π _ cM) =
    groupCohomology.H2π _ d at hnat
  rw [hnat]
  exact compositumCarry_val_H2π_eq_zero p hU hM hdiv

/-! ## Same-degree compositum specialization -/

/-- The same-degree compositum over an integer coefficient ring carries the characteristic-neutral
local-field tower structures supplied by its field-theoretic data. -/
noncomputable def sameDegreeCompositumLocalFieldPackageOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    CompositumLocalFieldPackage k L D.M :=
  sameDegreeCompositumLocalFieldPackageGeneral hU hdegree

/-- The same-degree compositum over an integer coefficient ring is unramified over its general
leg. -/
theorem sameDegreeUnramifiedCompositum_isUnramifiedOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    IsUnramifiedLocalExt L D.M :=
  sameDegreeUnramifiedCompositum_isUnramifiedGeneral hU hdegree

/-- The relative degree of the same-degree compositum over an integer coefficient ring is the
ramification index of the general leg. -/
theorem sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdxOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    Module.finrank L D.M = Ideal.ramificationIdx' 𝓂[k] 𝓂[L] :=
  sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdxGeneral hU hdegree

/-- For the same-degree unramified compositum, the base-changed carry class is zero.

The Galois-group order is the relative degree of the compositum, and the landed degree formula
identifies that degree with the ramification index of the general leg.  Thus the divisibility
hypothesis of `compositumCarry_H2π_eq_zero` holds with quotient one. -/
theorem sameDegreeCompositumCarry_H2π_eq_zero
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalFieldPackage hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := D.M))
      (unramifiedCarryCocycle 0 hU)
    groupCohomology.H2π _ cM = 0 := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackage hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  have hM : IsUnramifiedLocalExt L D.M :=
    sameDegreeUnramifiedCompositum_isUnramified hU hdegree
  apply compositumCarry_H2π_eq_zero 0 hU hM
  refine ⟨1, ?_⟩
  have hcard : Fintype.card (D.M ≃ₐ[L] D.M) =
      Ideal.ramificationIdx' 𝓂[k] 𝓂[L] := by
    rw [← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank L D.M]
    exact sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdx
      hU hdegree
  simpa using congrArg (fun n : ℕ => (n : ℤ)) hcard.symm

/-- The characteristic-neutral explicit unramified fundamental class becomes zero in ordinary
degree-two group cohomology after base change to the same-degree compositum. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_of_unramified_baseChange_eq_zero
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalFieldPackage hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
    let φ := compositumUnitsHom (k := k) (L := L) (U := U) (M := D.M)
    groupCohomology.map r φ 2
      (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
        (explicitUnramifiedFundamentalClass_of_unramified hU)) = 0 := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackage hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
  let φ := compositumUnitsHom (k := k) (L := L) (U := U) (M := D.M)
  rw [explicitUnramifiedFundamentalClass_of_unramified_toGroupCohomology hU]
  change groupCohomology.map r φ 2
    (groupCohomology.H2π (galUnits k U) (unramifiedCarryCocycle 0 hU)) = 0
  rw [groupCohomology.H2π_comp_map_apply]
  exact sameDegreeCompositumCarry_H2π_eq_zero hU hdegree

/-- The explicit unramified fundamental class becomes zero in ordinary degree-two group
cohomology after base change to the same-degree compositum.

This is the cocycle-level same-degree vanishing above, transported through the positive-degree
Tate-to-group-cohomology comparison and naturality of `H2π`. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_baseChange_eq_zero
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalPackage p hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    letI : Algebra ℚ_[p] D.M := P.algebraQpM
    letI : IsScalarTower ℚ_[p] L D.M := P.scalarTowerQpLM
    letI : IsScalarTower ℚ_[p] k D.M := P.scalarTowerQpKM
    letI : FiniteDimensional ℚ_[p] D.M := P.finiteDimensionalQpM
    letI : ValuativeExtension ℚ_[p] D.M := P.valuativeExtensionQpM
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
    let φ := compositumUnitsHom (k := k) (L := L) (U := U) (M := D.M)
    groupCohomology.map r φ 2
      (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom
        (explicitUnramifiedFundamentalClass p hU)) = 0 := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified,
    unramifiedCarryCocycle] using
    (sameDegree_explicitUnramifiedFundamentalClass_of_unramified_baseChange_eq_zero
      hU hdegree)

/-! ## Restriction zero and range membership -/

/-- Identify the subgroup fixing the `L`-field range with the relative Galois group over `L`. -/
noncomputable def relativeAutEquivForDescent
    {k L M : Type u} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup ≃* (M ≃ₐ[L] M) where
  toFun σ :=
    { toRingEquiv := σ.1.toRingEquiv
      commutes' := fun l => by
        simpa using σ.property ⟨algebraMap L M l, ⟨l, rfl⟩⟩ }
  invFun σ :=
    ⟨σ.restrictScalars k, by
      intro x
      obtain ⟨l, hl⟩ := x.property
      change σ (x : M) = x
      rw [← hl]
      exact σ.commutes l⟩
  left_inv σ := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' σ τ := by ext; rfl

/-- Transport ordinary degree-two cohomology from the fixing subgroup to the relative
Galois group over `L`. -/
private noncomputable def relativeCohomologyIsoForDescent
    {k L M : Type} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    groupCohomology (Rep.res N.subtype (galUnits k M)) 2 ≅
      groupCohomology (galUnits L M) 2 := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
  let eA : (Rep.res N.subtype (galUnits k M)).V ≃ₗ[ℤ] (galUnits L M).V :=
    LinearEquiv.refl ℤ (Rep.res N.subtype (galUnits k M)).V
  have hequiv (g : N) :
      eA.toLinearMap.comp ((Rep.res N.subtype (galUnits k M)).ρ g) =
        ((galUnits L M).ρ (eG g)).comp eA.toLinearMap := by
    rfl
  exact groupCohomology.mapIso eG eA hequiv 2

/-- The identity coefficient morphism underlying relative cohomology transport. -/
private noncomputable def relativeUnitsHomForDescent
    {k L M : Type} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
    Rep.res eG.symm.toMonoidHom (Rep.res N.subtype (galUnits k M)) ⟶
      galUnits L M := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
  let fL :
      (Rep.res eG.symm.toMonoidHom (Rep.res N.subtype (galUnits k M))).V →ₗ[ℤ]
        (galUnits L M).V := LinearMap.id
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  rfl

/-- The forward relative cohomology isomorphism is the corresponding ordinary cohomology
map. -/
private theorem relativeCohomologyIsoForDescent_hom
    {k L M : Type} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
    (relativeCohomologyIsoForDescent (k := k) (L := L) (M := M)).hom =
      groupCohomology.map eG.symm.toMonoidHom
        (relativeUnitsHomForDescent (k := k) (L := L) (M := M)) 2 := by
  dsimp only [relativeCohomologyIsoForDescent]
  rw [groupCohomology.mapIso_hom]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  rfl

/-- Restriction after the wrapper tower map agrees with the actual compositum base-change
map after relative cohomology transport. -/
private theorem relativeRestrictionTowerMapForDescent
    {k L U M : Type} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U] :
    let iU := IsScalarTower.toAlgHom k U M
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    let eH := relativeCohomologyIsoForDescent (k := k) (L := L) (M := M)
    groupCohomology.map (towerAutHom iU) (towerUnitsHom iU) 2 ≫
        (groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k M) ≫
        eH.hom =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (compositumUnitsHom (k := k) (L := L) (U := U) (M := M)) 2 := by
  dsimp only
  rw [relativeCohomologyIsoForDescent_hom]
  change groupCohomology.map
      (towerAutHom (IsScalarTower.toAlgHom k U M))
      (towerUnitsHom (IsScalarTower.toAlgHom k U M)) 2 ≫
      groupCohomology.map
        (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup.subtype
        (𝟙 _) 2 ≫
      groupCohomology.map
        (relativeAutEquivForDescent (k := k) (L := L) (M := M)).symm.toMonoidHom
        (relativeUnitsHomForDescent (k := k) (L := L) (M := M)) 2 = _
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro g
    apply AlgEquiv.ext
    intro x
    have htower (sigma : M ≃ₐ[k] M) (y : U) :
        algebraMap U M
            (towerAutHom (IsScalarTower.toAlgHom k U M) sigma y) =
          sigma (algebraMap U M y) := by
      let i := IsScalarTower.toAlgHom k U M
      let E := i.fieldRange
      let e : U ≃ₐ[k] E := i.equivFieldRange
      letI : FiniteDimensional k E :=
        FiniteDimensional.of_injective e.symm.toLinearMap (by
          intro a b h
          exact e.symm.injective h)
      letI : IsGalois k E := IsGalois.of_algEquiv e
      simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        AlgEquiv.autCongr_apply]
      change ((i.equivFieldRange
          (i.equivFieldRange.symm
            ((AlgEquiv.restrictNormalHom i.fieldRange sigma)
              (i.equivFieldRange y))) : i.fieldRange) : M) = _
      rw [i.equivFieldRange.apply_symm_apply]
      exact AlgEquiv.restrictNormalHom_apply i.fieldRange sigma
        (i.equivFieldRange y)
    apply (algebraMap U M).injective
    calc
      algebraMap U M
          ((((towerAutHom (IsScalarTower.toAlgHom k U M)).comp
            ((IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup.subtype.comp
              relativeAutEquivForDescent.symm.toMonoidHom)) g) x) =
        g (algebraMap U M x) := by
          exact htower _ x
      _ = algebraMap U M
          ((compositumRestrictionHom
            (k := k) (L := L) (U := U) (M := M) g) x) := by
          exact ((MulSemiringAction.toAlgEquiv k M g).restrictNormal_commutes U x).symm
  · apply LinearMap.ext
    intro x
    rfl

/-- Ordinary compositum base-change vanishing implies vanishing of the corresponding Tate
restriction. -/
private theorem tateRestrict_eq_zero_of_toGroupForDescent
    {k L U M : Type} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k M] [IsGalois k M]
    (x : ↑(tateCohomology (galUnits k U) 2))
    (y : ↑(tateCohomology (galUnits k M) 2))
    (hy :
      ((TateCohomology.isoGroupCohomology 2).app (galUnits k M)).hom y =
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k U M))
          (towerUnitsHom (IsScalarTower.toAlgHom k U M)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnits k U)).hom x))
    (hzero :
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (compositumUnitsHom (k := k) (L := L) (U := U) (M := M)) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits k U)).hom x) = 0) :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    tateResH2 (galUnits k M) N y = 0 := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  letI : Fintype N := Fintype.ofFinite N
  let eH := relativeCohomologyIsoForDescent (k := k) (L := L) (M := M)
  apply (ConcreteCategory.bijective_of_isIso
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res N.subtype (galUnits k M))).hom).1
  rw [map_zero]
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res N.subtype (galUnits k M))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.res N.subtype (galUnits k M))).inv
        ((groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k M)
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnits k M)).hom y))) = 0
  rw [Iso.inv_hom_id_apply, hy]
  have hrestrict :
      groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k U M))
          (towerUnitsHom (IsScalarTower.toAlgHom k U M)) 2 ≫
          (groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k M) =
        groupCohomology.map
            (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
            (compositumUnitsHom (k := k) (L := L) (U := U) (M := M)) 2 ≫
          eH.inv := by
    apply (cancel_mono eH.hom).mp
    rw [Category.assoc, eH.inv_hom_id, Category.comp_id]
    exact relativeRestrictionTowerMapForDescent
      (k := k) (L := L) (U := U) (M := M)
  have heval := ConcreteCategory.congr_hom hrestrict
    (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom x)
  simp only [ConcreteCategory.comp_apply] at heval
  calc
    _ = (ConcreteCategory.hom eH.inv)
        (groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
          (compositumUnitsHom (k := k) (L := L) (U := U) (M := M)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnits k U)).hom x)) := heval
    _ = (ConcreteCategory.hom eH.inv) 0 :=
      congrArg (ConcreteCategory.hom eH.inv) hzero
    _ = 0 := map_zero (ConcreteCategory.hom eH.inv)

/-- The wrapper-to-group comparison and ordinary base-change vanishing give Tate
restriction-zero for the explicit unramified class. -/
private theorem sameDegreeExplicit_infU_restrict_eq_zero_of_toGroup
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    (((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHom iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits k U)).hom
            (explicitUnramifiedFundamentalClass_of_unramified hU))) →
      tateResH2 (galUnits k D.M) N
        (D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) = 0 := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
  let N := EL.fixingSubgroup
  letI : Fintype N := Fintype.ofFinite N
  dsimp only
  intro hy
  let P := sameDegreeCompositumLocalFieldPackage hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  have hzero :=
    sameDegree_explicitUnramifiedFundamentalClass_of_unramified_baseChange_eq_zero
      hU hdegree
  exact tateRestrict_eq_zero_of_toGroupForDescent
    (k := k) (L := L) (U := U) (M := D.M)
    (explicitUnramifiedFundamentalClass_of_unramified hU)
    (D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) hy hzero

/-- The wrapper-to-group comparison places the inflated explicit class in the image of the
other compositum leg. -/
private theorem sameDegreeExplicit_infU_mem_infL_range_of_toGroup
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    (((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHom iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits k U)).hom
            (explicitUnramifiedFundamentalClass_of_unramified hU))) →
      D.infU (explicitUnramifiedFundamentalClass_of_unramified hU) ∈ Set.range D.infL := by
  let D := sameDegreeUnramifiedCompositum hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  dsimp only
  intro hy
  have hres := sameDegreeExplicit_infU_restrict_eq_zero_of_toGroup
    hU hdegree hy
  rw [sameDegreeCompositum_infL_range_eq_ker_res hU hdegree]
  exact hres

/-- The characteristic-neutral explicit unramified fundamental class inflated to the same-degree
compositum restricts trivially to the subgroup fixing the general leg. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_of_unramified_infU_restrict_eq_zero
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    tateResH2 (galUnits k D.M) N
      (D.infU (explicitUnramifiedFundamentalClass_of_unramified hU)) = 0 := by
  apply sameDegreeExplicit_infU_restrict_eq_zero_of_toGroup hU hdegree
  exact sameDegreeUnramifiedCompositum_infU_toGroup hU hdegree
    (explicitUnramifiedFundamentalClass_of_unramified hU)

/-- The explicit unramified fundamental class inflated to the same-degree compositum
restricts trivially to the subgroup fixing the general leg. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_infU_restrict_eq_zero
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    tateResH2 (galUnits k D.M) N
      (D.infU (explicitUnramifiedFundamentalClass p hU)) = 0 := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (sameDegree_explicitUnramifiedFundamentalClass_of_unramified_infU_restrict_eq_zero
      hU hdegree)

/-- The characteristic-neutral explicit unramified fundamental class inflated from the
unramified leg lies in the image of inflation from the general leg. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_of_unramified_infU_mem_range_infL
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    D.infU (explicitUnramifiedFundamentalClass_of_unramified hU) ∈ Set.range D.infL := by
  apply sameDegreeExplicit_infU_mem_infL_range_of_toGroup hU hdegree
  exact sameDegreeUnramifiedCompositum_infU_toGroup hU hdegree
    (explicitUnramifiedFundamentalClass_of_unramified hU)

/-- The explicit unramified fundamental class inflated from the unramified leg lies in the
image of inflation from the general leg. -/
theorem sameDegree_explicitUnramifiedFundamentalClass_infU_mem_range_infL
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    D.infU (explicitUnramifiedFundamentalClass p hU) ∈ Set.range D.infL := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (sameDegree_explicitUnramifiedFundamentalClass_of_unramified_infU_mem_range_infL
      hU hdegree)


/-! ## The descent chain over an arbitrary integer coefficient ring

`tateCohomology` ties the coefficient ring, the Galois group and the unit module into a single
universe, so every statement above is restricted to a base field in `Type 0`.  The companions
below carry the same chain over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in
any universe.  Nothing integral changes: each declaration above is the `R := ℤ` instance of its
companion. -/

section OfCoeff

/-- Extension of units from one compositum leg to the total field, equivariant for restriction of
relative automorphisms to that leg, over an integer coefficient ring. -/
noncomputable def compositumUnitsHomOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U] :
    Rep.res (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (galUnitsOfCoeff R k U) ⟶ galUnitsOfCoeff R L M := by
  let fA : Additive Uˣ →+ Additive Mˣ :=
    MonoidHom.toAdditive (Units.map (algebraMap U M).toMonoidHom)
  let fL : (galUnitsOfCoeff R k U) →ₗ[R] (galUnitsOfCoeff R L M) := coeffAddLinearMap fA
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply (Additive.toMul (α := Mˣ)).injective
  apply Units.ext
  change algebraMap U M
      ((compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) g)
        ((Additive.toMul (α := Uˣ) x : Uˣ) : U)) =
    g (algebraMap U M ((Additive.toMul (α := Uˣ) x : Uˣ) : U))
  exact (MulSemiringAction.toAlgEquiv k M g).restrictNormal_commutes U _

/-- Applying target valuation to the base-changed carry multiplies the source valuation carry by
the ramification index of the general leg, over an integer coefficient ring. -/
theorem compositumCarry_val_pointwiseOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (σ τ : M ≃ₐ[L] M) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycleOfCoeff R p hU)
    groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
        (valOrdHomOfCoeff R L M) cM (σ, τ) =
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) •
        groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
          (valOrdHomOfCoeff R k U) (unramifiedCarryCocycleOfCoeff R p hU)
          (r σ, r τ) := by
  letI : ValuativeExtension U M :=
    finiteLocalTowerValuativeExtension (k := k) (L := U) (M := M)
  have hidx := ramificationIdx_um_eq_kl (hU := hU) (hM := hM)
  change ULift.up (Multiplicative.toAdd
      (ordHom M (Units.map (algebraMap U M).toMonoidHom
        (Additive.toMul (unramifiedCarryCocycleOfCoeff R p hU
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) σ,
           compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) τ)))))) =
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) •
      ULift.up (Multiplicative.toAdd
        (ordHom U (Additive.toMul (unramifiedCarryCocycleOfCoeff R p hU
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) σ,
           compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) τ)))))
  apply ULift.ext
  simp only [ULift.smul_down, smul_eq_mul]
  rw [← hidx]
  exact ordHom_map_eq_ramificationIdx _

/-- The identity coefficient map from a restricted trivial lifted-integer representation to the
literal trivial representation of the source group, over an integer coefficient ring. -/
private noncomputable def resTrivialIntHomOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {G H : Type u} [Group G] [Group H] (r : H →* G) :
    Rep.res r (Rep.trivial R G (ULift.{u} ℤ)) ⟶
      Rep.trivial R H (ULift.{u} ℤ) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro h
  rfl

/-- A scalar multiple of a trivial lifted-integer two-cocycle is a coboundary when the finite
group order divides the scalar, over an integer coefficient ring. -/
private theorem mem_coboundaries_of_pointwise_smul_of_card_dvdOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {G : Type u} [Group G] [Fintype G]
    (c d : groupCohomology.cocycles₂
      (Rep.trivial R G (ULift.{u} ℤ)))
    (e : ℤ)
    (hcard : (Fintype.card G : ℤ) ∣ e)
    (hd : ∀ s t : G, d (s, t) = e • c (s, t)) :
    ⇑d ∈ groupCohomology.coboundaries₂
      (Rep.trivial R G (ULift.{u} ℤ)) := by
  obtain ⟨q, hq⟩ := hcard
  rw [groupCohomology.coboundaries₂]
  refine ⟨fun g => q • ∑ x : G, c (g, x), ?_⟩
  funext st
  obtain ⟨s, t⟩ := st
  rw [groupCohomology.d₁₂_hom_apply]
  change q • (∑ x : G, c (t, x)) -
      q • (∑ x : G, c (s * t, x)) +
      q • (∑ x : G, c (s, x)) = d (s, t)
  rw [hd]
  have hc (x : G) :
      c (s * t, x) + c (s, t) =
        c (t, x) + c (s, t * x) := by
    simpa using
      (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 s t x
  have hsum :
      (∑ x : G, c (s * t, x)) +
          (Fintype.card G : ℕ) • c (s, t) =
        (∑ x : G, c (t, x)) + ∑ x : G, c (s, t * x) := by
    change (∑ x : G, c (s * t, x)) +
        Finset.univ.card • c (s, t) =
      (∑ x : G, c (t, x)) + ∑ x : G, c (s, t * x)
    rw [← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact hc x
  have hperm :
      (∑ x : G, c (s, t * x)) = ∑ x : G, c (s, x) := by
    exact Equiv.sum_comp (Equiv.mulLeft t) (fun x => c (s, x))
  have hprimitive :
      (Fintype.card G : ℤ) • c (s, t) =
        (∑ x : G, c (t, x)) -
          (∑ x : G, c (s * t, x)) +
          (∑ x : G, c (s, x)) := by
    rw [hperm] at hsum
    have hsum' :
        (∑ x : G, c (s * t, x)) +
            (Fintype.card G : ℤ) • c (s, t) =
          (∑ x : G, c (t, x)) + ∑ x : G, c (s, x) := by
      simpa using hsum
    calc
      (Fintype.card G : ℤ) • c (s, t) =
          ((∑ x : G, c (s * t, x)) +
            (Fintype.card G : ℤ) • c (s, t)) -
            (∑ x : G, c (s * t, x)) := by abel
      _ = ((∑ x : G, c (t, x)) + ∑ x : G, c (s, x)) -
            (∑ x : G, c (s * t, x)) := by rw [hsum']
      _ = _ := by abel
  calc
    q • (∑ x : G, c (t, x)) -
          q • (∑ x : G, c (s * t, x)) +
          q • (∑ x : G, c (s, x)) =
        q • ((∑ x : G, c (t, x)) -
          (∑ x : G, c (s * t, x)) +
          (∑ x : G, c (s, x))) := by
            simp only [smul_sub, smul_add]
    _ = q • ((Fintype.card G : ℤ) • c (s, t)) := by rw [← hprimitive]
    _ = e • c (s, t) := by
      rw [hq]
      simp only [smul_smul]
      rw [mul_comm q]

/-- The valuation of the base-changed carry cocycle is a coboundary whenever the target Galois
group order divides the ramification index, over an integer coefficient ring. -/
theorem compositumCarry_val_mem_coboundariesOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycleOfCoeff R p hU)
    let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHomOfCoeff R L M) cM
    ⇑d ∈ groupCohomology.coboundaries₂
      (Rep.trivial R (M ≃ₐ[L] M) (ULift.{u} ℤ)) := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycleOfCoeff R p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHomOfCoeff R L M) cM
  let c := groupCohomology.mapCocycles₂ r
    ((Rep.resFunctor r).map (valOrdHomOfCoeff R k U) ≫ resTrivialIntHomOfCoeff R r)
    (unramifiedCarryCocycleOfCoeff R p hU)
  apply mem_coboundaries_of_pointwise_smul_of_card_dvdOfCoeff R c d
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) hdiv
  intro s t
  have hp := compositumCarry_val_pointwiseOfCoeff R
    (p := p) hU hM s t
  change d (s, t) =
    (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ) • c (s, t)
  have hc :
      c (s, t) =
        groupCohomology.mapCocycles₂ (MonoidHom.id (U ≃ₐ[k] U))
          (valOrdHomOfCoeff R k U) (unramifiedCarryCocycleOfCoeff R p hU)
          (r s, r t) := by
    rfl
  rw [hc]
  simpa only [d, cM, r] using hp

/-- The ordinary cohomology class of the valuation of the base-changed carry is zero under the
same divisibility hypothesis, over an integer coefficient ring. -/
theorem compositumCarry_val_H2π_eq_zeroOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycleOfCoeff R p hU)
    let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHomOfCoeff R L M) cM
    groupCohomology.H2π _ d = 0 := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycleOfCoeff R p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHomOfCoeff R L M) cM
  apply (groupCohomology.H2π_eq_zero_iff d).2
  exact compositumCarry_val_mem_coboundariesOfCoeff R p hU hM hdiv

/-- The unit-valued base-changed carry class is zero when the target Galois-group order divides
the ramification index, over an integer coefficient ring. -/
theorem compositumCarry_H2π_eq_zeroOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    [IsGalois L M] [ValuativeExtension L M]
    (p : ℕ)
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdiv : (Fintype.card (M ≃ₐ[L] M) : ℤ) ∣
      (Ideal.ramificationIdx' 𝓂[k] 𝓂[L] : ℤ)) :
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
      (unramifiedCarryCocycleOfCoeff R p hU)
    groupCohomology.H2π _ cM = 0 := by
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := M)
  let cM := groupCohomology.mapCocycles₂ r
    (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M))
    (unramifiedCarryCocycleOfCoeff R p hU)
  let d := groupCohomology.mapCocycles₂ (MonoidHom.id (M ≃ₐ[L] M))
    (valOrdHomOfCoeff R L M) cM
  apply groupCohomology_valOrdHomOfCoeff_injective R hM
  rw [map_zero]
  have hnat := groupCohomology.H2π_comp_map_apply
    (f := MonoidHom.id (M ≃ₐ[L] M)) (φ := valOrdHomOfCoeff R L M) cM
  change groupCohomology.map (MonoidHom.id (M ≃ₐ[L] M))
      (valOrdHomOfCoeff R L M) 2 (groupCohomology.H2π _ cM) =
    groupCohomology.H2π _ d at hnat
  rw [hnat]
  exact compositumCarry_val_H2π_eq_zeroOfCoeff R p hU hM hdiv

/-- For the same-degree unramified compositum, the base-changed carry class is zero, over an
integer coefficient ring. -/
theorem sameDegreeCompositumCarry_H2π_eq_zeroOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
    let cM := groupCohomology.mapCocycles₂ r
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := D.M))
      (unramifiedCarryCocycleOfCoeff R 0 hU)
    groupCohomology.H2π _ cM = 0 := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  have hM : IsUnramifiedLocalExt L D.M :=
    sameDegreeUnramifiedCompositum_isUnramifiedOfCoeff R hU hdegree
  apply compositumCarry_H2π_eq_zeroOfCoeff R 0 hU hM
  refine ⟨1, ?_⟩
  have hcard : Fintype.card (D.M ≃ₐ[L] D.M) =
      Ideal.ramificationIdx' 𝓂[k] 𝓂[L] := by
    rw [← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank L D.M]
    exact sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdxOfCoeff
      R hU hdegree
  simpa using congrArg (fun n : ℕ => (n : ℤ)) hcard.symm

/-- The explicit unramified fundamental class over an integer coefficient ring becomes zero in
ordinary degree-two group cohomology after base change to the same-degree compositum. -/
theorem sameDegree_explicitUnramifiedFundamentalClassOfCoeff_baseChange_eq_zero
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
    let φ := compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := D.M)
    groupCohomology.map r φ 2
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) = 0 := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  let r := compositumRestrictionHom (k := k) (L := L) (U := U) (M := D.M)
  let φ := compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := D.M)
  rw [explicitUnramifiedFundamentalClassOfCoeff_of_unramified_toGroupCohomology R hU]
  change groupCohomology.map r φ 2
    (groupCohomology.H2π (galUnitsOfCoeff R k U)
      (unramifiedCarryCocycleOfCoeff R 0 hU)) = 0
  rw [groupCohomology.H2π_comp_map_apply]
  exact sameDegreeCompositumCarry_H2π_eq_zeroOfCoeff R hU hdegree

/-! ### Restriction zero and range membership over an integer coefficient ring -/

/-- Transport ordinary degree-two cohomology from the fixing subgroup to the relative Galois group
over `L`, over an integer coefficient ring. -/
private noncomputable def relativeCohomologyIsoForDescentOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L M : Type u} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    groupCohomology (Rep.res N.subtype (galUnitsOfCoeff R k M)) 2 ≅
      groupCohomology (galUnitsOfCoeff R L M) 2 := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
  let eA : (Rep.res N.subtype (galUnitsOfCoeff R k M)).V ≃ₗ[R]
      (galUnitsOfCoeff R L M).V :=
    LinearEquiv.refl R (Rep.res N.subtype (galUnitsOfCoeff R k M)).V
  have hequiv (g : N) :
      eA.toLinearMap.comp ((Rep.res N.subtype (galUnitsOfCoeff R k M)).ρ g) =
        ((galUnitsOfCoeff R L M).ρ (eG g)).comp eA.toLinearMap := by
    rfl
  exact groupCohomology.mapIso eG eA hequiv 2

/-- The identity coefficient morphism underlying relative cohomology transport, over an integer
coefficient ring. -/
private noncomputable def relativeUnitsHomForDescentOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L M : Type u} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
    Rep.res eG.symm.toMonoidHom (Rep.res N.subtype (galUnitsOfCoeff R k M)) ⟶
      galUnitsOfCoeff R L M := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
  let fL :
      (Rep.res eG.symm.toMonoidHom
        (Rep.res N.subtype (galUnitsOfCoeff R k M))).V →ₗ[R]
        (galUnitsOfCoeff R L M).V := LinearMap.id
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  rfl

/-- The forward relative cohomology isomorphism is the corresponding ordinary cohomology map, over
an integer coefficient ring. -/
private theorem relativeCohomologyIsoForDescentOfCoeff_hom
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L M : Type u} [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    let eG := relativeAutEquivForDescent (k := k) (L := L) (M := M)
    (relativeCohomologyIsoForDescentOfCoeff R (k := k) (L := L) (M := M)).hom =
      groupCohomology.map eG.symm.toMonoidHom
        (relativeUnitsHomForDescentOfCoeff R (k := k) (L := L) (M := M)) 2 := by
  dsimp only [relativeCohomologyIsoForDescentOfCoeff]
  rw [groupCohomology.mapIso_hom]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  rfl

/-- Restriction after the wrapper tower map agrees with the actual compositum base-change map
after relative cohomology transport, over an integer coefficient ring. -/
private theorem relativeRestrictionTowerMapForDescentOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U] :
    let iU := IsScalarTower.toAlgHom k U M
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    let eH := relativeCohomologyIsoForDescentOfCoeff R (k := k) (L := L) (M := M)
    groupCohomology.map (towerAutHom iU) (towerUnitsHomOfCoeff R iU) 2 ≫
        (groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k M) ≫
        eH.hom =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M)) 2 := by
  dsimp only
  rw [relativeCohomologyIsoForDescentOfCoeff_hom]
  change groupCohomology.map
      (towerAutHom (IsScalarTower.toAlgHom k U M))
      (towerUnitsHomOfCoeff R (IsScalarTower.toAlgHom k U M)) 2 ≫
      groupCohomology.map
        (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup.subtype
        (𝟙 _) 2 ≫
      groupCohomology.map
        (relativeAutEquivForDescent (k := k) (L := L) (M := M)).symm.toMonoidHom
        (relativeUnitsHomForDescentOfCoeff R (k := k) (L := L) (M := M)) 2 = _
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro g
    apply AlgEquiv.ext
    intro x
    have htower (sigma : M ≃ₐ[k] M) (y : U) :
        algebraMap U M
            (towerAutHom (IsScalarTower.toAlgHom k U M) sigma y) =
          sigma (algebraMap U M y) := by
      let i := IsScalarTower.toAlgHom k U M
      let E := i.fieldRange
      let e : U ≃ₐ[k] E := i.equivFieldRange
      letI : FiniteDimensional k E :=
        FiniteDimensional.of_injective e.symm.toLinearMap (by
          intro a b h
          exact e.symm.injective h)
      letI : IsGalois k E := IsGalois.of_algEquiv e
      simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        AlgEquiv.autCongr_apply]
      change ((i.equivFieldRange
          (i.equivFieldRange.symm
            ((AlgEquiv.restrictNormalHom i.fieldRange sigma)
              (i.equivFieldRange y))) : i.fieldRange) : M) = _
      rw [i.equivFieldRange.apply_symm_apply]
      exact AlgEquiv.restrictNormalHom_apply i.fieldRange sigma
        (i.equivFieldRange y)
    apply (algebraMap U M).injective
    calc
      algebraMap U M
          ((((towerAutHom (IsScalarTower.toAlgHom k U M)).comp
            ((IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup.subtype.comp
              relativeAutEquivForDescent.symm.toMonoidHom)) g) x) =
        g (algebraMap U M x) := by
          exact htower _ x
      _ = algebraMap U M
          ((compositumRestrictionHom
            (k := k) (L := L) (U := U) (M := M) g) x) := by
          exact ((MulSemiringAction.toAlgEquiv k M g).restrictNormal_commutes U x).symm
  · apply LinearMap.ext
    intro x
    rfl

/-- Ordinary compositum base-change vanishing implies vanishing of the corresponding Tate
restriction, over an integer coefficient ring. -/
private theorem tateRestrict_eq_zero_of_toGroupForDescentOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k M] [IsGalois k M]
    (x : ↑(tateCohomology (galUnitsOfCoeff R k U) 2))
    (y : ↑(tateCohomology (galUnitsOfCoeff R k M) 2))
    (hy :
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k M)).hom y =
        groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k U M))
          (towerUnitsHomOfCoeff R (IsScalarTower.toAlgHom k U M)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff R k U)).hom x))
    (hzero :
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M)) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U)).hom x) = 0) :
    let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    tateResH2 (galUnitsOfCoeff R k M) N y = 0 := by
  let N := (IsScalarTower.toAlgHom k L M).fieldRange.fixingSubgroup
  letI : Fintype N := Fintype.ofFinite N
  let eH := relativeCohomologyIsoForDescentOfCoeff R (k := k) (L := L) (M := M)
  apply (ConcreteCategory.bijective_of_isIso
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res N.subtype (galUnitsOfCoeff R k M))).hom).1
  rw [map_zero]
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res N.subtype (galUnitsOfCoeff R k M))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.res N.subtype (galUnitsOfCoeff R k M))).inv
        ((groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k M)
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff R k M)).hom y))) = 0
  rw [Iso.inv_hom_id_apply, hy]
  have hrestrict :
      groupCohomology.map
          (towerAutHom (IsScalarTower.toAlgHom k U M))
          (towerUnitsHomOfCoeff R (IsScalarTower.toAlgHom k U M)) 2 ≫
          (groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k M) =
        groupCohomology.map
            (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
            (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M)) 2 ≫
          eH.inv := by
    apply (cancel_mono eH.hom).mp
    rw [Category.assoc, eH.inv_hom_id, Category.comp_id]
    exact relativeRestrictionTowerMapForDescentOfCoeff R
      (k := k) (L := L) (U := U) (M := M)
  have heval := ConcreteCategory.congr_hom hrestrict
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom x)
  simp only [ConcreteCategory.comp_apply] at heval
  calc
    _ = (ConcreteCategory.hom eH.inv)
        (groupCohomology.map
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
          (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := M)) 2
          (((TateCohomology.isoGroupCohomology 2).app
            (galUnitsOfCoeff R k U)).hom x)) := heval
    _ = (ConcreteCategory.hom eH.inv) 0 :=
      congrArg (ConcreteCategory.hom eH.inv) hzero
    _ = 0 := map_zero (ConcreteCategory.hom eH.inv)

/-- The wrapper-to-group comparison and ordinary base-change vanishing give Tate restriction-zero
for the explicit unramified class, over an integer coefficient ring. -/
private theorem sameDegreeExplicit_infU_restrict_eq_zero_of_toGroupOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHomOfCoeff R iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U)).hom
            (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU))) →
      tateResH2 (galUnitsOfCoeff R k D.M) N
        (D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) = 0 := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
  let N := EL.fixingSubgroup
  letI : Fintype N := Fintype.ofFinite N
  dsimp only
  intro hy
  let P := sameDegreeCompositumLocalFieldPackageOfCoeff R hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  have hzero :=
    sameDegree_explicitUnramifiedFundamentalClassOfCoeff_baseChange_eq_zero R hU hdegree
  exact tateRestrict_eq_zero_of_toGroupForDescentOfCoeff R
    (k := k) (L := L) (U := U) (M := D.M)
    (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)
    (D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) hy hzero

/-- The wrapper-to-group comparison places the inflated explicit class in the image of the other
compositum leg, over an integer coefficient ring. -/
private theorem sameDegreeExplicit_infU_mem_infL_range_of_toGroupOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHomOfCoeff R iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U)).hom
            (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU))) →
      D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) ∈
        Set.range D.infL := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  dsimp only
  intro hy
  have hres := sameDegreeExplicit_infU_restrict_eq_zero_of_toGroupOfCoeff R
    hU hdegree hy
  rw [sameDegreeCompositum_infL_range_eq_ker_resOfCoeff R hU hdegree]
  exact hres

/-- **The explicit unramified fundamental class over an integer coefficient ring, inflated to the
same-degree compositum, restricts trivially to the subgroup fixing the general leg.** -/
theorem sameDegree_explicitUnramifiedFundamentalClassOfCoeff_infU_restrict_eq_zero
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    tateResH2 (galUnitsOfCoeff R k D.M) N
      (D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)) = 0 := by
  apply sameDegreeExplicit_infU_restrict_eq_zero_of_toGroupOfCoeff R hU hdegree
  exact sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff R hU hdegree
    (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)

/-- **The explicit unramified fundamental class over an integer coefficient ring, inflated from
the unramified leg, lies in the image of inflation from the general leg.** -/
theorem sameDegree_explicitUnramifiedFundamentalClassOfCoeff_infU_mem_range_infL
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : FiniteDimensional U D.M := D.finiteDimensionalUM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    D.infU (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) ∈
      Set.range D.infL := by
  apply sameDegreeExplicit_infU_mem_infL_range_of_toGroupOfCoeff R hU hdegree
  exact sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff R hU hdegree
    (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU)

end OfCoeff

end LocalFieldBasics
