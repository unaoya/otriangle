import Otriangle.LFB.GaloisAction.LocalArtinMap

/-!
# Dense range of the local Artin map

Finite Artin maps are surjective because they factor through the norm quotient equivalence.
Their compatible cone therefore meets every basic open subset of the profinite inverse limit:
finitely many coordinates can be dominated by one finite abelian compositum layer.  Transporting
this density through the chosen limit comparison and the absolute abelianization equivalence gives
dense range for the directly constructed local Artin map.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- A finite-layer Artin homomorphism is surjective. -/
theorem finiteArtinHom_surjective
    {K E : Type} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Function.Surjective (finiteArtinHom (K := K) (E := E) p) := by
  intro σ
  let e := finiteArtinQuotientAddEquiv (K := K) (E := E) p
  obtain ⟨q, hq⟩ := e.surjective (Additive.ofMul σ)
  obtain ⟨x, hx⟩ :=
    QuotientGroup.mk'_surjective (fieldNormUnits (k := K) (L := E)).range q.toMul
  refine ⟨x, ?_⟩
  rw [finiteArtinHom_apply]
  change (e (Additive.ofMul
    ((QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range) x))).toMul = σ
  rw [hx]
  exact congrArg Additive.toMul hq

/-- The canonical finite Artin component at every finite abelian intermediate layer is
surjective. -/
theorem finiteLayerArtinHom_surjective
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Function.Surjective (finiteLayerArtinHom (k := k) p E) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  change Function.Surjective (finiteArtinHom (K := k) (E := E.1) p)
  exact finiteArtinHom_surjective (K := k) (E := E.1) p

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The coordinatewise finite Artin cone has dense range in the explicit profinite limit. -/
theorem finiteArtinConeRaw_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (finiteArtinConeRaw (k := k) p) := by
  classical
  let I := FiniteAbelianIntermediateField k (AlgebraicClosure k)
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  have upper (s : Finset I) : ∃ M : I, ∀ E ∈ s, E.1 ≤ M.1 := by
    induction s using Finset.induction_on with
    | empty =>
        let M₀ : FiniteGaloisIntermediateField k (AlgebraicClosure k) := ⊥
        have hM₀ : IsAbelianGalois k M₀.1 := by
          change IsAbelianGalois k (⊥ : IntermediateField k (AlgebraicClosure k))
          infer_instance
        let M : I := ⟨M₀, hM₀⟩
        exact ⟨M, by simp⟩
    | insert E s hEs ih =>
        obtain ⟨M, hM⟩ := ih
        let N := (finiteAbelian_sup E M).1
        refine ⟨N, ?_⟩
        intro F hF
        rw [Finset.mem_insert] at hF
        rcases hF with hF | hF
        · subst F
          exact (finiteAbelian_sup E M).2.1
        · exact (hM F hF).trans (finiteAbelian_sup E M).2.2.1
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  simp_rw [← hsv, Set.mem_preimage] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let J' : Finset I := J.image unop
  obtain ⟨M, hM⟩ := upper J'
  obtain ⟨origin, horigin⟩ :=
    finiteLayerArtinHom_surjective (k := k) p M (spc (op M))
  use finiteArtinConeRaw (k := k) p origin
  refine ⟨?_, origin, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a ha
  have haJ' : a.unop ∈ J' := by
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  let π : (op M : Iᵒᵖ) ⟶ a := (homOfLE (hM a.unop haJ')).op
  have hcoordM :
      (finiteArtinConeRaw (k := k) p origin).val (op M) = spc (op M) := by
    change (finiteLayerArtinHom (k := k) p M) origin = spc (op M)
    exact horigin
  rw [← (finiteArtinConeRaw (k := k) p origin).property π]
  rw [hcoordM]
  exact Set.mem_of_eq_of_mem (hspc π) (hJ1 a ha).2

/-- The finite Artin cone lift has dense range in the chosen categorical limit. -/
theorem finiteArtinConeLift_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (finiteArtinConeLift (k := k) p) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  have hcomparison : Function.Surjective comparison.inv :=
    (ConcreteCategory.bijective_of_isIso comparison.inv).2
  have hdense := hcomparison.denseRange.comp
    (finiteArtinConeRaw_denseRange (k := k) p)
    comparison.inv.hom.continuous_toFun
  change DenseRange
    (comparison.inv.hom.comp (finiteArtinConeRaw (k := k) p))
  exact hdense

/-- The directly constructed local Artin map has dense range in the topological
abelianization of the absolute Galois group. -/
theorem localArtinMap_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (localArtinMap (k := k) p) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let e := absoluteAbelianizationIsoLimit (k := k)
  have he : DenseRange e.symm := e.symm.surjective.denseRange
  have hdense := he.comp
    (finiteArtinConeLift_denseRange (k := k) p)
    e.symm.continuous
  have hmap : localArtinMap (k := k) p =
      ((e.symm : ContinuousMonoidHom _ _).comp
        (finiteArtinConeLift (k := k) p)) := rfl
  rw [hmap]
  exact hdense

/-! ## Density over an arbitrary integer coefficient ring

The statements above pin the base field to `Type 0` through the finite Artin homomorphisms.  The
companions below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for a
base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **A finite-layer Artin homomorphism over an arbitrary integer coefficient ring is
surjective.**  This is `finiteArtinHom_surjective` for a base field in any universe. -/
theorem finiteArtinHomOfCoeff_surjective
    {K E : Type u} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Function.Surjective (finiteArtinHomOfCoeff R (K := K) (E := E) p) := by
  intro σ
  let e := finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
  obtain ⟨q, hq⟩ := e.surjective (Additive.ofMul σ)
  obtain ⟨x, hx⟩ :=
    QuotientGroup.mk'_surjective (fieldNormUnits (k := K) (L := E)).range q.toMul
  refine ⟨x, ?_⟩
  rw [finiteArtinHomOfCoeff_apply]
  change (e (Additive.ofMul
    ((QuotientGroup.mk' (fieldNormUnits (k := K) (L := E)).range) x))).toMul = σ
  rw [hx]
  exact congrArg Additive.toMul hq

/-- **The canonical finite Artin component over an arbitrary integer coefficient ring at every
finite abelian intermediate layer is surjective.**  This is `finiteLayerArtinHom_surjective` for a
base field in any universe. -/
theorem finiteLayerArtinHomOfCoeff_surjective
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Function.Surjective (finiteLayerArtinHomOfCoeff R (k := k) p E) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  change Function.Surjective (finiteArtinHomOfCoeff R (K := k) (E := E.1) p)
  exact finiteArtinHomOfCoeff_surjective R (K := k) (E := E.1) p

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The coordinatewise finite Artin cone over an arbitrary integer coefficient ring has dense
range in the explicit profinite limit. -/
theorem finiteArtinConeRawOfCoeff_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (finiteArtinConeRawOfCoeff R (k := k) p) := by
  classical
  let I := FiniteAbelianIntermediateField k (AlgebraicClosure k)
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  have upper (s : Finset I) : ∃ M : I, ∀ E ∈ s, E.1 ≤ M.1 := by
    induction s using Finset.induction_on with
    | empty =>
        let M₀ : FiniteGaloisIntermediateField k (AlgebraicClosure k) := ⊥
        have hM₀ : IsAbelianGalois k M₀.1 := by
          change IsAbelianGalois k (⊥ : IntermediateField k (AlgebraicClosure k))
          infer_instance
        let M : I := ⟨M₀, hM₀⟩
        exact ⟨M, by simp⟩
    | insert E s hEs ih =>
        obtain ⟨M, hM⟩ := ih
        let N := (finiteAbelian_sup E M).1
        refine ⟨N, ?_⟩
        intro F hF
        rw [Finset.mem_insert] at hF
        rcases hF with hF | hF
        · subst F
          exact (finiteAbelian_sup E M).2.1
        · exact (hM F hF).trans (finiteAbelian_sup E M).2.2.1
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  simp_rw [← hsv, Set.mem_preimage] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let J' : Finset I := J.image unop
  obtain ⟨M, hM⟩ := upper J'
  obtain ⟨origin, horigin⟩ :=
    finiteLayerArtinHomOfCoeff_surjective R (k := k) p M (spc (op M))
  use finiteArtinConeRawOfCoeff R (k := k) p origin
  refine ⟨?_, origin, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a ha
  have haJ' : a.unop ∈ J' := by
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  let π : (op M : Iᵒᵖ) ⟶ a := (homOfLE (hM a.unop haJ')).op
  have hcoordM :
      (finiteArtinConeRawOfCoeff R (k := k) p origin).val (op M) =
        spc (op M) := by
    change (finiteLayerArtinHomOfCoeff R (k := k) p M) origin = spc (op M)
    exact horigin
  rw [← (finiteArtinConeRawOfCoeff R (k := k) p origin).property π]
  rw [hcoordM]
  exact Set.mem_of_eq_of_mem (hspc π) (hJ1 a ha).2

/-- The finite Artin cone lift over an arbitrary integer coefficient ring has dense range in the
chosen categorical limit. -/
theorem finiteArtinConeLiftOfCoeff_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (finiteArtinConeLiftOfCoeff R (k := k) p) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  have hcomparison : Function.Surjective comparison.inv :=
    (ConcreteCategory.bijective_of_isIso comparison.inv).2
  have hdense := hcomparison.denseRange.comp
    (finiteArtinConeRawOfCoeff_denseRange R (k := k) p)
    comparison.inv.hom.continuous_toFun
  change DenseRange
    (comparison.inv.hom.comp (finiteArtinConeRawOfCoeff R (k := k) p))
  exact hdense

/-- **The local Artin map over an arbitrary integer coefficient ring has dense range in the
topological abelianization of the absolute Galois group.**  This is `localArtinMap_denseRange` for
a base field in any universe. -/
theorem localArtinMapOfCoeff_denseRange
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (localArtinMapOfCoeff R (k := k) p) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let e := absoluteAbelianizationIsoLimit (k := k)
  have he : DenseRange e.symm := e.symm.surjective.denseRange
  have hdense := he.comp
    (finiteArtinConeLiftOfCoeff_denseRange R (k := k) p)
    e.symm.continuous
  have hmap : localArtinMapOfCoeff R (k := k) p =
      ((e.symm : ContinuousMonoidHom _ _).comp
        (finiteArtinConeLiftOfCoeff R (k := k) p)) := rfl
  rw [hmap]
  exact hdense

end OfCoeff

end LocalFieldBasics
