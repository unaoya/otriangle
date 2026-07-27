import Otriangle.LFB.Auxiliary.AbelianGaloisAux
import Otriangle.LFB.Auxiliary.TopologicalAbelianization
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-!
# The maximal abelian extension inside an algebraic closure

The maximal abelian extension of a field is realized as the fixed field of the topological closure
of the commutator subgroup of its absolute Galois group.  The canonical restrictions to finite
abelian Galois layers assemble to a continuous map from the topological abelianization to their
inverse limit.

## Main definition

* `LocalFieldBasics.maximalAbelianExtension`: the fixed field of the closed commutator subgroup.
* `LocalFieldBasics.absoluteAbelianizationToLimit`: the continuous comparison map to the inverse
  limit of finite abelian Galois groups.

## Main result

* `LocalFieldBasics.residueAbsoluteGalois_isAbelian`: the absolute Galois group of the residue
  field of a non-archimedean local field is commutative.
-/

noncomputable section

open scoped ValuativeRel
open CategoryTheory Opposite
open CategoryTheory.Limits

namespace LocalFieldBasics

universe u

variable {k : Type u} [Field k]

/-- The maximal abelian extension of `k` inside `AlgebraicClosure k`, defined as the fixed field of
the topological closure of the commutator subgroup of the absolute Galois group. -/
noncomputable def maximalAbelianExtension :
    IntermediateField k (AlgebraicClosure k) := by
  let H := commutator (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
  have _hclosed : IsClosed (H.topologicalClosure :
      Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
    Subgroup.isClosed_topologicalClosure H
  exact IntermediateField.fixedField H.topologicalClosure

/-- The topological abelianization of the absolute Galois group is continuously multiplicatively
equivalent to the Galois group of the maximal abelian extension. -/
noncomputable def absoluteAbelianizationEquivGalMaxAbelian [CharZero k] :
    TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      (maximalAbelianExtension (k := k) ≃ₐ[k] maximalAbelianExtension (k := k)) := by
  letI : IsGalois k (AlgebraicClosure k) := IsAlgClosure.isGalois k (AlgebraicClosure k)
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let H : ClosedSubgroup G :=
    ⟨(commutator G).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  have hE : IntermediateField.fixedField H.1 = maximalAbelianExtension (k := k) := by
    rfl
  rw [← hE]
  change TopologicalAbelianization G ≃ₜ*
    (IntermediateField.fixedField H.1 ≃ₐ[k] IntermediateField.fixedField H.1)
  let e := InfiniteGalois.normalAutEquivQuotient (k := k) (K := AlgebraicClosure k) H
  have he : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    exact InfiniteGalois.restrictNormalHom_continuous
      (k := k) (K := AlgebraicClosure k) (IntermediateField.fixedField H.1)
  let homeo := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  exact ContinuousMulEquiv.mk' homeo e.map_mul

/-- The continuous comparison from the topological abelianization of the absolute Galois group to
the inverse limit of finite abelian Galois groups.  The restriction maps form a compatible
continuous cone into the explicit profinite-group limit; the universal property of the
topological abelianization supplies the lift, which is then transported to the chosen categorical
limit. -/
noncomputable def absoluteAbelianizationToLimit :
    ContinuousMonoidHom
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) := by
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  letI : CommGroup ↥(ProfiniteGrp.limit D) := by
    let group : Group ↥(ProfiniteGrp.limit D) := inferInstance
    exact
      { group with
        mul_comm := by
          intro x y
          apply Subtype.ext
          funext E
          exact E.unop.2.is_comm.comm _ _ }
  let raw : ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ↥(ProfiniteGrp.limit D) :=
    { toFun := fun σ =>
        { val := fun E => σ.restrictNormalHom E.unop.1
          property := fun {E₁ E₂} π => by
            dsimp [D, finiteAbelianGalFunctor]
            algebraize [Subsemiring.inclusion π.1.le]
            have : IsScalarTower k E₂.unop.1 E₁.unop.1 :=
              IsScalarTower.of_algebraMap_eq (congrFun rfl)
            have : IsScalarTower E₂.unop.1 E₁.unop.1 (AlgebraicClosure k) :=
              IsScalarTower.of_algebraMap_eq (congrFun rfl)
            apply (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply
              E₂.unop.1 E₁.unop.1 σ).symm }
      map_one' := by
        apply Subtype.ext
        funext E
        exact map_one (AlgEquiv.restrictNormalHom E.unop.1)
      map_mul' := by
        intro σ τ
        apply Subtype.ext
        funext E
        exact map_mul (AlgEquiv.restrictNormalHom E.unop.1) σ τ
      continuous_toFun := by
        apply continuous_induced_rng.mpr (continuous_pi _)
        intro E
        convert! InfiniteGalois.restrictNormalHom_continuous
          (k := k) (K := AlgebraicClosure k) E.unop.1
        exact (DiscreteTopology.eq_bot (α := E.unop.1 ≃ₐ[k] E.unop.1)).symm }
  let lifted : ContinuousMonoidHom
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      ↥(ProfiniteGrp.limit D) :=
    (topologicalAbelianizationLift raw).1
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  exact comparison.inv.hom.comp lifted

/-- Projecting the absolute-abelianization comparison at a canonical quotient representative
recovers ordinary Galois restriction to the chosen finite abelian layer. -/
theorem absoluteAbelianizationToLimit_proj_mk
    {k : Type u} [Field k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k)
          (topologicalAbelianizationMk σ)) =
      AlgEquiv.restrictNormalHom E.1 σ := by
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  have lift_mk {B : Type u} [CommGroup B] [TopologicalSpace B]
      [IsTopologicalGroup B] [T2Space B]
      (f : ContinuousMonoidHom G B) (g : G) :
      (topologicalAbelianizationLift f).1
          (topologicalAbelianizationMk g) = f g := by
    exact congrArg (fun q : ContinuousMonoidHom G B => q g)
      (topologicalAbelianizationLift f).2
  simp [absoluteAbelianizationToLimit, lift_mk]
  change (((limit.isoLimitCone explicitLimit).inv ≫
    limit.π D (Opposite.op E)).hom) _ = _
  rw [limit.isoLimitCone_inv_π]
  rfl

/-- The comparison from the topological abelianization to the inverse limit of finite abelian
Galois groups is injective. -/
theorem absoluteAbelianizationToLimit_injective [CharZero k] :
    Function.Injective (absoluteAbelianizationToLimit (k := k)) := by
  letI : IsGalois k (AlgebraicClosure k) := IsAlgClosure.isGalois k (AlgebraicClosure k)
  let A := maximalAbelianExtension (k := k)
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let H : ClosedSubgroup G :=
    ⟨(commutator G).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  letI : IsGalois k A := by
    apply (InfiniteGalois.normal_iff_isGalois A).mp
    have hfix : A.fixingSubgroup = H.1 := by
      dsimp [A, H, maximalAbelianExtension]
      exact InfiniteGalois.fixingSubgroup_fixedField
        ⟨_, Subgroup.isClosed_topologicalClosure _⟩
    rw [hfix]
    infer_instance
  let eA := absoluteAbelianizationEquivGalMaxAbelian (k := k)
  letI : IsAbelianGalois k A :=
    { is_comm.comm := by
        intro σ τ
        obtain ⟨x, rfl⟩ := eA.surjective σ
        obtain ⟨y, rfl⟩ := eA.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }
  intro x y hxy
  revert hxy
  refine Quotient.inductionOn' x ?_
  intro σ
  refine Quotient.inductionOn' y ?_
  intro τ hxy
  have hrestrictA : σ.restrictNormalHom A = τ.restrictNormalHom A := by
    apply AlgEquiv.ext
    intro z
    let E₀ := FiniteGaloisIntermediateField.adjoin k ({z.1} : Set (AlgebraicClosure k))
    have hE₀A : E₀.1 ≤ A := by
      change IntermediateField.normalClosure k
        (IntermediateField.adjoin k ({z.1} : Set (AlgebraicClosure k)))
          (AlgebraicClosure k) ≤ A
      rw [IntermediateField.normalClosure_le_iff_of_normal]
      apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst w
      exact z.2
    have hAb : IsAbelianGalois k E₀.1 :=
      IsAbelianGalois.of_algHom (IntermediateField.inclusion hE₀A)
    let E : FiniteAbelianIntermediateField k (AlgebraicClosure k) := ⟨E₀, hAb⟩
    let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
      forget₂ FiniteGrp ProfiniteGrp
    let explicitLimit : LimitCone D :=
      ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
    let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
      limit.isoLimitCone explicitLimit
    have hcoord := congrArg
      (fun w => ((comparison.hom.hom w : ProfiniteGrp.limit D).1 (Opposite.op E))) hxy
    have lift_mk {B : Type u} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
        [T2Space B] (f : ContinuousMonoidHom G B) (g : G) :
        (topologicalAbelianizationLift f).1
            (Quotient.mk'' g : TopologicalAbelianization G) = f g := by
      exact congrArg (fun q : ContinuousMonoidHom G B => q g)
        (topologicalAbelianizationLift f).2
    have hrestrict : σ.restrictNormalHom E.1 = τ.restrictNormalHom E.1 := by
      simp [absoluteAbelianizationToLimit, D, explicitLimit, comparison, E, lift_mk] at hcoord
      change σ.restrictNormalHom E.1 = τ.restrictNormalHom E.1 at hcoord
      exact hcoord
    have hzE₀ : z.1 ∈ E₀.1 :=
      FiniteGaloisIntermediateField.subset_adjoin k
        ({z.1} : Set (AlgebraicClosure k)) (Set.mem_singleton z.1)
    have hz := DFunLike.congr_fun hrestrict ⟨z.1, hzE₀⟩
    have hz' := congrArg Subtype.val hz
    simp only [AlgEquiv.restrictNormalHom_apply] at hz'
    apply Subtype.ext
    simpa only [AlgEquiv.restrictNormalHom_apply] using hz'
  apply QuotientGroup.eq_iff_div_mem.mpr
  have hfix : A.fixingSubgroup = H.1 := by
    dsimp [A, H, maximalAbelianExtension]
    exact InfiniteGalois.fixingSubgroup_fixedField
      ⟨_, Subgroup.isClosed_topologicalClosure _⟩
  have hmem : σ / τ ∈ A.fixingSubgroup := by
    rw [← A.restrictNormalHom_ker]
    rw [MonoidHom.mem_ker, map_div, hrestrictA]
    change (AlgEquiv.restrictNormalHom A τ) *
      (AlgEquiv.restrictNormalHom A τ)⁻¹ = 1
    exact mul_inv_cancel _
  rw [hfix] at hmem
  exact hmem

/-- The comparison from the topological abelianization to the inverse limit of finite abelian
Galois groups is surjective. -/
theorem absoluteAbelianizationToLimit_surjective [CharZero k] :
    Function.Surjective (absoluteAbelianizationToLimit (k := k)) := by
  letI : IsGalois k (AlgebraicClosure k) := IsAlgClosure.isGalois k (AlgebraicClosure k)
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let I := FiniteAbelianIntermediateField k (AlgebraicClosure k)
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  let coord (E : I) (x : TopologicalAbelianization G) :=
    (comparison.hom.hom (absoluteAbelianizationToLimit (k := k) x) :
      ProfiniteGrp.limit D).1 (Opposite.op E)
  have lift_mk {B : Type u} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
      [T2Space B] (f : ContinuousMonoidHom G B) (g : G) :
      (topologicalAbelianizationLift f).1
          (Quotient.mk'' g : TopologicalAbelianization G) = f g := by
    exact congrArg (fun q : ContinuousMonoidHom G B => q g)
      (topologicalAbelianizationLift f).2
  have coord_mk (E : I) (σ : G) :
      coord E (Quotient.mk'' σ) = σ.restrictNormalHom E.1 := by
    simp [coord, absoluteAbelianizationToLimit, D, explicitLimit, comparison, lift_mk]
    rfl
  have coord_surjective (E : I) : Function.Surjective (coord E) := by
    intro ρ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective
      (F := k) (K₁ := E.1) (E := AlgebraicClosure k) ρ
    exact ⟨Quotient.mk'' σ, (coord_mk E σ).trans hσ⟩
  have coord_continuous (E : I) : Continuous (coord E) := by
    dsimp only [coord]
    exact (continuous_apply (Opposite.op E)).comp
      (continuous_subtype_val.comp
        (comparison.hom.hom.continuous_toFun.comp
          (absoluteAbelianizationToLimit (k := k)).continuous_toFun))
  have upper (s : Finset I) : ∃ M : I, ∀ E ∈ s, E.1 ≤ M.1 := by
    classical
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
  intro y
  let y' : ProfiniteGrp.limit D := comparison.hom.hom y
  let S (E : I) : Set (TopologicalAbelianization G) :=
    {x | coord E x = y'.1 (Opposite.op E)}
  have hclosed (E : I) : IsClosed (S E) := by
    exact isClosed_eq (coord_continuous E) continuous_const
  have hfip (s : Finset I) : (⋂ E ∈ s, S E).Nonempty := by
    obtain ⟨M, hM⟩ := upper s
    obtain ⟨x, hxM⟩ := coord_surjective M (y'.1 (Opposite.op M))
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro E hEs
    change coord E x = y'.1 (Opposite.op E)
    let x' : ProfiniteGrp.limit D :=
      comparison.hom.hom (absoluteAbelianizationToLimit (k := k) x)
    let π : (Opposite.op M : Iᵒᵖ) ⟶ Opposite.op E :=
      (homOfLE (hM E hEs)).op
    calc
      x'.1 (Opposite.op E) = (D.map π) (x'.1 (Opposite.op M)) := (x'.2 π).symm
      _ = (D.map π) (y'.1 (Opposite.op M)) := congrArg (D.map π) hxM
      _ = y'.1 (Opposite.op E) := y'.2 π
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨x, ?_⟩
  have hcomp_injective : Function.Injective comparison.hom.hom := by
    intro a b hab
    have := congrArg comparison.inv.hom hab
    simpa using this
  apply hcomp_injective
  apply Subtype.ext
  funext E
  have hxE : x ∈ S E.unop := Set.mem_iInter.mp hx E.unop
  exact hxE

/-- The topological abelianization of the absolute Galois group is continuously multiplicatively
equivalent to the inverse limit of its finite abelian Galois quotients. -/
noncomputable def absoluteAbelianizationIsoLimit [CharZero k] :
    TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        CategoryTheory.forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) := by
  letI : IsGalois k (AlgebraicClosure k) := IsAlgClosure.isGalois k (AlgebraicClosure k)
  let f := absoluteAbelianizationToLimit (k := k)
  let e : TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃*
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        CategoryTheory.forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) :=
    MulEquiv.ofBijective f ⟨absoluteAbelianizationToLimit_injective (k := k),
      absoluteAbelianizationToLimit_surjective (k := k)⟩
  have he : Continuous e := f.continuous_toFun
  let homeo := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  exact ContinuousMulEquiv.mk' homeo e.map_mul

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- The absolute Galois group of the finite residue field of a non-archimedean local field is
commutative.  Each finite Galois intermediate layer has cyclic automorphism group, and
commutativity passes to the profinite inverse limit.

Proved by combining:
- finiteness of `𝓀[k]` for a non-archimedean local field.
- `PerfectField.ofFinite` and normality of an algebraic closure, giving the required Galois
  structure on `AlgebraicClosure 𝓀[k]`.
- `FiniteField.instIsCyclicAlgEquivOfFinite` and `IsCyclic.isMulCommutative` on finite layers.
- `isMulCommutative_of_forall_finite_quotient` for passage to the inverse limit. -/
theorem residueAbsoluteGalois_isAbelian :
    IsMulCommutative
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : IsGalois 𝓀[k] (AlgebraicClosure 𝓀[k]) :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := IsAlgClosure.normal _ _ }
  apply isMulCommutative_of_forall_finite_quotient
  intro K
  let b := Module.Free.chooseBasis 𝓀[k] K
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] K) :=
    Module.Finite.finite_basis b
  letI : Finite K := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  exact IsCyclic.isMulCommutative

end LocalFieldBasics
