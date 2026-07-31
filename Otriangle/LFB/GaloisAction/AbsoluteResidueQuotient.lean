import Otriangle.LFB.GaloisAction.AbsoluteResidueFrobenius
import Otriangle.LFB.GaloisAction.AbsoluteResidueKernel
import Otriangle.LFB.GaloisAction.FrobeniusLift
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The unramified quotient of the absolute Galois group

Arithmetic Frobenius topologically generates the absolute Galois group of the finite residue
field.  Its powers lie in the image of the absolute residue map, while that image is closed by
compactness.  This proves surjectivity and identifies the quotient by landed inertia with the
absolute residue Galois group, both algebraically and topologically.

## Main results

* `LocalFieldBasics.absoluteResidueGalHom_surjective`: the absolute residue map is onto.
* `LocalFieldBasics.absoluteUnramifiedQuotientMulEquiv`: the algebraic unramified quotient.
* `LocalFieldBasics.absoluteUnramifiedQuotientContinuousMulEquiv`: the topological unramified
  quotient.
-/

open ValuativeRel Filter Topology
open scoped ValuativeRel Pointwise Topology

noncomputable section

namespace LocalFieldBasics

universe u

/-- The powers of arithmetic Frobenius are dense in the absolute Galois group of a finite
field. -/
private theorem denseRange_frobeniusAlgEquivOfAlgebraic_pow
    {κ : Type u} [Field κ] [Fintype κ] :
    DenseRange fun n : ℕ =>
      (FiniteField.frobeniusAlgEquivOfAlgebraic κ
        (AlgebraicClosure κ)) ^ n := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro σ
  rw [mem_closure_iff]
  intro U hU hσU
  have hnhds : σ⁻¹ • U ∈ 𝓝 (1 : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) := by
    apply (hU.leftCoset σ⁻¹).mem_nhds
    rw [mem_leftCoset_iff]
    simpa using hσU
  obtain ⟨E, hE⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
      (k := κ) (K := AlgebraicClosure κ) (σ⁻¹ • U)).mp hnhds
  letI : Algebra κ E := E.algebra'
  let b := Module.Free.chooseBasis κ E
  letI : Finite (Module.Free.ChooseBasisIndex κ E) :=
    Module.Finite.finite_basis b
  letI : Finite E :=
    Finite.of_surjective b.repr.symm b.repr.symm.surjective
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ)
  have hΦE :
      (AlgEquiv.restrictNormalHom E) Φ =
        FiniteField.frobeniusAlgEquivOfAlgebraic κ E := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    rfl
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ E).2
      ((AlgEquiv.restrictNormalHom E) σ)
  have hi' :
      FiniteField.frobeniusAlgEquivOfAlgebraic κ E ^ i.1 =
        (AlgEquiv.restrictNormalHom E) σ := by
    simpa using hi
  have hfix : σ⁻¹ * Φ ^ i.1 ∈ E.fixingSubgroup := by
    rw [FiniteGaloisIntermediateField.mem_fixingSubgroup_iff]
    rw [map_mul, map_inv, map_pow, hΦE, hi']
    simp
  have hpowU : Φ ^ i.1 ∈ U := by
    have := hE hfix
    rw [mem_leftCoset_iff] at this
    simpa using this
  refine ⟨Φ ^ i.1, hpowU, ?_⟩
  exact ⟨i.1, rfl⟩

/-- The absolute residue Galois map is onto. -/
theorem absoluteResidueGalHom_surjective
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Function.Surjective (absoluteResidueGalHom (k := k)) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  letI : CompactSpace (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) := inferInstance
  let f := absoluteResidueGalHom (k := k)
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
    (AlgebraicClosure 𝓀[k])
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobAt (p := p) (k := k)
  have hσ₀Φ : f σ₀ = Φ :=
    absoluteResidueGalHom_isArithFrobAt p σ₀ hσ₀
  have hclosed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact (CompactSpace.isCompact_univ.image f.continuous).isClosed
  have hpows : Set.range (fun n : ℕ => Φ ^ n) ⊆ Set.range f := by
    rintro _ ⟨n, rfl⟩
    refine ⟨σ₀ ^ n, ?_⟩
    rw [map_pow, hσ₀Φ]
  have hdense : closure (Set.range (fun n : ℕ => Φ ^ n)) = Set.univ :=
    denseRange_iff_closure_range.mp
      (denseRange_frobeniusAlgEquivOfAlgebraic_pow (κ := 𝓀[k]))
  intro τ
  have hτ : τ ∈ closure (Set.range (fun n : ℕ => Φ ^ n)) := by
    rw [hdense]
    trivial
  exact (closure_minimal hpows hclosed) hτ

/-- The landed inertia image is normal in the absolute Galois group. -/
instance toGal_range_normal
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] : (toGal p k).range.Normal := by
  rw [← absoluteResidueGalHom_ker p]
  infer_instance

/-- The quotient of the absolute Galois group by landed inertia is the absolute Galois group of
the residue field. -/
noncomputable def absoluteUnramifiedQuotientMulEquiv
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ((AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ⧸ (toGal p k).range) ≃*
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) := by
  let f := (absoluteResidueGalHom (k := k)).toMonoidHom
  have hsub : (toGal p k).range ≤ f.ker := by
    rw [absoluteResidueGalHom_ker p]
  let qf := QuotientGroup.lift (toGal p k).range f hsub
  apply MulEquiv.ofBijective qf
  constructor
  · rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change qf (QuotientGroup.mk x) = 1 at hq
      rw [QuotientGroup.lift_mk] at hq
      apply (QuotientGroup.eq_one_iff x).mpr
      rw [← absoluteResidueGalHom_ker p]
      exact MonoidHom.mem_ker.mpr hq
  · intro τ
    obtain ⟨σ, hσ⟩ := absoluteResidueGalHom_surjective p τ
    refine ⟨QuotientGroup.mk σ, ?_⟩
    rw [QuotientGroup.lift_mk]
    exact hσ

/-- The unramified quotient equivalence is induced by the absolute residue map. -/
@[simp]
theorem absoluteUnramifiedQuotientMulEquiv_mk
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteUnramifiedQuotientMulEquiv p (QuotientGroup.mk σ) =
      absoluteResidueGalHom (k := k) σ := by
  simp [absoluteUnramifiedQuotientMulEquiv]

/-- The unramified quotient equivalence as an equivalence of topological groups. -/
noncomputable def absoluteUnramifiedQuotientContinuousMulEquiv
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ((AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ⧸ (toGal p k).range) ≃ₜ*
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let e := absoluteUnramifiedQuotientMulEquiv (k := k) p
  have he : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk (toGal p k).range).continuous_iff]
    have hcomp : (fun σ => e (QuotientGroup.mk σ)) =
        absoluteResidueGalHom (k := k) := by
      funext σ
      exact absoluteUnramifiedQuotientMulEquiv_mk (k := k) p σ
    rw [show e ∘ QuotientGroup.mk = fun σ => e (QuotientGroup.mk σ) by rfl,
      hcomp]
    exact (absoluteResidueGalHom (k := k)).continuous
  exact
    { toMulEquiv := e
      continuous_toFun := he
      continuous_invFun :=
        he.continuous_symm_of_equiv_compact_to_t2 }

end LocalFieldBasics
