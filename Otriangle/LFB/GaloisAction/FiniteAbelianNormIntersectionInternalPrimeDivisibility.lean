import Otriangle.LFB.GaloisAction.FiniteAbelianNormIntersectionPrimePower

/-!
# Internal prime divisibility of the finite abelian norm intersection

This file returns an ambient prime root of a finite abelian universal norm to the norm intersection
itself by a finite-intersection argument on the finite root fiber.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_exists_mem_pow_eq`: every finite abelian
  universal norm has an `ℓ`-th root in the same norm intersection for each prime `ℓ`.
-/

open ValuativeRel
open Polynomial
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every finite abelian universal norm has an `ℓ`-th root in the same norm intersection for each
prime `ℓ`. Composite-exponent iteration and triviality of the norm intersection are not part of
this theorem.

Proved by combining:
- finiteness of the roots of `X ^ ℓ - x`;
- compactness of a finite subtype;
- finite abelian suprema and monotonicity of field-norm ranges;
- equality of norm intersections along a finite Galois norm;
- external prime divisibility of finite abelian universal norms. -/
theorem finiteAbelianNormIntersection_exists_mem_pow_eq
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (x : kˣ) (hxD : x ∈ finiteAbelianNormIntersection k) :
    ∃ b : kˣ, b ∈ finiteAbelianNormIntersection k ∧ b ^ ℓ = x := by
  classical
  let F := {b : kˣ | b ^ ℓ = x}
  have hFfinite : F.Finite := by
    let f : k[X] := X ^ ℓ - C (x : k)
    have hfne : f ≠ 0 := X_pow_sub_C_ne_zero hℓ.pos _
    have hpre : (Units.val ⁻¹' f.rootSet k).Finite :=
      Set.Finite.preimage Units.val_injective.injOn (f.rootSet_finite k)
    apply hpre.subset
    intro b hb
    rw [Set.mem_preimage, Polynomial.mem_rootSet]
    refine ⟨hfne, ?_⟩
    simp only [f, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, sub_eq_zero]
    exact congrArg Units.val hb
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hFfinite.isCompact
  let t : FiniteAbelianIntermediateField k (AlgebraicClosure k) → Set F :=
    fun E => {b : F | (b.1 : kˣ) ∈
      (fieldNormUnits (k := k) (L := E.1)).range}
  have htclosed : ∀ E, IsClosed (t E) := by
    intro E
    have hopen : IsOpen
        ((fieldNormUnits (k := k) (L := E.1)).range : Set kˣ) :=
      (finiteLayerNormRange_open_finiteIndex (k := k) p E).1
    change IsClosed
      ((fun b : F => (b.1 : kˣ)) ⁻¹'
        ((fieldNormUnits (k := k) (L := E.1)).range : Set kˣ))
    exact (Subgroup.isClosed_of_isOpen _ hopen).preimage continuous_subtype_val
  have htfin : ∀ s : Finset
      (FiniteAbelianIntermediateField k (AlgebraicClosure k)),
      (⋂ E ∈ s, t E).Nonempty := by
    intro s
    let E0 : FiniteAbelianIntermediateField k (AlgebraicClosure k) :=
      ⟨{ toIntermediateField := ⊥ }, inferInstance⟩
    have hdom : ∃ M : FiniteAbelianIntermediateField k (AlgebraicClosure k),
        ∀ E ∈ s, E.1 ≤ M.1 := by
      induction s using Finset.induction_on with
      | empty =>
          exact ⟨E0, by simp⟩
      | @insert E s hEs ih =>
          obtain ⟨M, hM⟩ := ih
          refine ⟨(finiteAbelian_sup E M).1, ?_⟩
          intro E' hE'
          rcases Finset.mem_insert.mp hE' with hEq | hE's
          · simpa [hEq] using (finiteAbelian_sup E M).2.1
          · exact le_trans (hM E' hE's) (finiteAbelian_sup E M).2.2.1
    obtain ⟨M, hM⟩ := hdom
    let P := finiteExtensionLocalPackage k M.1
    letI : ValuativeRel M.1 := P.valuativeRelE
    letI : TopologicalSpace M.1 := P.topologicalSpaceE
    letI : IsNonarchimedeanLocalField M.1 := P.localFieldE
    letI : ValuativeExtension k M.1 := P.valuativeExtensionKE
    letI : IsScalarTower ℚ_[p] k M.1 :=
      IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    letI : FiniteDimensional ℚ_[p] M.1 :=
      FiniteDimensional.trans ℚ_[p] k M.1
    letI : ValuativeExtension ℚ_[p] M.1 :=
      valuativeExtension_trans_of_tower
        (A := ℚ_[p]) (K := k) (E := M.1)
    have hNDE :
        (finiteAbelianNormIntersection M.1).map
            (fieldNormUnits (k := k) (L := M.1)) =
          finiteAbelianNormIntersection k :=
      finiteAbelianNormIntersection_map_fieldNormUnits_eq_of_isGalois
        (K := k) (L := M.1) p
    have hxMap :
        x ∈ (finiteAbelianNormIntersection M.1).map
          (fieldNormUnits (k := k) (L := M.1)) := by
      rw [hNDE]
      exact hxD
    rcases hxMap with ⟨y, hyD, hyNorm⟩
    rcases finiteAbelianNormIntersection_mem_powRange_via_primitiveRootAdjoin
        (k := M.1) p hℓ y hyD with ⟨c, hc⟩
    change c ^ ℓ = y at hc
    let b : kˣ := fieldNormUnits (k := k) (L := M.1) c
    have hbpow : b ^ ℓ = x := by
      dsimp [b]
      rw [← map_pow, hc, hyNorm]
    refine ⟨⟨b, hbpow⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro E hEs
    change b ∈ (fieldNormUnits (k := k) (L := E.1)).range
    have hEM : E.1 ≤ M.1 := hM E hEs
    letI : Algebra E.1 M.1 :=
      RingHom.toAlgebra (IntermediateField.inclusion hEM).toRingHom
    letI : IsScalarTower k E.1 M.1 :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : FiniteDimensional E.1 M.1 :=
      FiniteDimensional.right k E.1 M.1
    apply fieldNorm_range_mono (k := k) (L := E.1) (M := M.1)
    exact ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := CompactSpace.iInter_nonempty htclosed htfin
  refine ⟨b.1, ?_, b.2⟩
  apply (mem_finiteAbelianNormIntersection_iff k b.1).2
  intro E
  exact Set.mem_iInter.mp hb E

end LocalFieldBasics
