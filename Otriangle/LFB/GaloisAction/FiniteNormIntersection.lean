import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.GaloisAction.NormIntersection
import Otriangle.LFB.GaloisAction.FiniteNormLimitation

/-!
# Finite Galois norm intersections

This module compares the intersection of all finite Galois norm ranges with the finite abelian
norm intersection.  Finite norm limitation replaces each Galois layer by the image of its
commutator fixed field, whose norm range is unchanged.  It also packages the normal closure of an
arbitrary finite intermediate field as a finite Galois roof.

## Main results

- `LocalFieldBasics.finiteGaloisNormIntersection`: the intersection of all finite Galois norm
  ranges.
- `LocalFieldBasics.finiteGaloisNormIntersection_eq_finiteAbelianNormIntersection`: finite Galois
  and finite abelian layers give the same norm intersection over a p-adic local field.
- `LocalFieldBasics.finiteNormalClosureLayer`: the finite Galois normal-closure roof of a finite
  intermediate field.
- `LocalFieldBasics.finiteNormalClosureLayer_normRange_le`: the roof norm range is contained in
  the original norm range.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable (k : Type u) [Field k]

/-- The intersection of the norm ranges from all finite Galois layers in an algebraic closure. -/
noncomputable def finiteGaloisNormIntersection : Subgroup kˣ :=
  ⨅ E : FiniteGaloisIntermediateField k (AlgebraicClosure k),
    (fieldNormUnits (k := k) (L := E)).range

/-- An element belongs to the finite Galois norm intersection exactly when it belongs to the norm
range from every finite Galois layer. -/
theorem mem_finiteGaloisNormIntersection_iff (x : kˣ) :
    x ∈ finiteGaloisNormIntersection k ↔
      ∀ E : FiniteGaloisIntermediateField k (AlgebraicClosure k),
        x ∈ (fieldNormUnits (k := k) (L := E)).range := by
  simp [finiteGaloisNormIntersection]

/-- The image in the algebraic closure of the commutator fixed field of a finite Galois layer,
packaged as a finite abelian intermediate layer. -/
private noncomputable def commutatorFixedFieldLayer
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    FiniteAbelianIntermediateField k (AlgebraicClosure k) := by
  let H := commutator (E ≃ₐ[k] E)
  let F := ↥(IntermediateField.fixedField H)
  let j : F →ₐ[k] AlgebraicClosure k :=
    E.toIntermediateField.val.comp
      (IntermediateField.fixedField H).val
  let U : IntermediateField k (AlgebraicClosure k) := j.fieldRange
  let e : F ≃ₐ[k] U := j.equivFieldRange
  letI : FiniteDimensional k U :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois k U := IsGalois.of_algEquiv e
  let eFix : Abelianization (E ≃ₐ[k] E) ≃* (F ≃ₐ[k] F) :=
    IsGalois.normalAutEquivQuotient H
  let eAut : Abelianization (E ≃ₐ[k] E) ≃* (U ≃ₐ[k] U) :=
    eFix.trans (AlgEquiv.autCongr e)
  letI : IsAbelianGalois k U :=
    { is_comm.comm := by
        intro σ τ
        obtain ⟨a, rfl⟩ := eAut.surjective σ
        obtain ⟨b, rfl⟩ := eAut.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }
  exact ⟨{ toIntermediateField := U }, inferInstance⟩

/-- The norm range of a finite Galois layer equals the norm range of its commutator fixed-field
image layer. -/
private theorem finiteGaloisNormRange_eq_commutatorFixedFieldLayer
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    (fieldNormUnits (k := k) (L := E)).range =
      (fieldNormUnits (k := k)
        (L := (commutatorFixedFieldLayer k E).1)).range := by
  rw [fieldNorm_range_eq_commutatorFixedField_padic (K := k) (N := E) p]
  let H := commutator (E ≃ₐ[k] E)
  let F := ↥(IntermediateField.fixedField H)
  let j : F →ₐ[k] AlgebraicClosure k :=
    E.toIntermediateField.val.comp
      (IntermediateField.fixedField H).val
  let U : IntermediateField k (AlgebraicClosure k) := j.fieldRange
  let e : F ≃ₐ[k] U := j.equivFieldRange
  letI : FiniteDimensional k U :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  change (fieldNormUnits (k := k) (L := F)).range =
    (fieldNormUnits (k := k) (L := U)).range
  exact fieldNormUnits_range_eq_of_algEquiv e

/-- Over a p-adic local field, finite Galois norm ranges and finite abelian norm ranges have the
same intersection. -/
theorem finiteGaloisNormIntersection_eq_finiteAbelianNormIntersection
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    finiteGaloisNormIntersection k = finiteAbelianNormIntersection k := by
  apply le_antisymm
  · intro x hx
    apply (mem_finiteAbelianNormIntersection_iff k x).2
    intro E
    exact (mem_finiteGaloisNormIntersection_iff k x).1 hx E.1
  · intro x hx
    apply (mem_finiteGaloisNormIntersection_iff k x).2
    intro E
    rw [finiteGaloisNormRange_eq_commutatorFixedFieldLayer k p E]
    exact (mem_finiteAbelianNormIntersection_iff k x).1 hx
      (commutatorFixedFieldLayer k E)

/-- The normal closure of a finite intermediate field, packaged as a finite Galois layer in the
same algebraic closure. -/
noncomputable def finiteNormalClosureLayer
    (k : Type u) [Field k] [CharZero k]
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] :
    FiniteGaloisIntermediateField k (AlgebraicClosure k) :=
  { toIntermediateField :=
      IntermediateField.normalClosure k L (AlgebraicClosure k)
    finiteDimensional :=
      normalClosure.is_finiteDimensional k L (AlgebraicClosure k)
    isGalois := IsGalois.normalClosure k L (AlgebraicClosure k) }

/-- A finite intermediate field is contained in its finite normal-closure layer. -/
theorem le_finiteNormalClosureLayer
    (k : Type u) [Field k] [CharZero k]
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] :
    L ≤ (finiteNormalClosureLayer k L).toIntermediateField :=
  IntermediateField.le_normalClosure L

/-- The norm range from the finite normal-closure roof is contained in the norm range from the
original finite intermediate field. -/
theorem finiteNormalClosureLayer_normRange_le
    (k : Type u) [Field k] [CharZero k]
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] :
    (fieldNormUnits (k := k) (L := finiteNormalClosureLayer k L)).range ≤
      (fieldNormUnits (k := k) (L := L)).range := by
  let R := (finiteNormalClosureLayer k L).toIntermediateField
  let hLR : L ≤ R := le_finiteNormalClosureLayer k L
  letI : Algebra L R :=
    RingHom.toAlgebra (IntermediateField.inclusion hLR).toRingHom
  letI : IsScalarTower k L R :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : FiniteDimensional L R := FiniteDimensional.right k L R
  exact fieldNorm_range_mono (k := k) (L := L) (M := R)

end LocalFieldBasics
