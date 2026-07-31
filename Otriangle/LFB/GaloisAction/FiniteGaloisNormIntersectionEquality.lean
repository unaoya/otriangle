import Otriangle.LFB.GaloisAction.FiniteGaloisNormFiberCompact
import Otriangle.LFB.GaloisAction.FiniteGaloisNormIntersectionTransport

/-!
# Equality of finite Galois norm intersections

This file proves that the field norm along a finite Galois extension maps the upstairs universal
finite abelian norm intersection onto the downstairs one.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_le_map_fieldNormUnits_of_isGalois`: every
  downstairs universal norm has an upstairs universal-norm preimage.
- `LocalFieldBasics.finiteAbelianNormIntersection_map_fieldNormUnits_eq_of_isGalois`: the field
  norm maps the upstairs universal norm intersection exactly onto the downstairs one.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every element of the downstairs universal finite abelian norm intersection has a preimage in
the upstairs universal finite abelian norm intersection along a finite Galois field norm.

Proved by combining:
- compactness of the fixed field-norm fiber;
- closedness of the finite-layer norm ranges;
- the finite-intersection property supplied by finite abelian suprema;
- nonemptiness of the resulting compact intersection. -/
theorem finiteAbelianNormIntersection_le_map_fieldNormUnits_of_isGalois
    {K L : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeExtension K L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] L] :
    finiteAbelianNormIntersection K ≤
      (finiteAbelianNormIntersection L).map
        (fieldNormUnits (k := K) (L := L)) := by
  classical
  intro a ha
  let F := {x : Lˣ | fieldNormUnits (k := K) (L := L) x = a}
  have hFcompact : IsCompact F := by
    exact fieldNormUnits_fiber_isCompact_of_isGalois (K := K) (L := L) a
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hFcompact
  let t : FiniteAbelianIntermediateField L (AlgebraicClosure L) → Set F :=
    fun E => {x : F | (x.1 : Lˣ) ∈
      (fieldNormUnits (k := L) (L := E.1)).range}
  have htclosed : ∀ E, IsClosed (t E) := by
    intro E
    have hopen : IsOpen
        ((fieldNormUnits (k := L) (L := E.1)).range : Set Lˣ) :=
      (finiteLayerNormRange_open_finiteIndex (k := L) p E).1
    change IsClosed
      ((fun x : F => (x.1 : Lˣ)) ⁻¹'
        ((fieldNormUnits (k := L) (L := E.1)).range : Set Lˣ))
    exact (Subgroup.isClosed_of_isOpen _ hopen).preimage continuous_subtype_val
  have htfin : ∀ s : Finset
      (FiniteAbelianIntermediateField L (AlgebraicClosure L)),
      (⋂ E ∈ s, t E).Nonempty := by
    intro s
    let E0 : FiniteAbelianIntermediateField L (AlgebraicClosure L) :=
      ⟨{ toIntermediateField := ⊥ }, inferInstance⟩
    have hdom : ∃ M : FiniteAbelianIntermediateField L (AlgebraicClosure L),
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
    obtain ⟨x, hxF, hxM⟩ :=
      fieldNormUnits_fiber_inter_finiteAbelianNormRange_nonempty_of_isGalois
        (K := K) (L := L) p a ha M
    refine ⟨⟨x, hxF⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro E hEs
    change x ∈ (fieldNormUnits (k := L) (L := E.1)).range
    have hEM : E.1 ≤ M.1 := hM E hEs
    letI : Algebra E.1 M.1 :=
      RingHom.toAlgebra (IntermediateField.inclusion hEM).toRingHom
    letI : IsScalarTower L E.1 M.1 :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : FiniteDimensional E.1 M.1 := FiniteDimensional.right L E.1 M.1
    exact fieldNorm_range_mono (k := L) (L := E.1) (M := M.1) hxM
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty htclosed htfin
  have hxF := x.2
  change fieldNormUnits (k := K) (L := L) x.1 = a at hxF
  refine ⟨x.1, ?_, hxF⟩
  apply (mem_finiteAbelianNormIntersection_iff L x.1).2
  intro E
  have hxE := Set.mem_iInter.mp hx E
  exact hxE

/-- The field norm along a finite Galois extension maps the upstairs universal finite abelian norm
intersection exactly onto the downstairs intersection.

Proved by combining:
- the forward inclusion under finite Galois field norms;
- the reverse inclusion from compact norm fibers;
- antisymmetry of subgroup inclusion. -/
theorem finiteAbelianNormIntersection_map_fieldNormUnits_eq_of_isGalois
    {K L : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeExtension K L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] L] :
    (finiteAbelianNormIntersection L).map
        (fieldNormUnits (k := K) (L := L)) =
      finiteAbelianNormIntersection K := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  apply le_antisymm
  · exact finiteAbelianNormIntersection_map_fieldNormUnits_le_of_isGalois
      (K := K) (L := L)
  · exact finiteAbelianNormIntersection_le_map_fieldNormUnits_of_isGalois
      (K := K) (L := L) p

end LocalFieldBasics
