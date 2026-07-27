import Mathlib.RingTheory.Norm.Transitivity

/-!
# Field norms on unit groups

This file packages the algebra norm as a homomorphism between unit groups and records the
containment of norm subgroups induced by a finite tower of fields.  The constructions are purely
algebraic and do not require a Galois action or local-field topology.

## Main results

* `LocalFieldBasics.fieldNormUnits`: the field norm on multiplicative groups.
* `LocalFieldBasics.fieldNormUnits_range_eq_of_algEquiv`: algebra-equivalent finite extensions
  have the same norm subgroup.
* `LocalFieldBasics.fieldNorm_range_mono`: norm subgroups decrease up a finite field tower.
-/

noncomputable section

namespace LocalFieldBasics

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- The field norm as a homomorphism `Lˣ →* kˣ` between multiplicative groups. -/
noncomputable def fieldNormUnits : Lˣ →* kˣ :=
  Units.map (Algebra.norm k)

/-- Field-norm ranges are invariant under an algebra equivalence of finite extensions. -/
theorem fieldNormUnits_range_eq_of_algEquiv
    {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    (e : L ≃ₐ[K] M) :
    (fieldNormUnits (k := K) (L := L)).range =
      (fieldNormUnits (k := K) (L := M)).range := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    refine ⟨Units.map e.toRingEquiv.toRingHom x, ?_⟩
    apply Units.ext
    change Algebra.norm K (e (x : L)) = Algebra.norm K (x : L)
    exact Algebra.norm_eq_of_algEquiv e (x : L)
  · rintro y ⟨x, rfl⟩
    refine ⟨Units.map e.symm.toRingEquiv.toRingHom x, ?_⟩
    apply Units.ext
    change Algebra.norm K (e.symm (x : M)) = Algebra.norm K (x : M)
    exact Algebra.norm_eq_of_algEquiv e.symm (x : M)

/-- In a finite tower `k ⊆ L ⊆ M`, every norm from `M` to `k` is already a norm from `L` to
`k`; equivalently, `N_{M/k}(Mˣ) ≤ N_{L/k}(Lˣ)`.

Proved by combining:
- `fieldNormUnits` for the three steps of the tower;
- `Algebra.norm_norm` for transitivity of the algebra norm. -/
theorem fieldNorm_range_mono
    {k L M : Type*} [Field k] [Field L] [Field M]
    [Algebra k L] [FiniteDimensional k L]
    [Algebra k M] [FiniteDimensional k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] :
    (fieldNormUnits (k := k) (L := M)).range ≤
      (fieldNormUnits (k := k) (L := L)).range := by
  rintro y ⟨x, rfl⟩
  refine ⟨fieldNormUnits (k := L) (L := M) x, ?_⟩
  apply Units.ext
  exact Algebra.norm_norm (R := k) (S := L)

end LocalFieldBasics
