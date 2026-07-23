import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Topology of valuative extensions of local fields

This module supplies topology bridges for a valuative extension of nonarchimedean local fields.
It proves continuity of the algebra map directly from the valuative neighborhood bases, then uses
finite-dimensional topological linear algebra to show that the integral-coordinate lattice of a
finite basis is open.

## Main results

- `continuous_algebraMap_of_valuativeExtension_localField`: the algebra map of a valuative
  extension between nonarchimedean local fields is continuous.
- `basis_integralCoordinateSet_isOpen_of_localField`: the elements whose coordinates in a finite
  basis are integral form an open subset.
-/

open ValuativeRel Filter
open scoped Topology

noncomputable section

namespace LocalFieldBasics

/-- The algebra map of a valuative extension between nonarchimedean local fields is continuous.

Proved by combining the valuative neighborhood bases at zero, strict monotonicity of the induced
map on value groups with zero, and power decay below any prescribed target radius. -/
theorem continuous_algebraMap_of_valuativeExtension_localField
    {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [ValuativeExtension K E] :
    Continuous (algebraMap K E) := by
  refine continuous_of_continuousAt_zero (algebraMap K E) ?_
  rw [ContinuousAt, map_zero,
    (IsValuativeTopology.hasBasis_nhds_zero E).tendsto_right_iff]
  rintro γ -
  obtain ⟨a, ha0, ha⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  let δ : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K a) (by simp [ha0])
  have hmap_strict : StrictMono (ValuativeExtension.mapValueGroupWithZero K E) :=
    ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := E)
  have hδ : ValuativeExtension.mapValueGroupWithZero K E
      (δ : ValueGroupWithZero K) < 1 := by
    simpa [δ] using hmap_strict ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hδ γ
  exact (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mpr
    ⟨δ ^ n, trivial, fun x hx => by
      have hx' := hmap_strict hx
      change ValuativeExtension.mapValueGroupWithZero K E (valuation K x) <
        ValuativeExtension.mapValueGroupWithZero K E
          ((δ : ValueGroupWithZero K) ^ n) at hx'
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow] at hx'
      exact hx'.trans hn⟩

/-- For a finite basis of a finite-dimensional valuative extension of nonarchimedean local fields,
the elements whose coordinates lie in the base integer ring form an open subset.

Proved by combining `continuous_algebraMap_of_valuativeExtension_localField`, the resulting
continuous scalar action, the continuous coordinate equivalence `Module.Basis.equivFunL`, and
openness of a finite product of copies of the base integer ring. -/
theorem basis_integralCoordinateSet_isOpen_of_localField
    {K E ι : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [ValuativeExtension K E]
    [Finite ι]
    (d : Module.Basis ι K E) :
    IsOpen {z : E | ∀ i, d.repr z i ∈ Valuation.integer (valuation K)} := by
  letI : ContinuousSMul K E :=
    continuousSMul_of_algebraMap K E
      continuous_algebraMap_of_valuativeExtension_localField
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : Valued K (ValueGroupWithZero K) := inferInstance
  letI : Valuation.RankOne Valued.v := by
    change Valuation.RankOne (valuation K)
    infer_instance
  letI : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  letI : CompleteSpace K := inferInstance
  letI : T2Space E := by
    letI : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    letI : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    infer_instance
  let e := d.equivFunL
  have hpi : IsOpen (Set.univ.pi fun _ : ι =>
      (Valuation.integer (valuation K) : Set K)) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => (valuation K).isOpen_integer)
  have hset : {z : E | ∀ i, d.repr z i ∈ Valuation.integer (valuation K)} =
      e ⁻¹' (Set.univ.pi fun _ : ι =>
        (Valuation.integer (valuation K) : Set K)) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies]
    simp [e]
  rw [hset]
  exact hpi.preimage e.continuous

end LocalFieldBasics
