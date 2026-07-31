import Otriangle.LFB.Extension.NormSubgroup
import Otriangle.LFB.GaloisAction.FieldNormOrder

/-!
# Compact fibers of finite Galois field norms

This file proves compactness of each fiber of the field norm on multiplicative groups for a finite
Galois extension of nonarchimedean local fields.

## Main results

- `LocalFieldBasics.fieldNormUnits_fiber_isCompact_of_isGalois`: every fiber of a finite Galois
  field norm is compact.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every fiber of the field norm on multiplicative groups for a finite Galois extension of
nonarchimedean local fields is compact.

Proved by combining:
- the Galois-product formula for the field norm;
- closedness of the norm kernel;
- the order-zero characterization of integer units;
- compactness of a translate of the norm kernel. -/
theorem fieldNormUnits_fiber_isCompact_of_isGalois
    {K L : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeExtension K L]
    (a : Kˣ) :
    IsCompact {x : Lˣ | fieldNormUnits (k := K) (L := L) x = a} := by
  have continuous_algEquiv (σ : L ≃ₐ[K] L) :
      Continuous (fun x : L => σ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt]
    refine ((IsValuativeTopology.hasBasis_nhds x).tendsto_iff
      (IsValuativeTopology.hasBasis_nhds (σ x))).mpr ?_
    intro γ _
    refine ⟨γ, trivial, ?_⟩
    intro y hy
    change valuation L ((σ : L → L) y - σ x) < γ
    rw [← map_sub, valuation_algEquiv_apply]
    exact hy
  let g : Lˣ → L := fun x => ∏ σ : L ≃ₐ[K] L, σ (x : L)
  have hg : Continuous g := by
    dsimp [g]
    apply continuous_finsetProd Finset.univ
    intro σ _
    exact (continuous_algEquiv σ).comp Units.continuous_val
  have hker_eq :
      (((fieldNormUnits (k := K) (L := L)).ker : Subgroup Lˣ) : Set Lˣ) =
        g ⁻¹' {1} := by
    ext x
    constructor
    · intro hx
      change fieldNormUnits (k := K) (L := L) x = 1 at hx
      change g x = 1
      have hxval := congrArg Units.val hx
      change Algebra.norm K (x : L) = 1 at hxval
      dsimp [g]
      rw [← Algebra.norm_eq_prod_automorphisms]
      rw [hxval, map_one]
    · intro hx
      change g x = 1 at hx
      change fieldNormUnits (k := K) (L := L) x = 1
      apply Units.ext
      change Algebra.norm K (x : L) = 1
      apply (algebraMap K L).injective
      rw [Algebra.norm_eq_prod_automorphisms]
      simpa [g] using hx
  have hkerClosed :
      IsClosed ((((fieldNormUnits (k := K) (L := L)).ker : Subgroup Lˣ) : Set Lˣ)) := by
    rw [hker_eq]
    exact isClosed_singleton.preimage hg
  have hfpos : 0 < Ideal.inertiaDeg' 𝓂[K] 𝓂[L] := by
    rw [Ideal.inertiaDeg'_algebraMap]
    exact Module.finrank_pos
  have hker_le :
      (fieldNormUnits (k := K) (L := L)).ker ≤ (integerUnitsHom L).range := by
    intro x hx
    have hord := ordHom_fieldNormUnits (K := K) (E := L) x
    change fieldNormUnits (k := K) (L := L) x = 1 at hx
    rw [hx, map_one] at hord
    have hzero : Multiplicative.toAdd (ordHom L x) = 0 := by
      have hprod :
          (Ideal.inertiaDeg' 𝓂[K] 𝓂[L] : ℤ) *
              Multiplicative.toAdd (ordHom L x) = 0 := hord.symm
      exact (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hfpos.ne')
    have hord_one : ordHom L x = 1 := by
      apply Multiplicative.toAdd.injective
      exact hzero
    exact (ordHom_eq_one_iff x).mp hord_one
  have hUcompact : IsCompact ((integerUnitsHom L).range : Set Lˣ) := by
    change IsCompact (Set.range (integerUnitsHom L))
    exact isCompact_range <|
      Units.continuous_map (Continuous.subtype_val continuous_id)
  have hkerCompact :
      IsCompact ((((fieldNormUnits (k := K) (L := L)).ker : Subgroup Lˣ) : Set Lˣ)) :=
    hUcompact.of_isClosed_subset hkerClosed hker_le
  by_cases h : ∃ x₀ : Lˣ, fieldNormUnits (k := K) (L := L) x₀ = a
  · obtain ⟨x₀, hx₀⟩ := h
    have hfiber :
        {x : Lˣ | fieldNormUnits (k := K) (L := L) x = a} =
          (fun y : Lˣ => x₀ * y) ''
            ((((fieldNormUnits (k := K) (L := L)).ker : Subgroup Lˣ) : Set Lˣ)) := by
      ext x
      constructor
      · intro hx
        refine ⟨x₀⁻¹ * x, ?_, ?_⟩
        · change fieldNormUnits (k := K) (L := L) (x₀⁻¹ * x) = 1
          rw [map_mul, map_inv, hx₀, hx, inv_mul_cancel]
        · simp
      · rintro ⟨y, hy, rfl⟩
        change fieldNormUnits (k := K) (L := L) (x₀ * y) = a
        change fieldNormUnits (k := K) (L := L) y = 1 at hy
        rw [map_mul, hx₀, hy, mul_one]
    rw [hfiber]
    exact hkerCompact.image (continuous_const.mul continuous_id)
  · have hfiber :
        {x : Lˣ | fieldNormUnits (k := K) (L := L) x = a} = ∅ := by
      apply Set.Subset.antisymm
      · intro x hx
        exact (h ⟨x, hx⟩).elim
      · exact Set.empty_subset _
    rw [hfiber]
    exact isCompact_empty

end LocalFieldBasics
