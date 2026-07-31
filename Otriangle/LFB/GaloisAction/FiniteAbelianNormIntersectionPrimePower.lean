import Otriangle.LFB.GaloisAction.FiniteGaloisPrimitiveRootExtension
import Otriangle.LFB.GaloisAction.FiniteGaloisNormIntersectionEquality
import Otriangle.LFB.GaloisAction.FiniteAbelianNormIntersectionKummerPower

/-!
# Prime divisibility of the finite abelian norm intersection

This file proves one-step divisibility by any prime for elements of the finite abelian norm
intersection. The resulting root lies in the ambient unit group; membership of that root in the
norm intersection is not part of the result.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_mem_powRange_via_primitiveRootAdjoin`: every
  finite abelian universal norm is an `ℓ`-th power in the ambient unit group for each prime `ℓ`.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every finite abelian universal norm in a p-adic local field is an `ℓ`-th power in the ambient
unit group for each prime `ℓ`. Membership of the resulting root in
`finiteAbelianNormIntersection` is not part of this theorem.

Proved by combining:
- a finite Galois primitive-root extension;
- the finite-extension local package and p-adic tower instances;
- equality of finite abelian norm intersections along a finite Galois norm;
- the upstairs Kummer power theorem;
- multiplicativity of the field norm. -/
theorem finiteAbelianNormIntersection_mem_powRange_via_primitiveRootAdjoin
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (x : kˣ) (hxD : x ∈ finiteAbelianNormIntersection k) :
    x ∈ (powMonoidHom ℓ : kˣ →* kˣ).range := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨G, ζ, hζ⟩ :=
    exists_finiteGaloisIntermediateField_isPrimitiveRoot k hℓ
  let P := finiteExtensionLocalPackage k G.1
  letI : ValuativeRel G.1 := P.valuativeRelE
  letI : TopologicalSpace G.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField G.1 := P.localFieldE
  letI : ValuativeExtension k G.1 := P.valuativeExtensionKE
  letI : IsScalarTower ℚ_[p] k G.1 :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : FiniteDimensional ℚ_[p] G.1 :=
    FiniteDimensional.trans ℚ_[p] k G.1
  letI : ValuativeExtension ℚ_[p] G.1 :=
    valuativeExtension_trans_of_tower
      (A := ℚ_[p]) (K := k) (E := G.1)
  have hNDE :
      (finiteAbelianNormIntersection G.1).map
          (fieldNormUnits (k := k) (L := G.1)) =
        finiteAbelianNormIntersection k :=
    finiteAbelianNormIntersection_map_fieldNormUnits_eq_of_isGalois
      (K := k) (L := G.1) p
  have hxMap :
      x ∈ (finiteAbelianNormIntersection G.1).map
        (fieldNormUnits (k := k) (L := G.1)) := by
    rw [hNDE]
    exact hxD
  rcases hxMap with ⟨y, hyD, hyNorm⟩
  have hyPow :=
    mem_powMonoidHom_range_of_mem_finiteAbelianNormIntersection
      (k := G.1) p hℓ hζ y hyD
  rcases hyPow with ⟨c, hc⟩
  change c ^ ℓ = y at hc
  refine ⟨fieldNormUnits (k := k) (L := G.1) c, ?_⟩
  change (fieldNormUnits (k := k) (L := G.1) c) ^ ℓ = x
  rw [← map_pow, hc, hyNorm]

end LocalFieldBasics
