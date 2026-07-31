import Otriangle.LFB.GaloisAction.FiniteArtinAbelianization

/-!
# Finite Galois norm limitation

This module identifies the norm range of a finite Galois extension of a p-adic local field with
the norm range of the fixed field of the commutator subgroup.  The reverse containment is obtained
from finite Artin quotient cardinalities, without using injectivity or the existence theorem of
local class field theory.

## Main result

- `LocalFieldBasics.fieldNorm_range_eq_commutatorFixedField_padic`: the norm range from a finite
  Galois extension equals the norm range from its maximal abelian subextension.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- For a finite Galois extension of a p-adic local field, the norm range is unchanged after
replacing the extension by the fixed field of the commutator subgroup. -/
theorem fieldNorm_range_eq_commutatorFixedField_padic
    {K N : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field N]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] :
    (fieldNormUnits (k := K) (L := N)).range =
      (fieldNormUnits (k := K)
        (L := ↥(IntermediateField.fixedField
          (commutator (N ≃ₐ[K] N))))).range := by
  let PN := finiteExtensionLocalPackage K N
  letI : ValuativeRel N := PN.valuativeRelE
  letI : TopologicalSpace N := PN.topologicalSpaceE
  letI : IsNonarchimedeanLocalField N := PN.localFieldE
  letI : ValuativeExtension K N := PN.valuativeExtensionKE
  letI : Algebra ℚ_[p] N :=
    ((algebraMap K N).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℚ_[p] N := FiniteDimensional.trans ℚ_[p] K N
  letI : ValuativeExtension ℚ_[p] N :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := N)
  let H := commutator (N ≃ₐ[K] N)
  let E := ↥(IntermediateField.fixedField H)
  letI : IsScalarTower K E N :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional E N := FiniteDimensional.right K E N
  let eFix : Abelianization (N ≃ₐ[K] N) ≃* (E ≃ₐ[K] E) :=
    IsGalois.normalAutEquivQuotient H
  letI : IsAbelianGalois K E :=
    { is_comm.comm := by
        intro σ τ
        obtain ⟨a, rfl⟩ := eFix.surjective σ
        obtain ⟨b, rfl⟩ := eFix.surjective τ
        rw [← map_mul, ← map_mul, mul_comm] }
  let PE := finiteExtensionLocalPackage K E
  letI : ValuativeRel E := PE.valuativeRelE
  letI : TopologicalSpace E := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E := PE.localFieldE
  letI : ValuativeExtension K E := PE.valuativeExtensionKE
  letI : Algebra ℚ_[p] E :=
    ((algebraMap K E).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : ValuativeExtension ℚ_[p] E :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := E)

  letI : Finite (Abelianization (N ≃ₐ[K] N)) :=
    Finite.of_surjective
      (QuotientGroup.mk' (commutator (N ≃ₐ[K] N)))
      (QuotientGroup.mk'_surjective (commutator (N ≃ₐ[K] N)))
  let eN := finiteArtinAbelianizationQuotientAddEquivOfCoeff (ULift.{u} ℤ)
    (K := K) (N := N) p
  let eE := finiteArtinQuotientAddEquivOfCoeff (ULift.{u} ℤ) (K := K) (E := E) p
  let q := normQuotientTransition (K := K) (E := E) (M := N)
  letI : Finite
      (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :=
    (Equiv.finite_iff eN.toEquiv).2 inferInstance
  have hcard :
      Nat.card (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) =
        Nat.card (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) := by
    calc
      Nat.card (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) =
          Nat.card (Abelianization (N ≃ₐ[K] N)) :=
        Nat.card_congr eN.toEquiv
      _ = Nat.card (E ≃ₐ[K] E) := Nat.card_congr eFix.toEquiv
      _ = Nat.card (Kˣ ⧸ (fieldNormUnits (k := K) (L := E)).range) :=
        (Nat.card_congr eE.toEquiv).symm
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (fieldNormUnits (k := K) (L := E)).range y
    exact ⟨(QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := N)).range) x,
      normQuotientTransition_mk (K := K) (E := E) (M := N) x⟩
  have hinj : Function.Injective q :=
    (hsurj.bijective_of_nat_card_le hcard.le).1
  apply le_antisymm
  · exact fieldNorm_range_mono (k := K) (L := E) (M := N)
  · intro x hx
    apply (QuotientGroup.eq_one_iff x).1
    apply hinj
    change q ((QuotientGroup.mk'
      (fieldNormUnits (k := K) (L := N)).range) x) = q 1
    rw [map_one]
    dsimp only [q]
    rw [normQuotientTransition_mk]
    exact (QuotientGroup.eq_one_iff x).2 hx

end LocalFieldBasics
