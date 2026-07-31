import Otriangle.LFB.GaloisAction.FiniteAbelianNormIntersectionHigherUnits

/-!
# Triviality of the finite abelian norm intersection

This file proves that the intersection of all finite abelian norm ranges in a p-adic field is
trivial by combining higher-unit containment with Krull's intersection theorem.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_eq_bot`: the finite abelian norm intersection
  is the trivial subgroup.
-/

open ValuativeRel IsLocalRing
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The intersection of all finite abelian norm ranges in a p-adic field is trivial.

Proved by placing each universal norm in every higher-unit subgroup and applying Krull's
intersection theorem to its integral-unit representative. -/
theorem finiteAbelianNormIntersection_eq_bot
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    finiteAbelianNormIntersection k = ⊥ := by
  apply le_antisymm
  · intro x hxD
    have hxord : ordHom k x = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using
        toAdd_ordHom_eq_zero_of_mem_finiteAbelianNormIntersection x hxD
    obtain ⟨w, hw⟩ := (ordHom_eq_one_iff x).1 hxord
    have hιinj : Function.Injective (integerUnitsHom k) := by
      exact Units.map_injective
        (show Function.Injective ((𝒪[k]).subtype) from Subtype.val_injective)
    have hwall : ∀ m : ℕ,
        (w : 𝒪[k]) - 1 ∈ (maximalIdeal 𝒪[k]) ^ m := by
      intro m
      obtain ⟨v, hv, hvx⟩ :=
        finiteAbelianNormIntersection_le_mappedHigherUnit
          (k := k) p m hxD
      change integerUnitsHom k (v : 𝒪[k]ˣ) = x at hvx
      have hvw : (v : 𝒪[k]ˣ) = w := hιinj (hvx.trans hw.symm)
      rw [← hvw]
      exact hv
    have hmem : (w : 𝒪[k]) - 1 ∈
        ⨅ m : ℕ, (maximalIdeal 𝒪[k]) ^ m :=
      Ideal.mem_iInf.mpr hwall
    have hiInf : ⨅ m : ℕ, (maximalIdeal 𝒪[k]) ^ m = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing
        (maximalIdeal 𝒪[k]) (maximalIdeal.isMaximal 𝒪[k]).ne_top
    rw [hiInf] at hmem
    have hwsub : (w : 𝒪[k]) - 1 = 0 := by simpa using hmem
    have hwone : w = 1 := by
      apply Units.ext
      exact sub_eq_zero.mp hwsub
    change x = 1
    rw [← hw, hwone, map_one]
  · exact bot_le

end LocalFieldBasics
