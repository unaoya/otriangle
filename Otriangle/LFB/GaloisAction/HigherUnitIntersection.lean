import Otriangle.LFB.GaloisAction.HigherUnitFiltration
import Mathlib.RingTheory.Filtration

/-!
# Separation of the higher-unit filtration

This module records that the intersection of all higher-unit subgroups of a nonarchimedean local
field is trivial.  It is the multiplicative-unit form of Krull intersection for powers of the
maximal ideal.

## Main results

* `LocalFieldBasics.iInf_higherUnitGroup_eq_bot`: all higher-unit filtration stages intersect in
  the trivial subgroup.
-/

open ValuativeRel IsLocalRing
open scoped ValuativeRel

namespace LocalFieldBasics

/-- The intersection of all higher-unit subgroups is the trivial subgroup. -/
theorem iInf_higherUnitGroup_eq_bot
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    (⨅ n : ℕ, higherUnitGroup L n) = ⊥ := by
  apply le_antisymm
  · intro u hu
    have hwall : ∀ n : ℕ,
        (u : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ n := by
      intro n
      exact Subgroup.mem_iInf.mp hu n
    have hmem : (u : 𝒪[L]) - 1 ∈
        ⨅ n : ℕ, (maximalIdeal 𝒪[L]) ^ n :=
      Ideal.mem_iInf.mpr hwall
    have hiInf : ⨅ n : ℕ, (maximalIdeal 𝒪[L]) ^ n = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing
        (maximalIdeal 𝒪[L]) (maximalIdeal.isMaximal 𝒪[L]).ne_top
    rw [hiInf] at hmem
    have husub : (u : 𝒪[L]) - 1 = 0 := by simpa using hmem
    have huone : u = 1 := by
      apply Units.ext
      exact sub_eq_zero.mp husub
    simp [huone]
  · exact bot_le

end LocalFieldBasics
