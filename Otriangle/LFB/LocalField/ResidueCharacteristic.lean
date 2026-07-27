import Otriangle.LFB.Extension.PadicIntExtension

/-!
# Residue characteristic of local fields

This file identifies the characteristic of the residue field from either the characteristic of the
local field itself or a finite-extension structure over `ℚ_p`.  The results are kept as explicit
theorems so consumers can install the `CharP` instances locally.

## Main results

* `LocalFieldBasics.residueCharP_of_charP`: a positive-characteristic local field and its residue
  field have the same characteristic.
* `LocalFieldBasics.residueCharP`: the residue field of a finite p-adic extension has
  characteristic `p`.
-/

open ValuativeRel
open scoped ValuativeRel

namespace LocalFieldBasics

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- A positive-characteristic nonarchimedean local field and its residue field have the same
characteristic. -/
theorem residueCharP_of_charP
    (p : ℕ) [Fact p.Prime] [CharP k p] : CharP 𝓀[k] p := by
  letI : CharP 𝒪[k] p :=
    (𝒪[k]).subtype.charP
      (show Function.Injective ((𝒪[k]).subtype) from Subtype.val_injective) p
  have hpzero : (p : 𝓀[k]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[k]) p]
    rw [CharP.cast_eq_zero 𝒪[k] p, map_zero]
  have hdiv : ringChar 𝓀[k] ∣ p := ringChar.dvd hpzero
  have hcharPrime : (ringChar 𝓀[k]).Prime :=
    CharP.char_is_prime 𝓀[k] (ringChar 𝓀[k])
  have heq : ringChar 𝓀[k] = p :=
    (show p.Prime from Fact.out).eq_one_or_self_of_dvd _ hdiv |>.resolve_left
      hcharPrime.ne_one
  exact ringChar.of_eq heq

/-- The residue field of a finite p-adic extension has characteristic `p`.

Proved by combining the p-adic maximal-ideal generator, its ramification-index power after
base change, and primality of the residue-field characteristic. -/
theorem residueCharP
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] : CharP 𝓀[k] p := by
  have hpbase : (p : 𝒪[ℚ_[p]]) ∈ 𝓂[ℚ_[p]] := by
    rw [maximalIdeal_integer_padic_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hpmapped : algebraMap 𝒪[ℚ_[p]] 𝒪[k] (p : 𝒪[ℚ_[p]]) ∈
      Ideal.map (algebraMap 𝒪[ℚ_[p]] 𝒪[k]) 𝓂[ℚ_[p]] :=
    Ideal.mem_map_of_mem _ hpbase
  have hpmem : (p : 𝒪[k]) ∈ 𝓂[k] := by
    rw [map_maximalIdeal_eq_pow_absRamificationIdx] at hpmapped
    simpa only [map_natCast] using
      (Ideal.pow_le_self (absRamificationIdx_pos (p := p) k).ne' hpmapped)
  have hpzero : (p : 𝓀[k]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[k]) p,
      IsLocalRing.residue_eq_zero_iff]
    exact hpmem
  have hdiv : ringChar 𝓀[k] ∣ p := ringChar.dvd hpzero
  have hcharPrime : (ringChar 𝓀[k]).Prime :=
    CharP.char_is_prime 𝓀[k] (ringChar 𝓀[k])
  have heq : ringChar 𝓀[k] = p :=
    (show p.Prime from Fact.out).eq_one_or_self_of_dvd _ hdiv |>.resolve_left
      hcharPrime.ne_one
  exact ringChar.of_eq heq

end LocalFieldBasics
