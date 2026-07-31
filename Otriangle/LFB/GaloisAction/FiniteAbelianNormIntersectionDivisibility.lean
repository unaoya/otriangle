import Otriangle.LFB.GaloisAction.FiniteAbelianNormIntersectionInternalPrimeDivisibility

/-!
# Divisibility of the finite abelian norm intersection

This file upgrades internal divisibility by a prime to internal divisibility by every nonzero
natural exponent.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_exists_mem_pow_eq_of_ne_zero`: every finite
  abelian universal norm has an `n`-th root in the same norm intersection when `n` is nonzero.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The finite abelian norm intersection is internally divisible by every nonzero natural
exponent.

Proved by strong induction from internal prime divisibility, factoring a nonunit exponent by a
prime and keeping every successive root inside the norm intersection. -/
theorem finiteAbelianNormIntersection_exists_mem_pow_eq_of_ne_zero
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ℕ) (hn : n ≠ 0)
    (x : kˣ) (hx : x ∈ finiteAbelianNormIntersection k) :
    ∃ y : kˣ, y ∈ finiteAbelianNormIntersection k ∧ y ^ n = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
      by_cases hn1 : n = 1
      · subst n
        exact ⟨x, hx, pow_one x⟩
      · obtain ⟨ℓ, hℓ, hℓn⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hℓn
        have hm0 : m ≠ 0 := by
          intro hm
          subst m
          exact hn (Nat.mul_zero ℓ)
        have hm_lt : m < ℓ * m := by
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          nlinarith [hℓ.two_le]
        obtain ⟨z, hzD, hzpow⟩ :=
          finiteAbelianNormIntersection_exists_mem_pow_eq
            (k := k) p hℓ x hx
        obtain ⟨y, hyD, hypow⟩ := ih m hm_lt hm0 z hzD
        refine ⟨y, hyD, ?_⟩
        rw [mul_comm, pow_mul, hypow, hzpow]

end LocalFieldBasics
