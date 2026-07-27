import Otriangle.LFB.GaloisAction.KummerLayer

/-!
# Power shifts of prime Kummer layers

This module shows that multiplying a Kummer radicand by a prime power preserves
both its nonpower condition and its actual root-generated intermediate field.

## Main results

- `notPow_mul_pow_iff`: multiplication by an `ℓ`-th power preserves the
  condition of not being an `ℓ`-th power.
- `kummerLayer_mul_pow_carrier_eq`: power-shifted radicands determine the same
  ambient Kummer intermediate field.
-/

noncomputable section

namespace LocalFieldBasics

open Polynomial

/-- Multiplying a unit by an `ℓ`-th power preserves the condition of not being
an `ℓ`-th power, including the zero-exponent case.

Proved by combining:
- multiplication of a hypothetical power witness by `c` in one direction;
- division of a hypothetical power witness by the nonzero unit `c` in the
  other direction;
- `mul_pow`, `div_pow`, and cancellation of the nonzero power of `c`. -/
theorem notPow_mul_pow_iff
    {k : Type*} [Field k] {ℓ : ℕ} (a c : kˣ) :
    (∀ y : k, y ^ ℓ ≠ ((a * c ^ ℓ : kˣ) : k)) ↔
      (∀ y : k, y ^ ℓ ≠ (a : k)) := by
  constructor
  · intro hac y hy
    apply hac (y * (c : k))
    rw [mul_pow, hy]
    rfl
  · intro ha y hy
    apply ha (y / (c : k))
    rw [div_pow, hy]
    change (a : k) * (c : k) ^ ℓ / (c : k) ^ ℓ = (a : k)
    exact mul_div_cancel_right₀ (a : k) (pow_ne_zero ℓ (Units.ne_zero c))

/-- Multiplying a nonpower radicand by an `ℓ`-th power leaves the actual
ambient Kummer intermediate field unchanged.

Proved by combining:
- the definitional carrier equality from `kummerLayer` to a root-set adjoin;
- `IntermediateField.adjoin_le_iff` in both directions;
- the root correspondences `x ↦ x / c` and `x ↦ x * c`;
- closure of an intermediate field under multiplication, division, and base
  field elements. -/
theorem kummerLayer_mul_pow_carrier_eq
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) (a c : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (hac : ∀ y : k, y ^ ℓ ≠ ((a * c ^ ℓ : kˣ) : k)) :
    ((kummerLayer k hℓ hζ (a * c ^ ℓ) hac).1 :
        IntermediateField k (AlgebraicClosure k)) =
      ((kummerLayer k hℓ hζ a ha).1 :
        IntermediateField k (AlgebraicClosure k)) := by
  have hcarrier_ac :
      ((kummerLayer k hℓ hζ (a * c ^ ℓ) hac).1 :
          IntermediateField k (AlgebraicClosure k)) =
        IntermediateField.adjoin k
          ((Polynomial.X ^ ℓ -
            Polynomial.C (((a * c ^ ℓ : kˣ) : k))).rootSet
              (AlgebraicClosure k)) := by
    rfl
  have hcarrier_a :
      ((kummerLayer k hℓ hζ a ha).1 :
          IntermediateField k (AlgebraicClosure k)) =
        IntermediateField.adjoin k
          ((Polynomial.X ^ ℓ - Polynomial.C (a : k)).rootSet
            (AlgebraicClosure k)) := by
    rfl
  rw [hcarrier_ac, hcarrier_a]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    let cA : AlgebraicClosure k := algebraMap k (AlgebraicClosure k) (c : k)
    have hcA_ne : cA ≠ 0 := by
      simp [cA]
    have hxpow :
        x ^ ℓ = algebraMap k (AlgebraicClosure k)
          (((a * c ^ ℓ : kˣ) : k)) := by
      have heval :=
        (monic_X_pow_sub_C (((a * c ^ ℓ : kˣ) : k)) hℓ.ne_zero).mem_rootSet.mp hx
      apply sub_eq_zero.mp
      simpa using heval
    have hyroot :
        x / cA ∈ (Polynomial.X ^ ℓ - Polynomial.C (a : k)).rootSet
          (AlgebraicClosure k) := by
      apply (monic_X_pow_sub_C (a : k) hℓ.ne_zero).mem_rootSet.mpr
      simp [div_pow, hxpow, cA, hcA_ne]
    rw [← div_mul_cancel₀ x hcA_ne]
    exact mul_mem (IntermediateField.subset_adjoin k _ hyroot)
      (algebraMap_mem _ (c : k))
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    let cA : AlgebraicClosure k := algebraMap k (AlgebraicClosure k) (c : k)
    have hcA_ne : cA ≠ 0 := by
      simp [cA]
    have hxpow :
        x ^ ℓ = algebraMap k (AlgebraicClosure k) (a : k) := by
      have heval :=
        (monic_X_pow_sub_C (a : k) hℓ.ne_zero).mem_rootSet.mp hx
      apply sub_eq_zero.mp
      simpa using heval
    have hyroot :
        x * cA ∈
          (Polynomial.X ^ ℓ -
            Polynomial.C (((a * c ^ ℓ : kˣ) : k))).rootSet
              (AlgebraicClosure k) := by
      apply
        (monic_X_pow_sub_C (((a * c ^ ℓ : kˣ) : k)) hℓ.ne_zero).mem_rootSet.mpr
      simp [mul_pow, hxpow, cA]
    rw [← mul_div_cancel_right₀ x hcA_ne]
    exact div_mem (IntermediateField.subset_adjoin k _ hyroot)
      (algebraMap_mem _ (c : k))

end LocalFieldBasics
