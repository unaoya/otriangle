import Otriangle.LFB.GaloisAction.KummerLayer

/-!
# Inversion of prime Kummer roots

This module realizes the inverse of a chosen prime Kummer root inside the
Kummer layer of the inverse radicand.

## Main results

- `notPow_inv_iff`: taking inverses preserves the condition of not being an
  `ℓ`-th power.
- `kummerLayerRoot_inv_mem`: the ambient inverse chosen root belongs to the
  inverse-radicand Kummer layer.
- `kummerLayerRootInv`: the inverse root repackaged in that layer.
- `kummerLayerRootInv_pow`: the repackaged root has prime power `a⁻¹`.
- `kummerRootRatio_apply_rootInv`: the Kummer ratio character describes the
  Galois action on the inverse root.
-/

noncomputable section

namespace LocalFieldBasics

open Polynomial

/-- A unit is not an `ℓ`-th power exactly when its inverse is not an `ℓ`-th
power, including the zero-exponent case.

Proved by combining:
- the current nonpower hypothesis with a hypothetical power equality to first
  exclude `ℓ = 0`;
- `Units.ne_zero` to make the power witness nonzero;
- `inv_pow` and `Units.val_inv_eq_inv_val` to invert the power equality. -/
theorem notPow_inv_iff
    {k : Type*} [Field k] {ℓ : ℕ} (a : kˣ) :
    (∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) ↔
      (∀ y : k, y ^ ℓ ≠ (a : k)) := by
  constructor
  · intro haInv y hy
    have hℓ_ne : ℓ ≠ 0 := by
      intro hℓ_zero
      subst ℓ
      have ha_one : a = 1 := by
        apply Units.ext
        simpa using hy.symm
      subst a
      exact haInv 0 (by simp)
    have hy_ne : y ≠ 0 := by
      intro hy_zero
      have ha_zero : (a : k) = 0 := by
        rw [← hy]
        simp [hy_zero, hℓ_ne]
      exact (Units.ne_zero a) ha_zero
    apply haInv y⁻¹
    have hinv := congrArg (fun z : k => z⁻¹) hy
    simpa only [inv_pow, Units.val_inv_eq_inv_val] using hinv
  · intro ha y hy
    have hℓ_ne : ℓ ≠ 0 := by
      intro hℓ_zero
      subst ℓ
      have hai_one : a⁻¹ = 1 := by
        apply Units.ext
        simpa using hy.symm
      have ha_one : a = 1 := by
        simpa using congrArg Inv.inv hai_one
      subst a
      exact ha 0 (by simp)
    have hy_ne : y ≠ 0 := by
      intro hy_zero
      have haInv_zero : ((a⁻¹ : kˣ) : k) = 0 := by
        rw [← hy]
        simp [hy_zero, hℓ_ne]
      exact (Units.ne_zero (a⁻¹)) haInv_zero
    apply ha y⁻¹
    have hinv := congrArg (fun z : k => z⁻¹) hy
    simpa only [inv_pow, Units.val_inv_eq_inv_val, inv_inv] using hinv

/-- The inverse of the chosen root of `a` belongs to the Kummer layer of
`a⁻¹`.

Proved by combining:
- `kummerLayerRoot_pow` and `Units.ne_zero` for the chosen root equation and
  its nonvanishing;
- `Polynomial.Monic.mem_rootSet` for the inverse defining polynomial;
- `IntermediateField.subset_adjoin` for membership in the generated field. -/
theorem kummerLayerRoot_inv_mem
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) (a : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) :
    (kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k)⁻¹ ∈
      ((kummerLayer k hℓ hζ a⁻¹ haInv).1 :
        IntermediateField k (AlgebraicClosure k)) := by
  have hroot_pow :
      ((kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (a : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ a ha).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ a ha)
  have hroot_ne :
      (kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) ≠ 0 := by
    intro hroot_zero
    have hmap : algebraMap k (AlgebraicClosure k) (a : k) ≠ 0 := by
      simp
    apply hmap
    rw [← hroot_pow, hroot_zero, zero_pow hℓ.ne_zero]
  have hcarrier :
      ((kummerLayer k hℓ hζ a⁻¹ haInv).1 :
          IntermediateField k (AlgebraicClosure k)) =
        IntermediateField.adjoin k
          ((Polynomial.X ^ ℓ - Polynomial.C (((a⁻¹ : kˣ) : k))).rootSet
            (AlgebraicClosure k)) := by
    rfl
  rw [hcarrier]
  apply IntermediateField.subset_adjoin
  apply (monic_X_pow_sub_C (((a⁻¹ : kˣ) : k)) hℓ.ne_zero).mem_rootSet.mpr
  simp [inv_pow, hroot_pow]

/-- The inverse of the chosen root of `a`, repackaged as an element of the
Kummer layer of `a⁻¹`. -/
noncomputable def kummerLayerRootInv
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) (a : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) :
    (kummerLayer k hℓ hζ a⁻¹ haInv).1 :=
  ⟨(kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k)⁻¹,
    kummerLayerRoot_inv_mem k hℓ hζ a ha haInv⟩

/-- The repackaged inverse root has prime power equal to the image of `a⁻¹` in
its Kummer layer.

Proved by combining:
- `kummerLayerRoot_pow` for the original chosen root;
- `inv_pow` for its inverse;
- subtype extensionality to compute in the ambient algebraic closure. -/
theorem kummerLayerRootInv_pow
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) (a : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) :
    kummerLayerRootInv k hℓ hζ a ha haInv ^ ℓ =
      algebraMap k (kummerLayer k hℓ hζ a⁻¹ haInv).1
        (((a⁻¹ : kˣ) : k)) := by
  apply Subtype.ext
  have hroot_pow :
      ((kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (a : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ a ha).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ a ha)
  simp [kummerLayerRootInv, inv_pow, hroot_pow]

/-- An automorphism of the inverse-radicand Kummer layer acts on the
repackaged inverse root by its Kummer root-ratio scalar.

Proved by combining:
- `autEquivRootsOfUnity_smul` for the arbitrary-root action formula;
- `kummerLayerRootInv_pow` for the inverse root equation;
- `X_pow_sub_C_irreducible_of_prime` for the inverse defining polynomial. -/
theorem kummerRootRatio_apply_rootInv
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) (a : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k))
    (σ : (kummerLayer k hℓ hζ a⁻¹ haInv).1 ≃ₐ[k]
      (kummerLayer k hℓ hζ a⁻¹ haInv).1) :
    σ (kummerLayerRootInv k hℓ hζ a ha haInv) =
      kummerRootRatioEquiv k hℓ hζ a⁻¹ haInv σ •
        kummerLayerRootInv k hℓ hζ a ha haInv := by
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  symm
  exact autEquivRootsOfUnity_smul
    ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
    (X_pow_sub_C_irreducible_of_prime hℓ haInv)
    (kummerLayer k hℓ hζ a⁻¹ haInv).1
    (kummerLayerRootInv_pow k hℓ hζ a ha haInv)
    σ

end LocalFieldBasics
