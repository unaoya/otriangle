import Otriangle.LFB.GaloisAction.KummerLayer

/-!
# Multiplication of prime Kummer roots

This module realizes the product of two chosen prime Kummer roots inside the
Kummer layer associated to the product radicand.

## Main results

- `kummerLayerRoot_mul_mem`: the ambient product of the chosen roots belongs to
  the product Kummer layer.
- `kummerLayerRootMul`: the product root as an element of that layer.
- `kummerLayerRootMul_pow`: its prime power is the product radicand.
- `kummerRootRatio_apply_rootMul`: the Kummer ratio character describes the
  Galois action on the product root.
-/

noncomputable section

namespace LocalFieldBasics

open Polynomial

/-- The product of the chosen roots of `a` and `b` belongs to the Kummer layer
of `a * b`.

Proved by combining:
- `kummerLayerRoot_pow`, after coercion to the algebraic closure, for the two
  prime-power identities;
- `Polynomial.Monic.mem_rootSet` for the defining polynomial of the product;
- `IntermediateField.subset_adjoin` for membership in the generated field. -/
theorem kummerLayerRoot_mul_mem
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ)
    (ha : ∀ x : k, x ^ ℓ ≠ (a : k))
    (hb : ∀ x : k, x ^ ℓ ≠ (b : k))
    (hab : ∀ x : k, x ^ ℓ ≠ ((a * b : kˣ) : k)) :
    (kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) *
        (kummerLayerRoot k hℓ hζ b hb : AlgebraicClosure k) ∈
      ((kummerLayer k hℓ hζ (a * b) hab).1 :
        IntermediateField k (AlgebraicClosure k)) := by
  have hroot_a :
      ((kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (a : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ a ha).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ a ha)
  have hroot_b :
      ((kummerLayerRoot k hℓ hζ b hb : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (b : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ b hb).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ b hb)
  have hcarrier :
      ((kummerLayer k hℓ hζ (a * b) hab).1 :
          IntermediateField k (AlgebraicClosure k)) =
        IntermediateField.adjoin k
          ((Polynomial.X ^ ℓ - Polynomial.C (((a * b : kˣ) : k))).rootSet
            (AlgebraicClosure k)) := by
    rfl
  rw [hcarrier]
  apply IntermediateField.subset_adjoin
  apply (monic_X_pow_sub_C (((a * b : kˣ) : k)) hℓ.ne_zero).mem_rootSet.mpr
  simp [mul_pow, hroot_a, hroot_b]

/-- The product of the two chosen Kummer roots, regarded as an element of the
Kummer layer for the product radicand. -/
noncomputable def kummerLayerRootMul
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ)
    (ha : ∀ x : k, x ^ ℓ ≠ (a : k))
    (hb : ∀ x : k, x ^ ℓ ≠ (b : k))
    (hab : ∀ x : k, x ^ ℓ ≠ ((a * b : kˣ) : k)) :
    (kummerLayer k hℓ hζ (a * b) hab).1 :=
  ⟨(kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) *
      (kummerLayerRoot k hℓ hζ b hb : AlgebraicClosure k),
    kummerLayerRoot_mul_mem k hℓ hζ a b ha hb hab⟩

/-- The chosen product root has prime power equal to the image of the product
radicand in its Kummer layer.

Proved by combining:
- `kummerLayerRoot_pow` for each factor;
- `mul_pow` for their product;
- subtype extensionality to compute in the ambient algebraic closure. -/
theorem kummerLayerRootMul_pow
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ)
    (ha : ∀ x : k, x ^ ℓ ≠ (a : k))
    (hb : ∀ x : k, x ^ ℓ ≠ (b : k))
    (hab : ∀ x : k, x ^ ℓ ≠ ((a * b : kˣ) : k)) :
    kummerLayerRootMul k hℓ hζ a b ha hb hab ^ ℓ =
      algebraMap k (kummerLayer k hℓ hζ (a * b) hab).1
        (((a * b : kˣ) : k)) := by
  apply Subtype.ext
  have hroot_a :
      ((kummerLayerRoot k hℓ hζ a ha : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (a : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ a ha).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ a ha)
  have hroot_b :
      ((kummerLayerRoot k hℓ hζ b hb : AlgebraicClosure k) ^ ℓ) =
        algebraMap k (AlgebraicClosure k) (b : k) := by
    simpa using congrArg
      (fun y : (kummerLayer k hℓ hζ b hb).1 ↦ (y : AlgebraicClosure k))
      (kummerLayerRoot_pow k hℓ hζ b hb)
  simp [kummerLayerRootMul, mul_pow, hroot_a, hroot_b]

/-- An automorphism of the product Kummer layer acts on the chosen product root
by the scalar measured by its Kummer root-ratio character.

Proved by combining:
- `autEquivRootsOfUnity_smul` for the action formula;
- `kummerLayerRootMul_pow` for the product root equation;
- `X_pow_sub_C_irreducible_of_prime` for irreducibility of the defining
  polynomial. -/
theorem kummerRootRatio_apply_rootMul
    (k : Type*) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ)
    (ha : ∀ x : k, x ^ ℓ ≠ (a : k))
    (hb : ∀ x : k, x ^ ℓ ≠ (b : k))
    (hab : ∀ x : k, x ^ ℓ ≠ ((a * b : kˣ) : k))
    (σ : (kummerLayer k hℓ hζ (a * b) hab).1 ≃ₐ[k]
      (kummerLayer k hℓ hζ (a * b) hab).1) :
    σ (kummerLayerRootMul k hℓ hζ a b ha hb hab) =
      kummerRootRatioEquiv k hℓ hζ (a * b) hab σ •
        kummerLayerRootMul k hℓ hζ a b ha hb hab := by
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  symm
  exact autEquivRootsOfUnity_smul
    ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
    (X_pow_sub_C_irreducible_of_prime hℓ hab)
    (kummerLayer k hℓ hζ (a * b) hab).1
    (kummerLayerRootMul_pow k hℓ hζ a b ha hb hab)
    σ

end LocalFieldBasics
