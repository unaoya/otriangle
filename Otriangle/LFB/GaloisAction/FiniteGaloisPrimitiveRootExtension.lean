import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite Galois extensions containing primitive roots

This file constructs a finite Galois intermediate field of an algebraic closure containing a
primitive root of a prescribed prime order.

## Main results

- `LocalFieldBasics.exists_finiteGaloisIntermediateField_isPrimitiveRoot`: a characteristic-zero
  field has a finite Galois intermediate field in its algebraic closure containing a primitive
  root of any prescribed prime order.
-/

noncomputable section

namespace LocalFieldBasics

/-- Inside the algebraic closure of a characteristic-zero field, there is a finite Galois
intermediate field containing a primitive root of any prescribed prime order.

Constructed by combining:
- the enough-roots instance for an algebraic closure;
- `HasEnoughRootsOfUnity.exists_primitiveRoot`;
- `FiniteGaloisIntermediateField.adjoin`;
- `FiniteGaloisIntermediateField.subset_adjoin`;
- `IsPrimitiveRoot.coe_submonoidClass_iff`. -/
theorem exists_finiteGaloisIntermediateField_isPrimitiveRoot
    (k : Type*) [Field k] [CharZero k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ G : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      ∃ ζ : G.1, IsPrimitiveRoot ζ ℓ := by
  letI : NeZero (ℓ : k) := ⟨Nat.cast_ne_zero.mpr hℓ.ne_zero⟩
  obtain ⟨ξ, hξ⟩ :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) ℓ
  let G : FiniteGaloisIntermediateField k (AlgebraicClosure k) :=
    FiniteGaloisIntermediateField.adjoin k
      ({ξ} : Set (AlgebraicClosure k))
  have hξG : ξ ∈ G.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin k _ (Set.mem_singleton ξ)
  refine ⟨G, ⟨ξ, hξG⟩, ?_⟩
  exact IsPrimitiveRoot.coe_submonoidClass_iff.mp hξ

end LocalFieldBasics
