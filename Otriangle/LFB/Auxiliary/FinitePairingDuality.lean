import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# FinitePairingDuality — finite self-pairings

This module records the finite-cardinality argument that upgrades injectivity in the first
variable of a multiplicative self-pairing to nondegeneracy in the second variable.
-/

namespace LocalFieldBasics

/-- An injective homomorphism from a finite commutative group to its character group gives a
right-nondegenerate self-pairing when the codomain has enough roots of unity. -/
theorem right_nondegenerate_of_injective_self_pairing
    (G M : Type*) [CommGroup G] [Finite G] [CommMonoid M]
    [HasEnoughRootsOfUnity M (Monoid.exponent G)]
    (β : G →* (G →* Mˣ)) (hβ : Function.Injective β) :
    ∀ b : G, (∀ a : G, β a b = 1) → b = 1 := by
  have hcard : Nat.card G = Nat.card (G →* Mˣ) :=
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G M).symm
  have hβsurj : Function.Surjective β :=
    ((Nat.bijective_iff_injective_and_card β).2 ⟨hβ, hcard⟩).2
  intro b hb
  by_contra hb1
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G M hb1
  obtain ⟨a, ha⟩ := hβsurj φ
  have hpair := hb a
  rw [ha] at hpair
  exact hφ hpair

end LocalFieldBasics
