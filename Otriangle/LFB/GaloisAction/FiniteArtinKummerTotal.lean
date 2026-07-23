import Otriangle.LFB.GaloisAction.FiniteArtinKummer

/-!
# Total finite Artin--Kummer characters

This module extends the finite Artin--Kummer character to every unit by using
the trivial character on prime-power radicands.

## Main results

- `totalFiniteArtinKummerCharacter`: the total finite Artin--Kummer character.
- `totalFiniteArtinKummerCharacter_eq_of_not_pow`: on a nonpower radicand, the
  total character is the existing finite Artin--Kummer character.
- `totalFiniteArtinKummerCharacter_eq_one_of_pow`: on a power radicand, the
  total character is the trivial character.
-/

noncomputable section

namespace LocalFieldBasics

/-- The finite Artin--Kummer character extended to all unit radicands by using
the trivial character when the radicand is an `ℓ`-th power. -/
noncomputable def totalFiniteArtinKummerCharacter
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a : kˣ) : kˣ →* rootsOfUnity ℓ k := by
  classical
  exact if ha : ∀ y : k, y ^ ℓ ≠ (a : k) then
    finiteArtinKummerCharacter p hℓ hζ a ha
  else 1

/-- On a nonpower radicand, the total character is the finite Artin--Kummer
character as a bundled monoid homomorphism.

Proved by combining:
- `dif_pos` to select the nonpower branch;
- proof irrelevance to identify the branch's nonpower proof with `ha`. -/
theorem totalFiniteArtinKummerCharacter_eq_of_not_pow
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a : kˣ) (ha : ∀ y : k, y ^ ℓ ≠ (a : k)) :
    totalFiniteArtinKummerCharacter p hℓ hζ a =
      finiteArtinKummerCharacter p hℓ hζ a ha := by
  rw [totalFiniteArtinKummerCharacter, dif_pos ha]

/-- If a field element has `ℓ`-th power equal to the unit radicand, the total
character is the trivial bundled monoid homomorphism.

Proved by combining:
- the supplied power witness with the negation of the nonpower predicate;
- `dif_neg` to select the trivial branch. -/
theorem totalFiniteArtinKummerCharacter_eq_one_of_pow
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a : kˣ) (c : k) (hc : c ^ ℓ = (a : k)) :
    totalFiniteArtinKummerCharacter p hℓ hζ a = 1 := by
  rw [totalFiniteArtinKummerCharacter,
    dif_neg (fun h => h c hc)]

end LocalFieldBasics
