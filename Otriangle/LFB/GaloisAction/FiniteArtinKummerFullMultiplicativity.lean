import Otriangle.LFB.GaloisAction.FiniteArtinKummerTotal
import Otriangle.LFB.GaloisAction.FiniteArtinKummerPowerShift
import Otriangle.LFB.GaloisAction.FiniteArtinKummerInversion

/-!
# Full multiplicativity of total finite Artin--Kummer characters

This module extends finite Artin--Kummer multiplicativity across the power
branches of the total character and packages the result as a pairing.

## Main results

- `totalFiniteArtinKummerCharacter_mul_apply`: pointwise multiplicativity in
  the radicand for the total finite Artin--Kummer character.
- `totalFiniteArtinKummerPairing`: the total finite Artin--Kummer character,
  bundled as a monoid homomorphism in both variables.
-/

noncomputable section

namespace LocalFieldBasics

/-- The total finite Artin--Kummer character is multiplicative in its radicand
at every unit, including all branches where a radicand is an `ℓ`-th power.

Proved by combining:
- `totalFiniteArtinKummerCharacter_eq_of_not_pow` and
  `totalFiniteArtinKummerCharacter_eq_one_of_pow` for the total-character
  branch evaluators;
- `finiteArtinKummerCharacter_mul_apply_of_not_pow` for three nonpower
  radicands;
- `finiteArtinKummerCharacter_inv_apply` in the mixed product-power branch;
- `finiteArtinKummerCharacter_mul_pow_apply` for power shifts. -/
theorem totalFiniteArtinKummerCharacter_mul_apply
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b x : kˣ) :
    totalFiniteArtinKummerCharacter p hℓ hζ (a * b) x =
      totalFiniteArtinKummerCharacter p hℓ hζ a x *
        totalFiniteArtinKummerCharacter p hℓ hζ b x := by
  classical
  have unitPowWitness (u : kˣ)
      (hu : ¬ ∀ y : k, y ^ ℓ ≠ (u : k)) :
      ∃ c : kˣ, c ^ ℓ = u := by
    have hyExists : ∃ y : k, y ^ ℓ = (u : k) := by
      simpa only [not_forall, not_ne_iff] using hu
    rcases hyExists with ⟨y, hy⟩
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hu0 : (u : k) = 0 := by
        rw [← hy, hy0, zero_pow hℓ.ne_zero]
      exact Units.ne_zero u hu0
    let c : kˣ := Units.mk0 y hy_ne
    refine ⟨c, ?_⟩
    apply Units.ext
    simpa [c] using hy
  have totalMulPow (u c : kˣ) :
      totalFiniteArtinKummerCharacter p hℓ hζ (u * c ^ ℓ) =
        totalFiniteArtinKummerCharacter p hℓ hζ u := by
    by_cases hu : ∀ y : k, y ^ ℓ ≠ (u : k)
    · let huc := (notPow_mul_pow_iff u c).2 hu
      rw [totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ (u * c ^ ℓ) huc,
        totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ u hu]
      apply MonoidHom.ext
      intro y
      exact finiteArtinKummerCharacter_mul_pow_apply p hℓ hζ u c y hu huc
    · have huc : ¬ ∀ y : k, y ^ ℓ ≠ ((u * c ^ ℓ : kˣ) : k) :=
        fun h => hu ((notPow_mul_pow_iff u c).1 h)
      rw [totalFiniteArtinKummerCharacter, dif_neg huc,
        totalFiniteArtinKummerCharacter, dif_neg hu]
  by_cases ha : ∀ y : k, y ^ ℓ ≠ (a : k)
  · by_cases hb : ∀ y : k, y ^ ℓ ≠ (b : k)
    · by_cases hab : ∀ y : k, y ^ ℓ ≠ ((a * b : kˣ) : k)
      · rw [totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ (a * b) hab,
          totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ a ha,
          totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ b hb]
        exact finiteArtinKummerCharacter_mul_apply_of_not_pow
          p hℓ hζ a b x ha hb hab
      · rcases unitPowWitness (a * b) hab with ⟨c, hc⟩
        let haInv := (notPow_inv_iff a).2 ha
        have hbShift : a⁻¹ * c ^ ℓ = b := by
          rw [hc]
          simp
        let hshift := (notPow_mul_pow_iff a⁻¹ c).2 haInv
        have hchiB :
            finiteArtinKummerCharacter p hℓ hζ b hb x =
              finiteArtinKummerCharacter p hℓ hζ a⁻¹ haInv x := by
          simpa only [hbShift] using
            finiteArtinKummerCharacter_mul_pow_apply
              p hℓ hζ a⁻¹ c x haInv hshift
        have hinv := finiteArtinKummerCharacter_inv_apply
          p hℓ hζ a x ha haInv
        have hcField : (c : k) ^ ℓ = ((a * b : kˣ) : k) := by
          exact congrArg (fun z : kˣ ↦ (z : k)) hc
        rw [totalFiniteArtinKummerCharacter_eq_one_of_pow
          p hℓ hζ (a * b) (c : k) hcField,
          totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ a ha,
          totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ b hb,
          hchiB, hinv]
        simp
    · rcases unitPowWitness b hb with ⟨c, hc⟩
      have hcField : (c : k) ^ ℓ = (b : k) := by
        exact congrArg (fun z : kˣ ↦ (z : k)) hc
      have habShift : a * b = a * c ^ ℓ := by
        rw [hc]
      rw [habShift, totalMulPow a c,
        totalFiniteArtinKummerCharacter_eq_one_of_pow
          p hℓ hζ b (c : k) hcField]
      simp
  · rcases unitPowWitness a ha with ⟨c, hc⟩
    have hcField : (c : k) ^ ℓ = (a : k) := by
      exact congrArg (fun z : kˣ ↦ (z : k)) hc
    have habShift : a * b = b * c ^ ℓ := by
      rw [hc]
      exact mul_comm _ _
    rw [habShift, totalMulPow b c,
      totalFiniteArtinKummerCharacter_eq_one_of_pow
        p hℓ hζ a (c : k) hcField]
    simp

/-- The total finite Artin--Kummer character bundled as a monoid homomorphism
from unit radicands to unit characters. -/
noncomputable def totalFiniteArtinKummerPairing
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    kˣ →* (kˣ →* rootsOfUnity ℓ k) where
  toFun := totalFiniteArtinKummerCharacter p hℓ hζ
  map_one' :=
    totalFiniteArtinKummerCharacter_eq_one_of_pow
      p hℓ hζ 1 1 (by simp)
  map_mul' a b := by
    apply MonoidHom.ext
    intro x
    exact totalFiniteArtinKummerCharacter_mul_apply p hℓ hζ a b x

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- The total finite Artin--Kummer character is multiplicative in its radicand
at every unit, including all branches where a radicand is an `ℓ`-th power.

Proved by combining:
- `totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R` and
  `totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R` for the total-character
  branch evaluators;
- `finiteArtinKummerCharacterOfCoeff_mul_apply_of_not_pow R` for three nonpower
  radicands;
- `finiteArtinKummerCharacterOfCoeff_inv_apply R` in the mixed product-power branch;
- `finiteArtinKummerCharacterOfCoeff_mul_pow_apply R` for power shifts. -/
theorem totalFiniteArtinKummerCharacterOfCoeff_mul_apply
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b x : kˣ) :
    totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ (a * b) x =
      totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ a x *
        totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ b x := by
  classical
  have unitPowWitness (u : kˣ)
      (hu : ¬ ∀ y : k, y ^ ℓ ≠ (u : k)) :
      ∃ c : kˣ, c ^ ℓ = u := by
    have hyExists : ∃ y : k, y ^ ℓ = (u : k) := by
      simpa only [not_forall, not_ne_iff] using hu
    rcases hyExists with ⟨y, hy⟩
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hu0 : (u : k) = 0 := by
        rw [← hy, hy0, zero_pow hℓ.ne_zero]
      exact Units.ne_zero u hu0
    let c : kˣ := Units.mk0 y hy_ne
    refine ⟨c, ?_⟩
    apply Units.ext
    simpa [c] using hy
  have totalMulPow (u c : kˣ) :
      totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ (u * c ^ ℓ) =
        totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ u := by
    by_cases hu : ∀ y : k, y ^ ℓ ≠ (u : k)
    · let huc := (notPow_mul_pow_iff u c).2 hu
      rw [totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ (u * c ^ ℓ) huc,
        totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ u hu]
      apply MonoidHom.ext
      intro y
      exact finiteArtinKummerCharacterOfCoeff_mul_pow_apply R p hℓ hζ u c y hu huc
    · have huc : ¬ ∀ y : k, y ^ ℓ ≠ ((u * c ^ ℓ : kˣ) : k) :=
        fun h => hu ((notPow_mul_pow_iff u c).1 h)
      rw [totalFiniteArtinKummerCharacterOfCoeff, dif_neg huc,
        totalFiniteArtinKummerCharacterOfCoeff, dif_neg hu]
  by_cases ha : ∀ y : k, y ^ ℓ ≠ (a : k)
  · by_cases hb : ∀ y : k, y ^ ℓ ≠ (b : k)
    · by_cases hab : ∀ y : k, y ^ ℓ ≠ ((a * b : kˣ) : k)
      · rw [totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ (a * b) hab,
          totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ a ha,
          totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ b hb]
        exact finiteArtinKummerCharacterOfCoeff_mul_apply_of_not_pow R
          p hℓ hζ a b x ha hb hab
      · rcases unitPowWitness (a * b) hab with ⟨c, hc⟩
        let haInv := (notPow_inv_iff a).2 ha
        have hbShift : a⁻¹ * c ^ ℓ = b := by
          rw [hc]
          simp
        let hshift := (notPow_mul_pow_iff a⁻¹ c).2 haInv
        have hchiB :
            finiteArtinKummerCharacterOfCoeff R p hℓ hζ b hb x =
              finiteArtinKummerCharacterOfCoeff R p hℓ hζ a⁻¹ haInv x := by
          simpa only [hbShift] using
            finiteArtinKummerCharacterOfCoeff_mul_pow_apply R
              p hℓ hζ a⁻¹ c x haInv hshift
        have hinv := finiteArtinKummerCharacterOfCoeff_inv_apply R
          p hℓ hζ a x ha haInv
        have hcField : (c : k) ^ ℓ = ((a * b : kˣ) : k) := by
          exact congrArg (fun z : kˣ ↦ (z : k)) hc
        rw [totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R
          p hℓ hζ (a * b) (c : k) hcField,
          totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ a ha,
          totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ b hb,
          hchiB, hinv]
        simp
    · rcases unitPowWitness b hb with ⟨c, hc⟩
      have hcField : (c : k) ^ ℓ = (b : k) := by
        exact congrArg (fun z : kˣ ↦ (z : k)) hc
      have habShift : a * b = a * c ^ ℓ := by
        rw [hc]
      rw [habShift, totalMulPow a c,
        totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R
          p hℓ hζ b (c : k) hcField]
      simp
  · rcases unitPowWitness a ha with ⟨c, hc⟩
    have hcField : (c : k) ^ ℓ = (a : k) := by
      exact congrArg (fun z : kˣ ↦ (z : k)) hc
    have habShift : a * b = b * c ^ ℓ := by
      rw [hc]
      exact mul_comm _ _
    rw [habShift, totalMulPow b c,
      totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R
        p hℓ hζ a (c : k) hcField]
    simp

/-- The total finite Artin--Kummer character bundled as a monoid homomorphism
from unit radicands to unit characters. -/
noncomputable def totalFiniteArtinKummerPairingOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    kˣ →* (kˣ →* rootsOfUnity ℓ k) where
  toFun := totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ
  map_one' :=
    totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R
      p hℓ hζ 1 1 (by simp)
  map_mul' a b := by
    apply MonoidHom.ext
    intro x
    exact totalFiniteArtinKummerCharacterOfCoeff_mul_apply R p hℓ hζ a b x


end OfCoeff

end LocalFieldBasics
