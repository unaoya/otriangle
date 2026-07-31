import Otriangle.LFB.GaloisAction.KummerLayerPowerShift
import Otriangle.LFB.GaloisAction.FiniteArtinKummerMultiplicativity

/-!
# Power shifts of finite Artin--Kummer characters

This module compares finite Artin--Kummer characters whose radicands differ
by an `ℓ`-th power.

## Main results

- `finiteArtinKummerCharacter_mul_pow_apply`: a power shift of the radicand
  leaves each finite Artin--Kummer character value unchanged.
-/

noncomputable section

namespace LocalFieldBasics

/-- Multiplying a nonpower radicand by an `ℓ`-th power leaves the value of its
finite Artin--Kummer character unchanged at every unit.

Proved by combining:
- `kummerLayer_mul_pow_carrier_eq` to include the shifted chosen root in the
  original Kummer layer;
- `finiteLayerArtinHom_apply_of_le` for compatibility of finite Artin actions
  along that inclusion;
- `kummerRootRatio_apply_root` for the shifted chosen-root action and
  `autEquivRootsOfUnity_smul` for the corresponding root of the original
  radicand;
- algebra-map injectivity and cancellation of the nonzero root. -/
theorem finiteArtinKummerCharacter_mul_pow_apply
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a c x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (hac : ∀ y : k, y ^ ℓ ≠ ((a * c ^ ℓ : kˣ) : k)) :
    finiteArtinKummerCharacter p hℓ hζ (a * c ^ ℓ) hac x =
      finiteArtinKummerCharacter p hℓ hζ a ha x := by
  apply Subtype.ext
  apply Units.ext
  let Eac := kummerLayer k hℓ hζ (a * c ^ ℓ) hac
  let Ea := kummerLayer k hℓ hζ a ha
  have hcarrier :
      ((Eac.1 : IntermediateField k (AlgebraicClosure k))) =
        ((Ea.1 : IntermediateField k (AlgebraicClosure k))) := by
    simpa [Eac, Ea] using
      kummerLayer_mul_pow_carrier_eq k hℓ hζ a c ha hac
  have hle : Eac ≤ Ea := by
    exact hcarrier.le
  let rac : Eac.1 := kummerLayerRoot k hℓ hζ (a * c ^ ℓ) hac
  let racA : Ea.1 := (Subsemiring.inclusion hle) rac
  let r : Ea.1 := racA * algebraMap k Ea.1 ((c : k)⁻¹)
  have hrac_pow :
      rac ^ ℓ = algebraMap k Eac.1 (((a * c ^ ℓ : kˣ) : k)) := by
    simpa [rac, Eac] using
      kummerLayerRoot_pow k hℓ hζ (a * c ^ ℓ) hac
  have hracA_pow :
      racA ^ ℓ = algebraMap k Ea.1 (((a * c ^ ℓ : kˣ) : k)) := by
    calc
      racA ^ ℓ = (Subsemiring.inclusion hle) (rac ^ ℓ) := by
        change ((Subsemiring.inclusion hle) rac) ^ ℓ = _
        rw [map_pow]
      _ = (Subsemiring.inclusion hle)
          (algebraMap k Eac.1 (((a * c ^ ℓ : kˣ) : k))) := by
        exact congrArg (Subsemiring.inclusion hle) hrac_pow
      _ = algebraMap k Ea.1 (((a * c ^ ℓ : kˣ) : k)) := by
        apply Subtype.ext
        rfl
  have hrpow : r ^ ℓ = algebraMap k Ea.1 (a : k) := by
    change (racA * algebraMap k Ea.1 ((c : k)⁻¹)) ^ ℓ =
      algebraMap k Ea.1 (a : k)
    rw [mul_pow, hracA_pow, ← map_pow]
    apply Subtype.ext
    simp
  have hr_ne : r ≠ 0 := by
    have hmap : algebraMap k Ea.1 (a : k) ≠ 0 := by
      simp
    intro hr_zero
    apply hmap
    rw [← hrpow, hr_zero, zero_pow hℓ.ne_zero]
  let sigmaAC := finiteLayerArtinHom (k := k) p Eac x
  let sigmaA := finiteLayerArtinHom (k := k) p Ea x
  let chiAC := finiteArtinKummerCharacter p hℓ hζ (a * c ^ ℓ) hac x
  let chiA := finiteArtinKummerCharacter p hℓ hζ a ha x
  have hactAC : sigmaAC rac = chiAC • rac := by
    simpa [sigmaAC, rac, chiAC, Eac, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_root k hℓ hζ (a * c ^ ℓ) hac
        (finiteLayerArtinHom (k := k) p Eac x)
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hactA : sigmaA r = chiA • r := by
    change (finiteLayerArtinHom (k := k) p Ea x) r =
      (autEquivRootsOfUnity
        ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
        (X_pow_sub_C_irreducible_of_prime hℓ ha) Ea.1
          (finiteLayerArtinHom (k := k) p Ea x)) • r
    exact (autEquivRootsOfUnity_smul
      ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
      (X_pow_sub_C_irreducible_of_prime hℓ ha)
      Ea.1 hrpow (finiteLayerArtinHom (k := k) p Ea x)).symm
  have hcompat :
      sigmaA racA = (Subsemiring.inclusion hle) (sigmaAC rac) := by
    simpa [sigmaA, sigmaAC, racA] using
      finiteLayerArtinHom_apply_of_le p hle x rac
  have hbase :
      sigmaA (algebraMap k Ea.1 ((c : k)⁻¹)) =
        algebraMap k Ea.1 ((c : k)⁻¹) := by
    exact (finiteLayerArtinHom (k := k) p Ea x).commutes ((c : k)⁻¹)
  have hactShiftA : sigmaA r = chiAC • r := by
    calc
      sigmaA r = sigmaA racA *
          sigmaA (algebraMap k Ea.1 ((c : k)⁻¹)) := by
        change sigmaA (racA * algebraMap k Ea.1 ((c : k)⁻¹)) = _
        rw [map_mul]
      _ = (Subsemiring.inclusion hle) (sigmaAC rac) *
          algebraMap k Ea.1 ((c : k)⁻¹) := by
        rw [hcompat, hbase]
      _ = (Subsemiring.inclusion hle) (chiAC • rac) *
          algebraMap k Ea.1 ((c : k)⁻¹) := by
        rw [hactAC]
      _ = chiAC • r := by
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def, map_mul]
        have hscalar :
            (Subsemiring.inclusion hle)
                (algebraMap k Eac.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k)) =
              algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) := by
          apply Subtype.ext
          rfl
        rw [hscalar]
        change _ * racA * _ = _ * (racA * _)
        rw [mul_assoc]
  have hleft :
      algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) * r =
        sigmaA r := by
    calc
      algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) * r =
          chiAC • r := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
      _ = sigmaA r := hactShiftA.symm
  have hright :
      algebraMap k Ea.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * r =
        sigmaA r := by
    calc
      algebraMap k Ea.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * r =
          chiA • r := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
      _ = sigmaA r := hactA.symm
  refine (algebraMap k Ea.1).injective ?_
  apply mul_right_cancel₀ hr_ne
  exact hleft.trans hright.symm

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- Multiplying a nonpower radicand by an `ℓ`-th power leaves the value of its
finite Artin--Kummer character unchanged at every unit.

Proved by combining:
- `kummerLayer_mul_pow_carrier_eq` to include the shifted chosen root in the
  original Kummer layer;
- `finiteLayerArtinHomOfCoeff_apply_of_le R` for compatibility of finite Artin actions
  along that inclusion;
- `kummerRootRatio_apply_root` for the shifted chosen-root action and
  `autEquivRootsOfUnity_smul` for the corresponding root of the original
  radicand;
- algebra-map injectivity and cancellation of the nonzero root. -/
theorem finiteArtinKummerCharacterOfCoeff_mul_pow_apply
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a c x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (hac : ∀ y : k, y ^ ℓ ≠ ((a * c ^ ℓ : kˣ) : k)) :
    finiteArtinKummerCharacterOfCoeff R p hℓ hζ (a * c ^ ℓ) hac x =
      finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x := by
  apply Subtype.ext
  apply Units.ext
  let Eac := kummerLayer k hℓ hζ (a * c ^ ℓ) hac
  let Ea := kummerLayer k hℓ hζ a ha
  have hcarrier :
      ((Eac.1 : IntermediateField k (AlgebraicClosure k))) =
        ((Ea.1 : IntermediateField k (AlgebraicClosure k))) := by
    simpa [Eac, Ea] using
      kummerLayer_mul_pow_carrier_eq k hℓ hζ a c ha hac
  have hle : Eac ≤ Ea := by
    exact hcarrier.le
  let rac : Eac.1 := kummerLayerRoot k hℓ hζ (a * c ^ ℓ) hac
  let racA : Ea.1 := (Subsemiring.inclusion hle) rac
  let r : Ea.1 := racA * algebraMap k Ea.1 ((c : k)⁻¹)
  have hrac_pow :
      rac ^ ℓ = algebraMap k Eac.1 (((a * c ^ ℓ : kˣ) : k)) := by
    simpa [rac, Eac] using
      kummerLayerRoot_pow k hℓ hζ (a * c ^ ℓ) hac
  have hracA_pow :
      racA ^ ℓ = algebraMap k Ea.1 (((a * c ^ ℓ : kˣ) : k)) := by
    calc
      racA ^ ℓ = (Subsemiring.inclusion hle) (rac ^ ℓ) := by
        change ((Subsemiring.inclusion hle) rac) ^ ℓ = _
        rw [map_pow]
      _ = (Subsemiring.inclusion hle)
          (algebraMap k Eac.1 (((a * c ^ ℓ : kˣ) : k))) := by
        exact congrArg (Subsemiring.inclusion hle) hrac_pow
      _ = algebraMap k Ea.1 (((a * c ^ ℓ : kˣ) : k)) := by
        apply Subtype.ext
        rfl
  have hrpow : r ^ ℓ = algebraMap k Ea.1 (a : k) := by
    change (racA * algebraMap k Ea.1 ((c : k)⁻¹)) ^ ℓ =
      algebraMap k Ea.1 (a : k)
    rw [mul_pow, hracA_pow, ← map_pow]
    apply Subtype.ext
    simp
  have hr_ne : r ≠ 0 := by
    have hmap : algebraMap k Ea.1 (a : k) ≠ 0 := by
      simp
    intro hr_zero
    apply hmap
    rw [← hrpow, hr_zero, zero_pow hℓ.ne_zero]
  let sigmaAC := finiteLayerArtinHomOfCoeff R (k := k) p Eac x
  let sigmaA := finiteLayerArtinHomOfCoeff R (k := k) p Ea x
  let chiAC := finiteArtinKummerCharacterOfCoeff R p hℓ hζ (a * c ^ ℓ) hac x
  let chiA := finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x
  have hactAC : sigmaAC rac = chiAC • rac := by
    simpa [sigmaAC, rac, chiAC, Eac, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_root k hℓ hζ (a * c ^ ℓ) hac
        (finiteLayerArtinHomOfCoeff R (k := k) p Eac x)
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hactA : sigmaA r = chiA • r := by
    change (finiteLayerArtinHomOfCoeff R (k := k) p Ea x) r =
      (autEquivRootsOfUnity
        ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
        (X_pow_sub_C_irreducible_of_prime hℓ ha) Ea.1
          (finiteLayerArtinHomOfCoeff R (k := k) p Ea x)) • r
    exact (autEquivRootsOfUnity_smul
      ⟨ζ, (mem_primitiveRoots hℓ.pos).2 hζ⟩
      (X_pow_sub_C_irreducible_of_prime hℓ ha)
      Ea.1 hrpow (finiteLayerArtinHomOfCoeff R (k := k) p Ea x)).symm
  have hcompat :
      sigmaA racA = (Subsemiring.inclusion hle) (sigmaAC rac) := by
    simpa [sigmaA, sigmaAC, racA] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p hle x rac
  have hbase :
      sigmaA (algebraMap k Ea.1 ((c : k)⁻¹)) =
        algebraMap k Ea.1 ((c : k)⁻¹) := by
    exact (finiteLayerArtinHomOfCoeff R (k := k) p Ea x).commutes ((c : k)⁻¹)
  have hactShiftA : sigmaA r = chiAC • r := by
    calc
      sigmaA r = sigmaA racA *
          sigmaA (algebraMap k Ea.1 ((c : k)⁻¹)) := by
        change sigmaA (racA * algebraMap k Ea.1 ((c : k)⁻¹)) = _
        rw [map_mul]
      _ = (Subsemiring.inclusion hle) (sigmaAC rac) *
          algebraMap k Ea.1 ((c : k)⁻¹) := by
        rw [hcompat, hbase]
      _ = (Subsemiring.inclusion hle) (chiAC • rac) *
          algebraMap k Ea.1 ((c : k)⁻¹) := by
        rw [hactAC]
      _ = chiAC • r := by
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def, map_mul]
        have hscalar :
            (Subsemiring.inclusion hle)
                (algebraMap k Eac.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k)) =
              algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) := by
          apply Subtype.ext
          rfl
        rw [hscalar]
        change _ * racA * _ = _ * (racA * _)
        rw [mul_assoc]
  have hleft :
      algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) * r =
        sigmaA r := by
    calc
      algebraMap k Ea.1 (((chiAC : rootsOfUnity ℓ k) : kˣ) : k) * r =
          chiAC • r := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
      _ = sigmaA r := hactShiftA.symm
  have hright :
      algebraMap k Ea.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * r =
        sigmaA r := by
    calc
      algebraMap k Ea.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * r =
          chiA • r := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
      _ = sigmaA r := hactA.symm
  refine (algebraMap k Ea.1).injective ?_
  apply mul_right_cancel₀ hr_ne
  exact hleft.trans hright.symm


end OfCoeff

end LocalFieldBasics
