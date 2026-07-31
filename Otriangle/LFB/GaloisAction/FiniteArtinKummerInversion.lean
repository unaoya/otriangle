import Otriangle.LFB.GaloisAction.KummerLayerInversion
import Otriangle.LFB.GaloisAction.FiniteArtinKummerMultiplicativity

/-!
# Inversion of finite Artin--Kummer characters

This module compares the Artin actions on a chosen Kummer root and its inverse
inside a common finite abelian layer.

## Main results

- `finiteArtinKummerCharacter_inv_apply`: the finite Artin--Kummer character
  of an inverse radicand is the inverse character value.
-/

noncomputable section

namespace LocalFieldBasics

/-- For a unit and its inverse that are not `ℓ`-th powers, the finite
Artin--Kummer character evaluated at the inverse radicand is the inverse of the
original character value.

Proved by combining:
- `finiteAbelian_sup` to place both Kummer layers in a common finite abelian
  intermediate field;
- `finiteLayerArtinHom_apply_of_le` to compare finite Artin actions along both
  inclusions;
- `kummerRootRatio_apply_root` and `kummerRootRatio_apply_rootInv` for the two
  root action formulas;
- algebra-map injectivity and nonzero cancellation of the inverse chosen root. -/
theorem finiteArtinKummerCharacter_inv_apply
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) :
    finiteArtinKummerCharacter p hℓ hζ a⁻¹ haInv x =
      (finiteArtinKummerCharacter p hℓ hζ a ha x)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  let Ea := kummerLayer k hℓ hζ a ha
  let Eai := kummerLayer k hℓ hζ a⁻¹ haInv
  let N := (finiteAbelian_sup Ea Eai).1
  have haN : Ea ≤ N := (finiteAbelian_sup Ea Eai).2.1
  have haiN : Eai ≤ N := (finiteAbelian_sup Ea Eai).2.2.1
  let rho : Ea.1 := kummerLayerRoot k hℓ hζ a ha
  have hrho : rho ≠ 0 := by
    have hrho_pow : rho ^ ℓ = algebraMap k Ea.1 (a : k) := by
      simpa [rho, Ea] using kummerLayerRoot_pow k hℓ hζ a ha
    have hmap : algebraMap k Ea.1 (a : k) ≠ 0 := by
      simp
    intro hrho_zero
    apply hmap
    rw [← hrho_pow, hrho_zero, zero_pow hℓ.ne_zero]
  let rhoN : N.1 := (Subsemiring.inclusion haN) rho
  have hrhoN : rhoN ≠ 0 := by
    intro hrhoN_zero
    apply hrho
    apply (Subsemiring.inclusion haN).injective
    change (Subsemiring.inclusion haN) rho = 0 at hrhoN_zero
    simpa only [map_zero] using hrhoN_zero
  have hrhoN_inv : rhoN⁻¹ ≠ 0 := inv_ne_zero hrhoN
  let rhoInv : Eai.1 := kummerLayerRootInv k hℓ hζ a ha haInv
  let rhoInvN : N.1 := (Subsemiring.inclusion haiN) rhoInv
  have hrhoInvN_eq : rhoInvN = rhoN⁻¹ := by
    apply Subtype.ext
    rfl
  let sigmaA := finiteLayerArtinHom (k := k) p Ea x
  let sigmaAi := finiteLayerArtinHom (k := k) p Eai x
  let sigmaN := finiteLayerArtinHom (k := k) p N x
  let chiA := finiteArtinKummerCharacter p hℓ hζ a ha x
  let chiInv := finiteArtinKummerCharacter p hℓ hζ a⁻¹ haInv x
  have hactA : sigmaA rho = chiA • rho := by
    simpa [sigmaA, rho, chiA, Ea, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_root k hℓ hζ a ha
        (finiteLayerArtinHom (k := k) p Ea x)
  have hactInv : sigmaAi rhoInv = chiInv • rhoInv := by
    simpa [sigmaAi, rhoInv, chiInv, Eai, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_rootInv k hℓ hζ a ha haInv
        (finiteLayerArtinHom (k := k) p Eai x)
  have hcompatA :
      sigmaN ((Subsemiring.inclusion haN) rho) =
        (Subsemiring.inclusion haN) (sigmaA rho) := by
    simpa [sigmaN, sigmaA] using
      finiteLayerArtinHom_apply_of_le p haN x rho
  have hcompatInv :
      sigmaN ((Subsemiring.inclusion haiN) rhoInv) =
        (Subsemiring.inclusion haiN) (sigmaAi rhoInv) := by
    simpa [sigmaN, sigmaAi] using
      finiteLayerArtinHom_apply_of_le p haiN x rhoInv
  have hleft :
      algebraMap k N.1 (((chiInv : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
        sigmaN rhoInvN := by
    calc
      algebraMap k N.1 (((chiInv : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
          (Subsemiring.inclusion haiN) (chiInv • rhoInv) := by
            rw [← hrhoInvN_eq]
            apply Subtype.ext
            simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
            rfl
      _ = (Subsemiring.inclusion haiN) (sigmaAi rhoInv) := by
        rw [hactInv]
      _ = sigmaN ((Subsemiring.inclusion haiN) rhoInv) := hcompatInv.symm
      _ = sigmaN rhoInvN := by
        change sigmaN rhoInvN = sigmaN rhoInvN
        rfl
  have hactAN :
      sigmaN rhoN =
        algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN := by
    calc
      sigmaN rhoN = sigmaN ((Subsemiring.inclusion haN) rho) := by rfl
      _ = (Subsemiring.inclusion haN) (sigmaA rho) := hcompatA
      _ = (Subsemiring.inclusion haN) (chiA • rho) := by rw [hactA]
      _ = algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
        rfl
  have hscalarInv :
      algebraMap k N.1
          (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) =
        (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k))⁻¹ := by
    simp
  have hright :
      algebraMap k N.1 (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
        sigmaN rhoInvN := by
    calc
      algebraMap k N.1 (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
          (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k))⁻¹ *
            rhoN⁻¹ := by rw [hscalarInv]
      _ = (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN)⁻¹ := by
        rw [mul_inv]
      _ = (sigmaN rhoN)⁻¹ := by rw [hactAN]
      _ = sigmaN rhoN⁻¹ := by rw [map_inv₀]
      _ = sigmaN rhoInvN := by
        exact congrArg (fun z : N.1 => sigmaN z) hrhoInvN_eq.symm
  refine (algebraMap k N.1).injective ?_
  apply mul_right_cancel₀ hrhoN_inv
  exact hleft.trans hright.symm

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- For a unit and its inverse that are not `ℓ`-th powers, the finite
Artin--Kummer character evaluated at the inverse radicand is the inverse of the
original character value.

Proved by combining:
- `finiteAbelian_sup` to place both Kummer layers in a common finite abelian
  intermediate field;
- `finiteLayerArtinHomOfCoeff_apply_of_le R` to compare finite Artin actions along both
  inclusions;
- `kummerRootRatio_apply_root` and `kummerRootRatio_apply_rootInv` for the two
  root action formulas;
- algebra-map injectivity and nonzero cancellation of the inverse chosen root. -/
theorem finiteArtinKummerCharacterOfCoeff_inv_apply
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (haInv : ∀ y : k, y ^ ℓ ≠ ((a⁻¹ : kˣ) : k)) :
    finiteArtinKummerCharacterOfCoeff R p hℓ hζ a⁻¹ haInv x =
      (finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  let Ea := kummerLayer k hℓ hζ a ha
  let Eai := kummerLayer k hℓ hζ a⁻¹ haInv
  let N := (finiteAbelian_sup Ea Eai).1
  have haN : Ea ≤ N := (finiteAbelian_sup Ea Eai).2.1
  have haiN : Eai ≤ N := (finiteAbelian_sup Ea Eai).2.2.1
  let rho : Ea.1 := kummerLayerRoot k hℓ hζ a ha
  have hrho : rho ≠ 0 := by
    have hrho_pow : rho ^ ℓ = algebraMap k Ea.1 (a : k) := by
      simpa [rho, Ea] using kummerLayerRoot_pow k hℓ hζ a ha
    have hmap : algebraMap k Ea.1 (a : k) ≠ 0 := by
      simp
    intro hrho_zero
    apply hmap
    rw [← hrho_pow, hrho_zero, zero_pow hℓ.ne_zero]
  let rhoN : N.1 := (Subsemiring.inclusion haN) rho
  have hrhoN : rhoN ≠ 0 := by
    intro hrhoN_zero
    apply hrho
    apply (Subsemiring.inclusion haN).injective
    change (Subsemiring.inclusion haN) rho = 0 at hrhoN_zero
    simpa only [map_zero] using hrhoN_zero
  have hrhoN_inv : rhoN⁻¹ ≠ 0 := inv_ne_zero hrhoN
  let rhoInv : Eai.1 := kummerLayerRootInv k hℓ hζ a ha haInv
  let rhoInvN : N.1 := (Subsemiring.inclusion haiN) rhoInv
  have hrhoInvN_eq : rhoInvN = rhoN⁻¹ := by
    apply Subtype.ext
    rfl
  let sigmaA := finiteLayerArtinHomOfCoeff R (k := k) p Ea x
  let sigmaAi := finiteLayerArtinHomOfCoeff R (k := k) p Eai x
  let sigmaN := finiteLayerArtinHomOfCoeff R (k := k) p N x
  let chiA := finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x
  let chiInv := finiteArtinKummerCharacterOfCoeff R p hℓ hζ a⁻¹ haInv x
  have hactA : sigmaA rho = chiA • rho := by
    simpa [sigmaA, rho, chiA, Ea, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_root k hℓ hζ a ha
        (finiteLayerArtinHomOfCoeff R (k := k) p Ea x)
  have hactInv : sigmaAi rhoInv = chiInv • rhoInv := by
    simpa [sigmaAi, rhoInv, chiInv, Eai, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_rootInv k hℓ hζ a ha haInv
        (finiteLayerArtinHomOfCoeff R (k := k) p Eai x)
  have hcompatA :
      sigmaN ((Subsemiring.inclusion haN) rho) =
        (Subsemiring.inclusion haN) (sigmaA rho) := by
    simpa [sigmaN, sigmaA] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p haN x rho
  have hcompatInv :
      sigmaN ((Subsemiring.inclusion haiN) rhoInv) =
        (Subsemiring.inclusion haiN) (sigmaAi rhoInv) := by
    simpa [sigmaN, sigmaAi] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p haiN x rhoInv
  have hleft :
      algebraMap k N.1 (((chiInv : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
        sigmaN rhoInvN := by
    calc
      algebraMap k N.1 (((chiInv : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
          (Subsemiring.inclusion haiN) (chiInv • rhoInv) := by
            rw [← hrhoInvN_eq]
            apply Subtype.ext
            simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
            rfl
      _ = (Subsemiring.inclusion haiN) (sigmaAi rhoInv) := by
        rw [hactInv]
      _ = sigmaN ((Subsemiring.inclusion haiN) rhoInv) := hcompatInv.symm
      _ = sigmaN rhoInvN := by
        change sigmaN rhoInvN = sigmaN rhoInvN
        rfl
  have hactAN :
      sigmaN rhoN =
        algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN := by
    calc
      sigmaN rhoN = sigmaN ((Subsemiring.inclusion haN) rho) := by rfl
      _ = (Subsemiring.inclusion haN) (sigmaA rho) := hcompatA
      _ = (Subsemiring.inclusion haN) (chiA • rho) := by rw [hactA]
      _ = algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN := by
        apply Subtype.ext
        simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
        rfl
  have hscalarInv :
      algebraMap k N.1
          (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) =
        (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k))⁻¹ := by
    simp
  have hright :
      algebraMap k N.1 (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
        sigmaN rhoInvN := by
    calc
      algebraMap k N.1 (((chiA⁻¹ : rootsOfUnity ℓ k) : kˣ) : k) * rhoN⁻¹ =
          (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k))⁻¹ *
            rhoN⁻¹ := by rw [hscalarInv]
      _ = (algebraMap k N.1 (((chiA : rootsOfUnity ℓ k) : kˣ) : k) * rhoN)⁻¹ := by
        rw [mul_inv]
      _ = (sigmaN rhoN)⁻¹ := by rw [hactAN]
      _ = sigmaN rhoN⁻¹ := by rw [map_inv₀]
      _ = sigmaN rhoInvN := by
        exact congrArg (fun z : N.1 => sigmaN z) hrhoInvN_eq.symm
  refine (algebraMap k N.1).injective ?_
  apply mul_right_cancel₀ hrhoN_inv
  exact hleft.trans hright.symm


end OfCoeff

end LocalFieldBasics
