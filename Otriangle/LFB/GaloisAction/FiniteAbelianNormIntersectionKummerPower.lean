import Otriangle.LFB.GaloisAction.FiniteArtinKummerQuotientNondegeneracy
import Otriangle.LFB.GaloisAction.NormIntersection

/-!
# Kummer powers in the finite abelian norm intersection

This module proves that a finite abelian universal norm is an `ℓ`-th power when the
p-adic local field contains a primitive `ℓ`-th root of unity.

## Main results

* `mem_powMonoidHom_range_of_mem_finiteAbelianNormIntersection`
-/

noncomputable section

namespace LocalFieldBasics

universe u

/-- In a p-adic local field containing a primitive `ℓ`-th root of unity, every finite
abelian universal norm is an `ℓ`-th power.

Proved by combining:
* universal norm membership at the nonpower Kummer layer;
* `finiteLayerArtinHom_ker`;
* canonical evaluation of the quotient Artin--Kummer pairing;
* right nondegeneracy of that pairing;
* `QuotientGroup.eq_one_iff`. -/
theorem mem_powMonoidHom_range_of_mem_finiteAbelianNormIntersection
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (x : kˣ) (hx : x ∈ finiteAbelianNormIntersection k) :
    x ∈ (powMonoidHom ℓ : kˣ →* kˣ).range := by
  apply (QuotientGroup.eq_one_iff x).1
  apply finiteArtinKummerQuotientPairingOfCoeff_right_nondegenerate
    (ULift.{u} ℤ) p hℓ hζ
  intro q
  induction q using QuotientGroup.induction_on with
  | _ a =>
    change
      finiteArtinKummerQuotientPairingOfCoeff (ULift.{u} ℤ) p hℓ hζ
          ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) a)
          ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) x) = 1
    rw [finiteArtinKummerQuotientPairingOfCoeff_mk_mk]
    change totalFiniteArtinKummerCharacterOfCoeff (ULift.{u} ℤ) p hℓ hζ a x = 1
    by_cases ha : ∀ y : k, y ^ ℓ ≠ (a : k)
    · rw [totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow
        (ULift.{u} ℤ) p hℓ hζ a ha]
      have hxNorm :=
        (mem_finiteAbelianNormIntersection_iff k x).1 hx
          (kummerLayer k hℓ hζ a ha)
      have hxKer :
          x ∈ (finiteLayerArtinHomOfCoeff (ULift.{u} ℤ) (k := k) p
            (kummerLayer k hℓ hζ a ha)).ker := by
        rw [finiteLayerArtinHomOfCoeff_ker (ULift.{u} ℤ) (k := k) p
          (kummerLayer k hℓ hζ a ha)]
        exact hxNorm
      have hxArtin :
          finiteLayerArtinHomOfCoeff (ULift.{u} ℤ) (k := k) p
              (kummerLayer k hℓ hζ a ha) x = 1 := hxKer
      change
        (kummerRootRatioEquiv k hℓ hζ a ha).toMonoidHom
            (finiteLayerArtinHomOfCoeff (ULift.{u} ℤ) (k := k) p
              (kummerLayer k hℓ hζ a ha) x) = 1
      rw [hxArtin, map_one]
    · have hyExists : ∃ y : k, y ^ ℓ = (a : k) := by
        simpa only [not_forall, not_ne_iff] using ha
      rcases hyExists with ⟨y, hy⟩
      rw [totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow
        (ULift.{u} ℤ) p hℓ hζ a y hy]
      rfl

end LocalFieldBasics
