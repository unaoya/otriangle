import Otriangle.LFB.GaloisAction.KummerLayer
import Otriangle.LFB.GaloisAction.LocalArtinDensity

/-!
# Finite Artin Kummer characters

This file composes finite-layer local Artin reciprocity with Kummer root-ratio coordinates.
-/

noncomputable section

namespace LocalFieldBasics

/-- The finite Artin homomorphism expressed in Kummer root-ratio coordinates. -/
noncomputable def finiteArtinKummerCharacter
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a : kˣ) (ha : ∀ b : k, b ^ ℓ ≠ (a : k)) :
    kˣ →* rootsOfUnity ℓ k :=
  (kummerRootRatioEquiv k hℓ hζ a ha).toMonoidHom.comp
    (finiteLayerArtinHom (k := k) p (kummerLayer k hℓ hζ a ha))

/-- The finite Artin Kummer character is surjective. -/
theorem finiteArtinKummerCharacter_surjective
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a : kˣ) (ha : ∀ b : k, b ^ ℓ ≠ (a : k)) :
    Function.Surjective (finiteArtinKummerCharacter p hℓ hζ a ha) :=
  (kummerRootRatioEquiv k hℓ hζ a ha).surjective.comp
    (finiteLayerArtinHom_surjective p (kummerLayer k hℓ hζ a ha))

end LocalFieldBasics
