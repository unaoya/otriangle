import Otriangle.LFB.GaloisAction.FiniteArtinUnramifiedCoordinate

/-!
# The finite Artin map as a Frobenius power

On a finite unramified abelian extension, the Frobenius-normalized cyclic coordinate determines
the finite Artin map itself.  The resulting formula raises arithmetic Frobenius to the base-field
order, with the sign convention entirely contained in `ordHom`.

## Main result

* `LocalFieldBasics.finiteArtinHom_eq_arithFrobenius_zpow`: the finite Artin map on an unramified
  layer is the corresponding integral power of arithmetic Frobenius.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- On a finite unramified abelian extension, the finite Artin map sends an element to arithmetic
Frobenius raised to its base-field order.  Injectivity of the Frobenius-normalized cyclic
coordinate reduces the formula to `finiteArtinHom_unramifiedGalZMod`. -/
theorem finiteArtinHom_eq_arithFrobenius_zpow
    {K E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (hE : IsUnramifiedLocalExt K E) (x : Kˣ) :
    finiteArtinHom (K := K) (E := E) p x =
      arithFrobenius K E hE ^
        Multiplicative.toAdd (ordHom K x) := by
  apply (unramifiedGalZMod hE).injective
  apply Multiplicative.toAdd.injective
  rw [finiteArtinHom_unramifiedGalZMod p hE x, map_zpow,
    unramifiedGalZMod_frobenius]
  simp

end LocalFieldBasics
