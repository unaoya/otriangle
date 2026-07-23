import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Tate cohomology dévissage

This file provides coefficient- and group-independent dévissage lemmas for Tate cohomology.

## Main results

- `TateCohomology.isZero_middle_of_shortExact`: in a short exact sequence of finite-group
  representations, vanishing of Tate cohomology of the two outer terms implies vanishing of the
  middle term in the same degree.
- `TateCohomology.iso_right_of_shortExact`: if the left term vanishes in two consecutive degrees,
  the middle-to-right map induces an isomorphism in the lower degree.
- `TateCohomology.iso_delta_of_shortExact`: if the middle term vanishes in two consecutive
  degrees, the connecting morphism `δ` is an isomorphism (dimension shift).
-/

open CategoryTheory
open CategoryTheory.Limits

namespace TateCohomology

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- If the two outer terms of a short exact sequence of finite-group representations have zero
Tate cohomology in degree `n`, then so does the middle term.

Proved by combining:
- `map_tateComplexFunctor_shortExact`, which sends the short exact sequence to Tate complexes;
- `ShortComplex.ShortExact.homology_exact₂`, which gives exactness at middle homology;
- `ShortComplex.Exact.isZero_X₂`, since both adjacent homology maps have zero source or target. -/
theorem isZero_middle_of_shortExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (h₁ : IsZero (tateCohomology S.X₁ n))
    (h₃ : IsZero (tateCohomology S.X₃ n)) :
    IsZero (tateCohomology S.X₂ n) := by
  exact ((map_tateComplexFunctor_shortExact hS).homology_exact₂ n).isZero_X₂
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- If the left term of a short exact sequence of finite-group representations has zero Tate
cohomology in degrees `n` and `n + 1`, the map from the middle term to the right term induces an
isomorphism on Tate cohomology in degree `n`.

Proved by combining:
- exactness at the middle cohomology group, which makes the induced map a monomorphism;
- exactness before the connecting morphism, which makes the induced map an epimorphism;
- balancedness of `ModuleCat R`. -/
noncomputable def iso_right_of_shortExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (n : ℤ) (h₁ : IsZero (tateCohomology S.X₁ n))
    (h₁' : IsZero (tateCohomology S.X₁ (n + 1))) :
    tateCohomology S.X₂ n ≅ tateCohomology S.X₃ n := by
  let f := (tateCohomologyFunctor (R := R) (G := G) n).map S.g
  haveI : Mono f := ((map_tateComplexFunctor_shortExact hS).homology_exact₂ n).mono_g
    (h₁.eq_of_src _ _)
  haveI : Epi f := (exact₃ hS n).epi_f (h₁'.eq_of_tgt _ _)
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- If the middle term of a short exact sequence of finite-group representations has zero Tate
cohomology in degrees `n` and `n + 1`, the connecting morphism `δ` is an isomorphism
`Ĥⁿ(X₃) ≅ Ĥⁿ⁺¹(X₁)` (dimension shift).

Proved by combining:
- exactness at `Ĥⁿ(X₃)` (`exact₃`), which makes `δ` a monomorphism;
- exactness at `Ĥⁿ⁺¹(X₁)` (`exact₁`), which makes `δ` an epimorphism;
- balancedness of `ModuleCat R`. -/
noncomputable def iso_delta_of_shortExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (n : ℤ) (h₂ : IsZero (tateCohomology S.X₂ n))
    (h₂' : IsZero (tateCohomology S.X₂ (n + 1))) :
    tateCohomology S.X₃ n ≅ tateCohomology S.X₁ (n + 1) := by
  haveI : Mono (δ hS n) := (exact₃ hS n).mono_g (h₂.eq_of_src _ _)
  haveI : Epi (δ hS n) := (exact₁ hS n).epi_f (h₂'.eq_of_tgt _ _)
  letI : IsIso (δ hS n) := isIso_of_mono_of_epi _
  exact asIso (δ hS n)

end TateCohomology
