import Otriangle.LFB.GaloisAction.UnramifiedIntegerUnitsTate

/-!
# The valuation Tate isomorphism for an unramified extension

For an unramified finite Galois extension of nonarchimedean local fields, the integer-unit term in
the valuation short exact sequence is Tate-acyclic.  The induced map from multiplicative units to
the trivial integer representation is therefore an isomorphism in every integral Tate degree.

## Main results

* `tateUnitsOrdIso_of_unramified`: the canonical Tate isomorphism induced by normalized valuation.
-/

open CategoryTheory Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Normalized valuation induces a canonical Tate-cohomology isomorphism in every integral degree
for an unramified finite Galois extension. -/
noncomputable def tateUnitsOrdIso_of_unramified
    {k L : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    tateCohomology (galUnits k L) n ≅
      tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) n :=
  TateCohomology.iso_right_of_shortExact (valShortComplex_shortExact k L) n
    (isZero_tate_integerUnits_of_unramified h n)
    (isZero_tate_integerUnits_of_unramified h (n + 1))

end LocalFieldBasics
