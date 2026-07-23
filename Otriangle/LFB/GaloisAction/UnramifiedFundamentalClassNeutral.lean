import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClass
import Otriangle.LFB.GaloisAction.UnramifiedUnitsOrdIso

/-!
# A characteristic-neutral explicit unramified fundamental class

The Frobenius-normalized integral Bockstein class has additive order equal to the degree of an
unramified finite Galois extension.  Transporting it through the characteristic-neutral valuation
Tate isomorphism gives an explicit degree-two fundamental class in the multiplicative-group
representation, with the same order.

## Main results

* `explicitUnramifiedFundamentalClass_of_unramified`: the explicit unramified fundamental class.
* `addOrderOf_explicitUnramifiedFundamentalClass_of_unramified`: its additive order is the
  extension degree.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits

noncomputable section

namespace LocalFieldBasics

variable {k U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The explicit Frobenius-normalized unramified fundamental class, defined without any
mixed-characteristic hypothesis by transporting the integral Bockstein class through valuation. -/
noncomputable def explicitUnramifiedFundamentalClass_of_unramified
    (hU : IsUnramifiedLocalExt k U) :
    ↥(tateCohomology (galUnits k U) 2) :=
  (tateUnitsOrdIso_of_unramified hU 2).inv (unramifiedBocksteinIntegralClass hU)

/-- The characteristic-neutral explicit unramified fundamental class has additive order exactly
the degree of the extension. -/
theorem addOrderOf_explicitUnramifiedFundamentalClass_of_unramified
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (explicitUnramifiedFundamentalClass_of_unramified hU) = Module.finrank k U := by
  change addOrderOf
    ((tateUnitsOrdIso_of_unramified hU 2).inv (unramifiedBocksteinIntegralClass hU)) =
      Module.finrank k U
  calc
    _ = addOrderOf (unramifiedBocksteinIntegralClass hU) :=
      ((tateUnitsOrdIso_of_unramified hU 2).symm.toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = Module.finrank k U := addOrderOf_unramifiedBocksteinIntegralClass hU

end LocalFieldBasics
