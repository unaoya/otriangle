import Otriangle.LFB.GaloisAction.HigherUnitFiltration
import Otriangle.LFB.Tate.TateTransport

/-!
# Degree-zero Tate vanishing for the pulled-back residue additive representation

For an unramified finite Galois extension of local fields, this module transports the known
degree-zero Tate vanishing of the additive residue-field representation first across restriction
of scalars to `ℤ`, and then across the equivalence between the local and residue Galois groups.

Tate cohomology forces the coefficient ring and the group into a single universe, so the
integral form `galResidueAddRep` is available only for local fields in `Type 0`.  The
residue-field coefficients of `galResidueAddRepGeneral` live in the same universe as the local
fields themselves, so the general form is stated for a base field in an arbitrary universe and
the integral form is deduced from it by restriction of scalars.
-/

open CategoryTheory.Limits
open ValuativeRel IsLocalRing
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The additive residue-field representation with residue-field coefficients, pulled back to
`Gal(L/k)` along `residueGalHom`.

This is `galResidueAddRep` before restriction of scalars to `ℤ`; keeping the coefficients in
`𝓀[k]` places them in the same universe as the Galois group, so Tate cohomology is available for
a base field in any universe. -/
abbrev galResidueAddRepGeneral (k L : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [ValuativeExtension k L] : Rep 𝓀[k] (L ≃ₐ[k] L) :=
  Rep.res (residueGalHom k L) (ResidueCohomology.residueAddRep (F := 𝓀[k]) (F' := 𝓀[L]))

/-- The additive residue-field representation with residue-field coefficients, pulled back to
`Gal(L/k)`, has vanishing degree-zero Tate cohomology for an unramified local extension.

The proof transports the vanishing for the residue Galois group along `residueGalEquiv`. -/
theorem isZero_tateH0_galResidueAddGeneral
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galResidueAddRepGeneral k L) 0) := by
  let A : Rep 𝓀[k] (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
    ResidueCohomology.residueAddRep (F := 𝓀[k]) (F' := 𝓀[L])
  have hA : IsZero (tateCohomology A 0) :=
    ResidueCohomology.isZero_tateH0_residueAdd
  let M : Rep 𝓀[k] (L ≃ₐ[k] L) := galResidueAddRepGeneral k L
  let e : tateCohomology M 0 ≅ tateCohomology A 0 :=
    tateIsoOfMulEquiv M A (residueGalEquiv k L h)
      (LinearEquiv.refl 𝓀[k] 𝓀[L]) (by intro σ x; rfl) 0
  exact hA.of_iso e

/-- The additive residue-field representation pulled back to `Gal(L/k)` has vanishing
degree-zero Tate cohomology for an unramified local extension.

The proof restricts the coefficient ring of the usual residue representation from `𝓀[k]` to
`ℤ`, then transports Tate cohomology along `residueGalEquiv`. -/
theorem isZero_tateH0_galResidueAdd
    {k L : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galResidueAddRep k L) 0) := by
  refine isZero_tate_restrictScalars (galResidueAddRepGeneral k L) (galResidueAddRep k L)
    (AddEquiv.refl 𝓀[L]) ?_ 0 (isZero_tateH0_galResidueAddGeneral h)
  intro σ x
  rfl

end LocalFieldBasics
