import Otriangle.LFB.GaloisAction.HigherUnitFiltration
import Otriangle.LFB.Tate.TateTransport

/-!
# Degree-zero Tate vanishing for the pulled-back residue additive representation

For an unramified finite Galois extension of local fields, this module transports the known
degree-zero Tate vanishing of the additive residue-field representation first across restriction
of scalars to `ℤ`, and then across the equivalence between the local and residue Galois groups.
-/

open CategoryTheory.Limits
open ValuativeRel IsLocalRing
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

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
  let A : Rep 𝓀[k] (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
    ResidueCohomology.residueAddRep (F := 𝓀[k]) (F' := 𝓀[L])
  let B : Rep ℤ (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
    Rep.ofAlgebraAut 𝓀[k] 𝓀[L]
  have hA : IsZero (tateCohomology A 0) :=
    ResidueCohomology.isZero_tateH0_residueAdd
  have hB : IsZero (tateCohomology B 0) := by
    refine isZero_tate_restrictScalars A B (AddEquiv.refl 𝓀[L]) ?_ 0 hA
    intro σ x
    rfl
  let M : Rep ℤ (L ≃ₐ[k] L) := galResidueAddRep k L
  let e : tateCohomology M 0 ≅ tateCohomology B 0 :=
    tateIsoOfMulEquiv M B (residueGalEquiv k L h)
      (LinearEquiv.refl ℤ 𝓀[L]) (by intro σ x; rfl) 0
  exact hB.of_iso e

end LocalFieldBasics
