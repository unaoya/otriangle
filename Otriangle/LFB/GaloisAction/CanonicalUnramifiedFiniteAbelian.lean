import Otriangle.LFB.Auxiliary.AbelianGaloisAux
import Otriangle.LFB.Extension.UnramifiedLayer

/-!
# Canonical unramified finite abelian layers

This module packages each canonical unramified layer inside the algebraic closure as a finite
abelian intermediate field.

## Main definitions

- `canonicalUnramifiedFiniteAbelian`: the finite abelian intermediate field attached to a
  nonzero canonical unramified degree.
-/

open ValuativeRel
open scoped ValuativeRel IsMulCommutative

noncomputable section

namespace LocalFieldBasics

/-- Package a canonical unramified layer as a finite abelian intermediate field. -/
noncomputable def canonicalUnramifiedFiniteAbelian
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    FiniteAbelianIntermediateField k (AlgebraicClosure k) := by
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let Q := canonicalUnramifiedLayer_package (k := k) d
  letI : ValuativeRel U := Q.valuativeRel
  letI : TopologicalSpace U := Q.topologicalSpace
  letI : IsNonarchimedeanLocalField U := Q.localField
  letI : FiniteDimensional k U := Q.finiteDimensional
  letI : IsGalois k U := Q.isGalois
  letI : ValuativeExtension k U := Q.valuativeExtension
  let G : FiniteGaloisIntermediateField k (AlgebraicClosure k) :=
    { toIntermediateField := canonicalUnramifiedLayer (k := k) d.val
      finiteDimensional := Q.finiteDimensional
      isGalois := Q.isGalois }
  letI : IsCyclic (U ≃ₐ[k] U) := isCyclic_of_unramified Q.unramified
  letI : IsMulCommutative (U ≃ₐ[k] U) := IsCyclic.isMulCommutative
  let hAb : IsAbelianGalois k U :=
    { is_comm.comm := fun σ τ => mul_comm σ τ }
  exact ⟨G, hAb⟩

end LocalFieldBasics
