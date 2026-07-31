import Otriangle.LFB.GaloisAction.AbsoluteAbelian
import Otriangle.LFB.GaloisAction.AbsoluteResidueFrobenius
import Otriangle.LFB.GaloisAction.FrobeniusLift

/-!
# Frobenius projection from the topological abelianization

The absolute residue Galois map has commutative target, so it factors continuously through the
topological abelianization of the absolute Galois group.  This file records that factorization,
its pointwise evaluation on the canonical quotient map, and the resulting kernel subgroup.

The codomain here is the absolute Galois group of the residue field.  It is not the discrete
`Multiplicative ℤ` codomain used by the separate IUT reciprocity interface.
-/

open ValuativeRel
open scoped IsMulCommutative ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The universal topological-abelianization lift of the absolute residue Galois map, retained
together with its defining factorization property. -/
private noncomputable def frobProjLift :
    { lift : ContinuousMonoidHom
        (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
        (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) //
      lift.comp topologicalAbelianizationMk = absoluteResidueGalHom (k := k) } := by
  letI : IsMulCommutative
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) :=
    residueAbsoluteGalois_isAbelian (k := k)
  exact topologicalAbelianizationLift (absoluteResidueGalHom (k := k))

/-- The continuous Frobenius projection from the topological abelianization of the absolute
Galois group to the absolute Galois group of the residue field. -/
noncomputable def frobProj :
    ContinuousMonoidHom
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) :=
  (frobProjLift (k := k)).1

/-- Evaluating `frobProj` on the canonical topological-abelianization quotient recovers the
absolute residue Galois map. -/
theorem frobProj_mk
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    frobProj (k := k) (topologicalAbelianizationMk σ) =
      absoluteResidueGalHom (k := k) σ := by
  exact DFunLike.congr_fun (frobProjLift (k := k)).2 σ

/-- An arithmetic Frobenius lift projects through the topological abelianization to the
arithmetic Frobenius of the absolute residue field. -/
theorem frobProj_frobenius (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]] :
    ∃ σ₀ : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
      IsArithFrobAt ↥𝒪[k] σ₀
          (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) ∧
        frobProj (k := k) (topologicalAbelianizationMk σ₀) =
          FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
            (AlgebraicClosure 𝓀[k]) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobAt (p := p) (k := k)
  refine ⟨σ₀, hσ₀, ?_⟩
  rw [frobProj_mk]
  exact absoluteResidueGalHom_isArithFrobAt p σ₀ hσ₀

/-- The inertia subgroup in the topological abelianization, defined as the kernel of the
Frobenius projection. -/
noncomputable def inertiaImage :
    Subgroup (TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
  (frobProj (k := k)).toMonoidHom.ker

/-- The kernel of the Frobenius projection is the inertia subgroup by definition. -/
theorem frobProj_ker :
    (frobProj (k := k)).toMonoidHom.ker = inertiaImage (k := k) :=
  rfl

end LocalFieldBasics
