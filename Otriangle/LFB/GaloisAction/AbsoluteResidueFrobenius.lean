import Otriangle.LFB.GaloisAction.AbsoluteResidue

/-!
# Arithmetic Frobenius under the absolute residue map

This file packages the finite-coordinate Frobenius calculation from
LocalFieldBasics.absoluteResidueGalHomToLimit_proj_isArithFrobAt as an equality in the absolute
Galois group of the residue field. It is separated from AbsoluteResidue.lean so that the
intermediate-field subobject definitions used here retain their imported opacity.
-/

open ValuativeRel CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- An arithmetic Frobenius lift maps to the arithmetic Frobenius of the absolute residue field. -/
theorem absoluteResidueGalHom_isArithFrobAt
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : IsArithFrobAt ↥𝒪[k] σ
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) :
    absoluteResidueGalHom (k := k) σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
        (AlgebraicClosure 𝓀[k]) := by
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let e := InfiniteGalois.continuousMulEquivToLimit
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k]
    (AlgebraicClosure 𝓀[k])
  apply e.injective
  apply ProfiniteGrp.limit_ext
  intro E
  change ((e (absoluteResidueGalHom (k := k) σ)).1 E) = ((e Φ).1 E)
  change ((e (e.symm ((limit.isoLimitCone t).hom.hom
    (absoluteResidueGalHomToLimit (k := k) σ)))).1 E) = _
  rw [e.apply_symm_apply]
  change (ConcreteCategory.hom
      ((limit.isoLimitCone t).hom ≫ t.cone.π.app E))
        (absoluteResidueGalHomToLimit (k := k) σ) = _
  rw [limit.isoLimitCone_hom_π]
  rw [absoluteResidueGalHomToLimit_proj_isArithFrobAt p E.unop σ hσ]
  have he : e Φ = (InfiniteGalois.algEquivToLimit 𝓀[k]
      (AlgebraicClosure 𝓀[k])) Φ := rfl
  rw [he]
  have hcoord :
      (((InfiniteGalois.algEquivToLimit 𝓀[k]
          (AlgebraicClosure 𝓀[k])) Φ).val E :
        E.unop ≃ₐ[𝓀[k]] E.unop) =
        (AlgEquiv.restrictNormalHom E.unop) Φ := rfl
  rw [hcoord]
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply]
  dsimp only [Φ]
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  rfl

end LocalFieldBasics
