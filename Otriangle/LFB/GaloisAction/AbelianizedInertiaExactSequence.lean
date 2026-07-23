import Otriangle.LFB.GaloisAction.InertiaExactSequence
import Otriangle.LFB.GaloisAction.FrobeniusProjection

/-!
# The abelianized inertia exact sequence

This file transports the absolute inertia sequence to the topological abelianization.  It
identifies the image of geometric inertia with the kernel of the Frobenius projection, proves
that projection surjective, and packages these maps as a topological short exact sequence.
-/

namespace LocalFieldBasics

noncomputable section

open scoped ValuativeRel

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The image of geometric inertia in the topological abelianization is the kernel of the
Frobenius projection. -/
theorem topologicalAbelianizationMk_map_toGal_range_eq_inertiaImage
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Subgroup.map
        (topologicalAbelianizationMk
          (G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)).toMonoidHom
        (toGal p k).range =
      inertiaImage (k := k) := by
  rw [← absoluteResidueGalHom_ker p]
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    change
      (frobProj (k := k))
        (topologicalAbelianizationMk x) = 1
    rw [frobProj_mk]
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (commutator
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)).topologicalClosure y
    refine ⟨x, ?_, rfl⟩
    change absoluteResidueGalHom (k := k) x = 1
    change
      (frobProj (k := k))
        (topologicalAbelianizationMk x) = 1 at hy
    rwa [frobProj_mk] at hy

/-- The Frobenius projection from the topological abelianization onto the absolute residue
Galois group is surjective. -/
theorem frobProj_surjective
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Function.Surjective (frobProj (k := k)) := by
  intro τ
  obtain ⟨σ, hσ⟩ := absoluteResidueGalHom_surjective (k := k) p τ
  refine ⟨topologicalAbelianizationMk σ, ?_⟩
  rw [frobProj_mk]
  exact hσ

/-- The inclusion of the abelianized inertia image and the Frobenius projection form a short
exact sequence of topological groups. -/
theorem inertiaImage_frobProj_isSES
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    TopologicalGroup.IsSES
      (inertiaImage (k := k)).subtype
      (frobProj (k := k)).toMonoidHom := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  letI : CompactSpace (TopologicalAbelianization G) :=
    QuotientGroup.instCompactSpaceQuotientSubgroup
      (commutator G).topologicalClosure
  have hclosed : IsClosed
      ((inertiaImage (k := k)) :
        Set (TopologicalAbelianization
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))) := by
    change IsClosed ((frobProj (k := k)) ⁻¹' {1})
    exact isClosed_singleton.preimage (frobProj (k := k)).continuous
  refine
    { isClosedEmbedding := Topology.IsClosedEmbedding.subtypeVal hclosed
      isOpenQuotientMap := ?_
      mulExact := ?_ }
  · apply MonoidHom.isOpenQuotientMap_of_isQuotientMap
    apply Topology.IsQuotientMap.of_surjective_continuous
    · intro τ
      obtain ⟨σ, hσ⟩ := absoluteResidueGalHom_surjective (k := k) p τ
      refine ⟨topologicalAbelianizationMk σ, ?_⟩
      change
        (frobProj (k := k)) (topologicalAbelianizationMk σ) = τ
      rw [frobProj_mk]
      exact hσ
    · exact (frobProj (k := k)).continuous
  · rw [MonoidHom.mulExact_iff, Subgroup.range_subtype, frobProj_ker]

end

end LocalFieldBasics
