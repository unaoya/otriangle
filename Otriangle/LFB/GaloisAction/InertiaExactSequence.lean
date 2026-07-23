import Otriangle.LFB.GaloisAction.AbsoluteResidueKernel
import Otriangle.LFB.GaloisAction.AbsoluteResidueQuotient
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Algebra.Group.Extension

/-!
# The inertia kernel sequence

This file packages the already established identification of the kernel of the absolute residue
Galois map with the image of the P-adic inertia group.  It records injectivity of the inclusion,
exactness at the absolute Galois group, and triviality of the composite.  Surjectivity of the
absolute residue map is deliberately left to the unramified-quotient construction.
-/

namespace LocalFieldBasics

noncomputable section

open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-- The P-adic inertia homomorphism into the absolute Galois group is injective. -/
theorem toGal_injective : Function.Injective (toGal p k) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact hxy

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- The image of the P-adic inertia group is the kernel of the absolute residue Galois map. -/
theorem toGal_range_eq_absoluteResidueGalHom_ker :
    (toGal p k).range =
      (absoluteResidueGalHom (k := k)).toMonoidHom.ker :=
  (absoluteResidueGalHom_ker p).symm

/-- Exactness of inertia and the absolute residue map at the absolute Galois group.

`Function.Exact` is zero-based, so its distinguished point is supplied explicitly as the
multiplicative identity of the target group. -/
theorem toGal_absoluteResidueGalHom_exact :
    @Function.Exact _ _ _ (toGal p k)
      (absoluteResidueGalHom (k := k)).toMonoidHom ⟨1⟩ := by
  intro σ
  change σ ∈ (absoluteResidueGalHom (k := k)).toMonoidHom.ker ↔
    σ ∈ Set.range (toGal p k)
  rw [absoluteResidueGalHom_ker p]
  exact MonoidHom.mem_range

/-- The additive-type-synonym form of exactness, using the standard zero on `Additive` groups. -/
theorem toGal_absoluteResidueGalHom_exact_additive :
    Function.Exact (toGal p k).toAdditive
      (absoluteResidueGalHom (k := k)).toMonoidHom.toAdditive := by
  intro σ
  change absoluteResidueGalHom (k := k) σ.toMul = 1 ↔
    σ ∈ Set.range (toGal p k).toAdditive
  constructor
  · intro hσ
    have hrange : σ.toMul ∈ (toGal p k).range := by
      rw [← absoluteResidueGalHom_ker p]
      exact MonoidHom.mem_ker.mpr hσ
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp hrange
    refine ⟨Additive.ofMul x, ?_⟩
    apply Additive.toMul.injective
    exact hx
  · rintro ⟨x, hx⟩
    have hrange : σ.toMul ∈ (toGal p k).range := by
      refine MonoidHom.mem_range.mpr ⟨x.toMul, ?_⟩
      exact congrArg Additive.toMul hx
    rw [← absoluteResidueGalHom_ker p] at hrange
    exact MonoidHom.mem_ker.mp hrange

/-- The composite of the inertia inclusion with the absolute residue Galois map is trivial. -/
theorem absoluteResidueGalHom_comp_toGal :
    (absoluteResidueGalHom (k := k)).toMonoidHom.comp (toGal p k) = 1 := by
  apply MonoidHom.ext
  intro x
  change absoluteResidueGalHom (k := k) (toGal p k x) = 1
  exact absoluteResidueGalHom_eq_one_of_mem_toGal_range p _
    (MonoidHom.mem_range.mpr ⟨x, rfl⟩)

/-- The inertia inclusion and absolute residue map form a short exact sequence of
topological groups. -/
theorem toGal_absoluteResidueGalHom_isSES :
    TopologicalGroup.IsSES (toGal p k)
      (absoluteResidueGalHom (k := k)).toMonoidHom := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  refine
    { isClosedEmbedding := ?_
      isOpenQuotientMap := ?_
      mulExact := ?_ }
  · refine ⟨⟨?_, toGal_injective p⟩, ?_⟩
    · change Topology.IsInducing
        (fun x : ↥(ValuationSubring.inertiaSubgroup k
          (algClosureValuationSubring p k)) => x.1.1)
      exact Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    · change IsClosed (toGal p k).range.carrier
      rw [toGal_range_eq_absoluteResidueGalHom_ker p]
      exact isClosed_singleton.preimage
        (absoluteResidueGalHom (k := k)).continuous
  · apply MonoidHom.isOpenQuotientMap_of_isQuotientMap
    apply Topology.IsQuotientMap.of_surjective_continuous
    · exact absoluteResidueGalHom_surjective p
    · exact (absoluteResidueGalHom (k := k)).continuous
  · rw [MonoidHom.mulExact_iff,
      toGal_range_eq_absoluteResidueGalHom_ker p]

/-- The inertia sequence as a short exact sequence of groups

`1 → Iₖ → Gₖ → G_{𝓀[k]} → 1`.
-/
noncomputable def absoluteResidueGroupExtension :
    GroupExtension
      ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k))
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) where
  inl := toGal p k
  rightHom := (absoluteResidueGalHom (k := k)).toMonoidHom
  inl_injective := toGal_injective p
  range_inl_eq_ker_rightHom := toGal_range_eq_absoluteResidueGalHom_ker p
  rightHom_surjective := absoluteResidueGalHom_surjective p

end

end LocalFieldBasics
