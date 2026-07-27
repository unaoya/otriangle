import Otriangle.LFB.GaloisAction.ResidueAddTate

/-!
# One-step norm correction in the higher-unit filtration

For an unramified finite Galois extension, an invariant element of the `i`-th higher-unit
representation can be corrected by a representation norm so that the error belongs to the next
filtration stage.
-/

open CategoryTheory Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- An invariant element of `U⁽ⁱ⁾` is congruent modulo `U⁽ⁱ⁺¹⁾` to a representation norm. -/
theorem higherUnit_norm_correction_mod_succ
    (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i)
    (x : higherUnitRep k L i)
    (hx : x ∈ (higherUnitRep k L i).ρ.invariants) :
    ∃ y : higherUnitRep k L i,
      x - (higherUnitRep k L i).norm.hom y ∈
        LinearMap.range (higherUnitInclRepHom k L i).hom.toLinearMap := by
  let f := gradedRepHom h hi
  have hfx : f x ∈ (galResidueAddRep k L).ρ.invariants := by
    intro σ
    rw [← Rep.hom_comm_apply f σ x, hx σ]
  -- Tate cohomology forces the coefficient ring into the universe of the Galois group, so the
  -- degree-zero vanishing is taken with residue-field coefficients; the underlying additive
  -- group, the Galois action and the representation norm are the same as over `ℤ`.
  let x0 : LinearMap.ker
      (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 (galResidueAddRepGeneral k L)).g) :=
    ⟨f x, by
      rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact hfx⟩
  have hsub : Subsingleton (tateCohomology (galResidueAddRepGeneral k L) 0) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_tateH0_galResidueAddGeneral h)
  have hx0 : Rep.TateLowDegree.tateH0π (galResidueAddRepGeneral k L) x0 = 0 :=
    @Subsingleton.elim _ hsub _ _
  have hrange :
      f x ∈ LinearMap.range (galResidueAddRepGeneral k L).norm.hom.toLinearMap := by
    exact (Rep.TateLowDegree.tateH0π_eq_zero_iff (galResidueAddRepGeneral k L) x0).mp hx0
  obtain ⟨b, hb⟩ := hrange
  have hb' : (galResidueAddRep k L).norm.hom b = f x := by
    refine Eq.trans ?_ hb
    change (galResidueAddRep k L).ρ.norm b = (galResidueAddRepGeneral k L).ρ.norm b
    simp only [Representation.norm, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hsurj : Function.Surjective f := by
    rw [← Rep.epi_iff_surjective]
    exact (higherUnitShortComplex_shortExact h hi).epi_g
  obtain ⟨y, hy⟩ := hsurj b
  have herr : f (x - (higherUnitRep k L i).ρ.norm y) = 0 := by
    rw [map_sub, ← Rep.norm_comm_apply f y, hy]
    change f x - (galResidueAddRep k L).norm.hom b = 0
    rw [hb']
    exact sub_self _
  obtain ⟨z, hz⟩ := higherUnitShortComplex_exact_hyp h hi
    (x - (higherUnitRep k L i).ρ.norm y) herr
  refine ⟨y, z, ?_⟩
  apply Additive.toMul.injective
  exact congrArg Additive.toMul hz

end LocalFieldBasics
