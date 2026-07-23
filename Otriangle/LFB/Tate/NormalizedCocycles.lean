import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Normalized degree-two cocycle representatives

This module gives the elementary normalization of an ordinary degree-two group-cohomology
representative at the identity pair.  It is independent of finiteness assumptions and of the
Akizuki--Witt construction.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every ordinary degree-two group-cohomology class has a cocycle representative normalized at
the identity pair. -/
theorem normalizedH2Representative_exists
    {R G : Type u} [CommRing R] [Group G] (A : Rep R G)
    (u : groupCohomology.H2 A) :
    ∃ c : groupCohomology.cocycles₂ A,
      groupCohomology.H2π A c = u ∧ c (1, 1) = 0 := by
  letI : Module R A := A.hV2
  have hsurj : Function.Surjective (groupCohomology.H2π A) :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H2π A)).mp (by infer_instance)
  obtain ⟨c, rfl⟩ := hsurj u
  let β : G → A := fun _ => c (1, 1)
  let b : groupCohomology.cocycles₂ A :=
    ⟨(groupCohomology.d₁₂ A).hom β,
      groupCohomology.d₁₂_apply_mem_cocycles₂ (A := A) β⟩
  refine ⟨c - b, ?_, ?_⟩
  · apply (groupCohomology.H2π_eq_iff (c - b) c).2
    rw [groupCohomology.coboundaries₂]
    refine ⟨-β, ?_⟩
    funext gh
    change (groupCohomology.d₁₂ A).hom (-β) gh =
      (c - b : groupCohomology.cocycles₂ A) gh - c gh
    simp only [map_neg]
    change -((groupCohomology.d₁₂ A).hom β gh) =
      (c gh - (groupCohomology.d₁₂ A).hom β gh) - c gh
    abel
  · change c (1, 1) - (groupCohomology.d₁₂ A).hom β (1, 1) = 0
    simp [groupCohomology.d₁₂_hom_apply, β]

end LocalFieldBasics
