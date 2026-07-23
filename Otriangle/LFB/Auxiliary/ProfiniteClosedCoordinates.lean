import Mathlib.Topology.Category.Profinite.CofilteredLimit
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Closed subsets of cofiltered profinite limits

This file shows that membership in a closed subset of a cofiltered profinite limit is detected by
the images of that subset in all coordinates.  It also transports the criterion to limits of
profinite groups through the forgetful functor to profinite spaces.

## Main results

- `Profinite.mem_closed_of_forall_mem_projection_image`: detect membership in a closed subset of a
  cofiltered limit of profinite spaces from all coordinate images.
- `ProfiniteGrp.mem_closed_of_forall_mem_projection_image`: the corresponding criterion for a
  same-universe cofiltered limit of profinite groups.
-/

open CategoryTheory Limits

namespace Profinite

universe u v

variable {J : Type v} [SmallCategory J] [IsCofiltered J]
  {F : J ⥤ Profinite.{max u v}}

/-- A point of a cofiltered profinite limit belongs to a closed set if each coordinate value of
the point belongs to the corresponding coordinate image of the set.

Proved by combining:
- the clopen basis of a profinite space, which separates a point from a closed set;
- `exists_isClopen_of_cofiltered`, which realizes that separating clopen as the inverse image of a
  clopen set in one coordinate;
- the assumed membership in the image of the closed set at that coordinate. -/
theorem mem_closed_of_forall_mem_projection_image
    (D : Cone F) (hD : IsLimit D) {S : Set D.pt} (hS : IsClosed S) {x : D.pt}
    (hx : ∀ j, D.π.app j x ∈ D.π.app j '' S) : x ∈ S := by
  by_contra hxS
  obtain ⟨U, hU, hxU, hUS⟩ :=
    (isTopologicalBasis_isClopen (X := D.pt)).exists_subset_of_mem_open
      (Set.mem_compl hxS) hS.isOpen_compl
  obtain ⟨j, V, _hV, hUV⟩ := exists_isClopen_of_cofiltered D hD hU
  have hxV : D.π.app j x ∈ V := by
    rw [hUV] at hxU
    exact hxU
  obtain ⟨y, hyS, hyx⟩ := hx j
  have hyU : y ∈ U := by
    rw [hUV]
    change D.π.app j y ∈ V
    rw [hyx]
    exact hxV
  exact (hUS hyU) hyS

end Profinite

namespace ProfiniteGrp

universe u

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
  {F : J ⥤ ProfiniteGrp.{u}}

/-- A point of a same-universe cofiltered limit of profinite groups belongs to a closed set if
each coordinate value belongs to the corresponding coordinate image of the set.

Proved by applying `Profinite.mem_closed_of_forall_mem_projection_image` to the cone obtained from
the limit-preserving forgetful functor from profinite groups to profinite spaces. -/
theorem mem_closed_of_forall_mem_projection_image
    (D : Cone F) (hD : IsLimit D) {S : Set D.pt} (hS : IsClosed S) {x : D.pt}
    (hx : ∀ j, D.π.app j x ∈ D.π.app j '' S) : x ∈ S := by
  apply Profinite.mem_closed_of_forall_mem_projection_image
    ((forget₂ ProfiniteGrp Profinite).mapCone D) (isLimitOfPreserves _ hD) hS
  intro j
  exact hx j

end ProfiniteGrp
