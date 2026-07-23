import Otriangle.LFB.Tate.Nakayama

/-!
# Arbitrary representatives for the explicit Nakayama map

This module shows that the explicit Nakayama map may be evaluated using any degree-two cocycle
representing its Tate cohomology class, rather than only the representative chosen in its
definition.

This file stays over `ℤ` at `Type 0`: it is stated against `nakayamaMap` and
`tateMinusTwoTrivialIsoAbelianization`, whose interfaces are fixed at integral coefficients.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

/-- The explicit Nakayama map may be evaluated using any cocycle representing its Tate class. -/
theorem nakayamaMap_apply_of_representative
    {G : Type} [Group G] [Fintype G]
    (A : Rep ℤ G) (c : groupCohomology.cocycles₂ A)
    (x : tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) :
    nakayamaMap A
        (((TateCohomology.isoGroupCohomology 2).app A).inv
          (groupCohomology.H2π A c)) x =
      nakayamaCocycleMap A c
        (tateMinusTwoTrivialIsoAbelianization x) := by
  let u : ↑(tateCohomology A 2) :=
    ((TateCohomology.isoGroupCohomology (G := G) 2).app A).inv
      (groupCohomology.H2π A c)
  have hrep :
      groupCohomology.H2π A (tateH2Representative A u) =
        groupCohomology.H2π A c := by
    rw [(tateH2Representative A u).property]
    change ((TateCohomology.isoGroupCohomology (G := G) 2).app A).hom
        (((TateCohomology.isoGroupCohomology (G := G) 2).app A).inv
          (groupCohomology.H2π A c)) = _
    exact ((TateCohomology.isoGroupCohomology (G := G) 2).app A).inv_hom_id_apply _
  have hmap := nakayamaCocycleMap_coboundary A
    (tateH2Representative A u) c hrep
  change nakayamaCocycleMap A (tateH2Representative A u)
      (tateMinusTwoTrivialIsoAbelianization x) = _
  rw [hmap]

end LocalFieldBasics
