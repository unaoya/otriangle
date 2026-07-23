import Otriangle.LFB.Tate.AkizukiWittCardinality

/-!
# The Tate Akizuki--Witt map

This module transports the class-level Akizuki--Witt map and its inflation formula across the
positive-degree comparison between Tate and ordinary degree-two cohomology.

## Main results

- `awTateClass`: the class-level Akizuki--Witt map on Tate degree two.
- `tateInfH2_awTateClass_eq_natCard_smul`: inflation after that map is the subgroup-cardinality
  scalar.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The finite structure on the quotient inherited from the finite ambient group. -/
noncomputable local instance awTateQuotientFintype
    (N : Subgroup G) : Fintype (G ⧸ N) :=
  N.fintypeQuotientOfFiniteIndex

/-- The class-level Akizuki--Witt map transported to Tate degree two. -/
noncomputable def awTateClass
    (A : Rep R G) (N : Subgroup G) [N.Normal] :
    tateCohomology A 2 →
      tateCohomology (A.quotientToInvariants N) 2 :=
  fun u =>
    let eA : tateCohomology A 2 ≅ groupCohomology.H2 A :=
      (TateCohomology.isoGroupCohomology 2).app A ≪≫
        eqToIso (by rfl)
    let eQ : tateCohomology (A.quotientToInvariants N) 2 ≅
        groupCohomology.H2 (A.quotientToInvariants N) :=
      (TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N) ≪≫
        eqToIso (by rfl)
    eQ.inv (awClass A N (eA.hom u))

/-- Tate inflation after the Tate Akizuki--Witt map is scalar multiplication by the cardinality of
the normal subgroup. -/
theorem tateInfH2_awTateClass_eq_natCard_smul
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (u : tateCohomology A 2) :
    tateInfH2 A N (awTateClass A N u) =
      (Nat.card N : ℤ) • u := by
  let eA : tateCohomology A 2 ≅ groupCohomology.H2 A :=
    (TateCohomology.isoGroupCohomology 2).app A ≪≫
      eqToIso (by rfl)
  let eQ : tateCohomology (A.quotientToInvariants N) 2 ≅
      groupCohomology.H2 (A.quotientToInvariants N) :=
    (TateCohomology.isoGroupCohomology 2).app
        (A.quotientToInvariants N) ≪≫
      eqToIso (by rfl)
  change
    eA.inv
        ((groupCohomology.infNatTrans R N 2).app A
          (eQ.hom (eQ.inv (awClass A N (eA.hom u))))) =
      (Nat.card N : ℤ) • u
  rw [eQ.inv_hom_id_apply]
  let v : groupCohomology.H2 A := eA.hom u
  have hawNat :
      (groupCohomology.infNatTrans R N 2).app A (awClass A N v) =
        Nat.card N • v := by
    simpa only [natCast_zsmul] using
      (inf_awClass_eq_natCard_smul A N v)
  rw [hawNat]
  rw [natCast_zsmul]
  rw [map_nsmul, eA.hom_inv_id_apply]

end LocalFieldBasics
