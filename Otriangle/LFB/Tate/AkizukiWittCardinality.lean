import Otriangle.LFB.Tate.AkizukiWittClass

/-!
# The Akizuki--Witt cardinality theorem

This module proves that inflation after the class-level Akizuki--Witt map is multiplication by
the cardinality of the normal subgroup.  The proof is the elementary right-kernel-sum coboundary
calculation in degree two.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awCardinalitySubgroupFintype
    (N : Subgroup G) : Fintype N :=
  Fintype.ofFinite N

/-- The subgroup-cardinality multiple of an upper cocycle minus its inflated Akizuki--Witt
descent is the coboundary of the right kernel sum. -/
private theorem awCardinalityRaw
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c) (g h : G) :
    (Fintype.card N : ℤ) • c (g, h) -
        ((aw₂ A N c hc)
          (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 =
      (groupCohomology.d₁₂ A
        (fun x : G => ∑ n : N, c (x, (n : G)))) (g, h) := by
  classical
  rw [aw₂_mk, awRaw_mk, groupCohomology.d₁₂_hom_apply, map_sum]
  have hpoint (n : N) :
      A.ρ g (c (h, (n : G))) - c (g * h, (n : G)) =
        c (g, h) - c (g, h * (n : G)) := by
    have hn := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2
      g h (n : G)
    apply (sub_eq_sub_iff_add_eq_add).2
    simpa [add_comm] using hn.symm
  have hreindex :
      (∑ n : N, c (g, h * (n : G))) =
        ∑ n : N, c (g, (n : G) * h) := by
    let e : N ≃ N := (MulAut.conjNormal h).toEquiv
    have he (n : N) : ((e n : N) : G) = h * (n : G) * h⁻¹ := by
      exact MulAut.conjNormal_apply h n
    calc
      (∑ n : N, c (g, h * (n : G))) =
          ∑ n : N, c (g, ((e n : N) : G) * h) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [he]
        simp [mul_assoc]
      _ = _ := Equiv.sum_comp e
        (fun n : N => c (g, (n : G) * h))
  calc
    (Fintype.card N : ℤ) • c (g, h) -
          ∑ n : N, (c (g, (n : G) * h) - c (g, (n : G))) =
        Fintype.card N • c (g, h) -
          ∑ n : N, (c (g, (n : G) * h) - c (g, (n : G))) := by
      rw [natCast_zsmul]
    _ = (∑ _n : N, c (g, h)) -
          ((∑ n : N, c (g, (n : G) * h)) -
            ∑ n : N, c (g, (n : G))) := by
      rw [Finset.sum_const, Finset.card_univ, Finset.sum_sub_distrib]
    _ = (∑ _n : N, c (g, h)) -
          (∑ n : N, c (g, (n : G) * h)) +
          ∑ n : N, c (g, (n : G)) := by
      abel
    _ = (∑ _n : N, c (g, h)) -
          (∑ n : N, c (g, h * (n : G))) +
          ∑ n : N, c (g, (n : G)) := by rw [hreindex]
    _ = ∑ n : N, (c (g, h) - c (g, h * (n : G))) +
          ∑ n : N, c (g, (n : G)) := by rw [Finset.sum_sub_distrib]
    _ = ∑ n : N,
          (A.ρ g (c (h, (n : G))) - c (g * h, (n : G))) +
          ∑ n : N, c (g, (n : G)) := by
      apply congrArg (fun z => z + ∑ n : N, c (g, (n : G)))
      apply Finset.sum_congr rfl
      intro n _
      exact (hpoint n).symm
    _ = (∑ n : N, A.ρ g (c (h, (n : G)))) -
          (∑ n : N, c (g * h, (n : G))) +
          ∑ n : N, c (g, (n : G)) := by
      rw [Finset.sum_sub_distrib]

section CardinalityClass

attribute [-instance] AddCommGroup.toIntModule

/-- Inflation of the Akizuki--Witt descent of an admissible cocycle class is the
normal-subgroup-cardinality multiple of the original class. -/
theorem inf_aw₂_H2π_eq_natCard_smul
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c) :
    (groupCohomology.infNatTrans R N 2).app A
        (groupCohomology.H2π
          (A.quotientToInvariants N) (aw₂ A N c hc)) =
      (Nat.card N : ℤ) • groupCohomology.H2π A c := by
  classical
  let lift : (Rep.res (QuotientGroup.mk' N)
      (A.quotientToInvariants N)).ρ.IntertwiningMap A.ρ :=
    A.ρ.quotientToInvariants_lift N
  let φ : Rep.res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
    Rep.ofHom lift
  let ic : groupCohomology.cocycles₂ A :=
    groupCohomology.mapCocycles₂ (QuotientGroup.mk' N) φ (aw₂ A N c hc)
  have hinf := groupCohomology.H2π_comp_map
    (f := QuotientGroup.mk' N) (φ := φ)
  have hinf_apply := congrArg (fun f => f.hom (aw₂ A N c hc)) hinf
  change groupCohomology.map (QuotientGroup.mk' N) φ 2
      (groupCohomology.H2π
        (A.quotientToInvariants N) (aw₂ A N c hc)) =
    groupCohomology.H2π A ic at hinf_apply
  dsimp only [groupCohomology.infNatTrans]
  change groupCohomology.map (QuotientGroup.mk' N) φ 2
      (groupCohomology.H2π
        (A.quotientToInvariants N) (aw₂ A N c hc)) =
    (Nat.card N : ℤ) • groupCohomology.H2π A c
  rw [hinf_apply, ← map_zsmul]
  apply (groupCohomology.H2π_eq_iff
    ic ((Nat.card N : ℤ) • c)).2
  rw [groupCohomology.coboundaries₂]
  refine ⟨fun x : G => -∑ n : N, c (x, (n : G)), ?_⟩
  funext gh
  rcases gh with ⟨g, h⟩
  have hdneg :
      (groupCohomology.d₁₂ A
        (fun x : G => -∑ n : N, c (x, (n : G)))) (g, h) =
        -(groupCohomology.d₁₂ A
          (fun x : G => ∑ n : N, c (x, (n : G)))) (g, h) := by
    rw [groupCohomology.d₁₂_hom_apply,
      groupCohomology.d₁₂_hom_apply, map_neg]
    abel
  change
    (groupCohomology.d₁₂ A
      (fun x : G => -∑ n : N, c (x, (n : G)))) (g, h) =
      ((aw₂ A N c hc)
        (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
        (Nat.card N : ℤ) • c (g, h)
  rw [hdneg, Nat.card_eq_fintype_card]
  have hraw := awCardinalityRaw A N c hc g h
  rw [← hraw]
  abel

/-- Inflation after the class-level Akizuki--Witt map is multiplication by the cardinality of the
normal subgroup. -/
theorem inf_awClass_eq_natCard_smul
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (u : groupCohomology.H2 A) :
    (groupCohomology.infNatTrans R N 2).app A (awClass A N u) =
      (Nat.card N : ℤ) • u := by
  obtain ⟨c, hcu, _, hc⟩ :=
    normalizedAdmissibleH2Representative_exists A N u
  calc
    (groupCohomology.infNatTrans R N 2).app A (awClass A N u) =
        (groupCohomology.infNatTrans R N 2).app A
          (awClass A N (groupCohomology.H2π A c)) := by rw [hcu]
    _ = (groupCohomology.infNatTrans R N 2).app A
          (groupCohomology.H2π
            (A.quotientToInvariants N) (aw₂ A N c hc)) := by
      rw [awClass_H2π A N c hc]
    _ = (Nat.card N : ℤ) • groupCohomology.H2π A c :=
      inf_aw₂_H2π_eq_natCard_smul A N c hc
    _ = (Nat.card N : ℤ) • u := by rw [hcu]

end CardinalityClass

end LocalFieldBasics
