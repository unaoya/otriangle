import Otriangle.LFB.Tate.AkizukiWittClass

/-!
# Specified Akizuki--Witt quotient cocycles

This module proves that a normalized quotient cocycle representing a value of the class-level
Akizuki--Witt map is realized exactly by a normalized admissible upper cocycle.

## Main result

- `specifiedAw₂Representative_exists`: exact realization of a specified normalized quotient
  representative.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The finite structure on a subgroup inherited from the finite ambient group. -/
noncomputable local instance specifiedAwSubgroupFintype
    (N : Subgroup G) : Fintype N := Fintype.ofFinite N

/-- Admissibility is preserved by subtraction for the specified representative construction. -/
private theorem specifiedAw_admissible_sub
    (A : Rep R G) (N : Subgroup G)
    (c d : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c)
    (hd : IsAkizukiWittAdmissible A N d) :
    IsAkizukiWittAdmissible A N (c - d) := by
  intro g m
  have hc' := hc g m
  have hd' := hd g m
  change
    A.ρ (m : G) (∑ n : N, c ((n : G), g)) =
      ∑ n : N, c ((n : G), g) at hc'
  change
    A.ρ (m : G) (∑ n : N, d ((n : G), g)) =
      ∑ n : N, d ((n : G), g) at hd'
  change
    A.ρ (m : G)
        (∑ n : N, (c ((n : G), g) - d ((n : G), g))) =
      ∑ n : N, (c ((n : G), g) - d ((n : G), g))
  rw [Finset.sum_sub_distrib, map_sub]
  exact congrArg₂ (· - ·) hc' hd'

/-- The raw construction preserves subtraction for the specified representative construction. -/
private theorem specifiedAw_awRaw_sub
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c d : groupCohomology.cocycles₂ A) (g : G) (q : G ⧸ N) :
    awRaw A N (c - d) g q = awRaw A N c g q - awRaw A N d g q := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change
      (∑ n : N,
          ((c (g, (n : G) * h) - d (g, (n : G) * h)) -
            (c (g, (n : G)) - d (g, (n : G))))) =
        (∑ n : N, (c (g, (n : G) * h) - c (g, (n : G)))) -
          ∑ n : N, (d (g, (n : G) * h) - d (g, (n : G)))
    calc
      _ = ∑ n : N,
          ((c (g, (n : G) * h) - c (g, (n : G))) -
            (d (g, (n : G) * h) - d (g, (n : G)))) := by
        apply Finset.sum_congr rfl
        intro n _
        abel
      _ = _ := by simp only [Finset.sum_sub_distrib]

/-- A specified normalized quotient cocycle in the image of the class-level map has an exact
normalized admissible upper representative. -/
theorem specifiedAw₂Representative_exists
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (u : groupCohomology.H2 A)
    (d : groupCohomology.cocycles₂ (A.quotientToInvariants N))
    (hdOne : d (1, 1) = 0)
    (hdu : groupCohomology.H2π (A.quotientToInvariants N) d =
      awClass A N u) :
    ∃ (c : groupCohomology.cocycles₂ A)
      (hc : IsAkizukiWittAdmissible A N c),
      groupCohomology.H2π A c = u ∧
        c (1, 1) = 0 ∧ aw₂ A N c hc = d := by
  obtain ⟨c₀, hc₀u, hc₀One, hc₀⟩ :=
    normalizedAdmissibleH2Representative_exists A N u
  let e : groupCohomology.cocycles₂ (A.quotientToInvariants N) :=
    aw₂ A N c₀ hc₀
  have heOne : e (1, 1) = 0 :=
    (isAkizukiWitt₂Pair_aw₂ A N c₀ hc₀).normalized_quotient
  have heClass :
      groupCohomology.H2π (A.quotientToInvariants N) e = awClass A N u := by
    rw [← hc₀u]
    exact (awClass_H2π A N c₀ hc₀).symm
  have hedClass :
      groupCohomology.H2π (A.quotientToInvariants N) e =
        groupCohomology.H2π (A.quotientToInvariants N) d :=
    heClass.trans hdu.symm
  have hdiff := (groupCohomology.H2π_eq_iff e d).1 hedClass
  rw [groupCohomology.coboundaries₂] at hdiff
  obtain ⟨f, hf⟩ := hdiff
  have hfOne : f 1 = 0 := by
    have h := congrFun hf (1, 1)
    simpa [groupCohomology.d₁₂_hom_apply, heOne, hdOne] using h
  obtain ⟨β, hβ, hβOne, hβf⟩ :=
    aw₁_surjective_normalized A N f hfOne
  let dβ : groupCohomology.cocycles₂ A :=
    ⟨groupCohomology.d₁₂ A β,
      groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩
  let c : groupCohomology.cocycles₂ A := c₀ - dβ
  have hc : IsAkizukiWittAdmissible A N c :=
    specifiedAw_admissible_sub A N c₀ dβ hc₀ hβ
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · rw [← hc₀u]
    apply (groupCohomology.H2π_eq_iff c c₀).2
    rw [groupCohomology.coboundaries₂]
    refine ⟨-β, ?_⟩
    funext gh
    change (groupCohomology.d₁₂ A).hom (-β) gh =
      (c₀ - dβ : groupCohomology.cocycles₂ A) gh - c₀ gh
    simp only [map_neg]
    change -((groupCohomology.d₁₂ A).hom β gh) =
      (c₀ gh - (groupCohomology.d₁₂ A).hom β gh) - c₀ gh
    abel
  · change c₀ (1, 1) - (groupCohomology.d₁₂ A).hom β (1, 1) = 0
    rw [hc₀One]
    simp [groupCohomology.d₁₂_hom_apply, hβOne]
  · apply Subtype.ext
    funext qr
    rcases qr with ⟨q, r⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction r using QuotientGroup.induction_on with
      | H h =>
        apply Subtype.ext
        change
          awRaw A N c g (QuotientGroup.mk' N h) =
            (d (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1
        calc
          awRaw A N c g (QuotientGroup.mk' N h) =
              awRaw A N c₀ g (QuotientGroup.mk' N h) -
                awRaw A N dβ g (QuotientGroup.mk' N h) :=
            specifiedAw_awRaw_sub A N c₀ dβ g _
          _ = awRaw A N c₀ g (QuotientGroup.mk' N h) -
              ((groupCohomology.d₁₂ (A.quotientToInvariants N)
                (aw₁ A N β hβ))
                (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 := by
            rw [awRaw_d₁₂_eq_d₁₂_aw₁ A N β hβ]
          _ = (e (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
              ((groupCohomology.d₁₂ (A.quotientToInvariants N) f)
                (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 := by
            rw [hβf]
            rfl
          _ = (e (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
              ((e (QuotientGroup.mk' N g, QuotientGroup.mk' N h) -
                d (QuotientGroup.mk' N g, QuotientGroup.mk' N h))).1 := by
            congr 1
            exact congrArg Subtype.val
              (congrFun hf (QuotientGroup.mk' N g, QuotientGroup.mk' N h))
          _ = (d (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 := by
            change
              (e (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
                  ((e (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
                    (d (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1) =
                (d (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1
            abel

end LocalFieldBasics
