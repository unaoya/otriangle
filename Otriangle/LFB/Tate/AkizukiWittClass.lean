import Otriangle.LFB.Tate.AkizukiWittAdapted

/-!
# The class-level Akizuki--Witt homomorphism

This module proves that the Akizuki--Witt descent of an admissible cocycle depends only on its
ordinary degree-two cohomology class and bundles the resulting map as an additive homomorphism.

## Main results

- `aw₂_H2π_eq_of_H2π_eq`: independence of the admissible upper representative.
- `awClass`: the class-level Akizuki--Witt map.
- `awClass_H2π`: evaluation on an arbitrary admissible representative.
- `awClass_zero` and `awClass_add`: additivity of the class-level map.
- `awClassHom`: the additive-homomorphism form of the class-level map.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awClassSubgroupFintype
    (N : Subgroup G) : Fintype N := Fintype.ofFinite N

/-- Admissibility is preserved by subtraction of cocycles. -/
private theorem isAkizukiWittAdmissible_sub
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

/-- The raw Akizuki--Witt construction preserves subtraction of upper cocycles. -/
private theorem awRaw_sub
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

/-- Admissible cohomologous upper cocycles have cohomologous Akizuki--Witt descents. -/
theorem aw₂_H2π_eq_of_H2π_eq
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c d : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c)
    (hd : IsAkizukiWittAdmissible A N d)
    (hcd : groupCohomology.H2π A c = groupCohomology.H2π A d) :
    groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N c hc) =
      groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N d hd) := by
  have hdiff := (groupCohomology.H2π_eq_iff c d).1 hcd
  rw [groupCohomology.coboundaries₂] at hdiff
  obtain ⟨β, hβ⟩ := hdiff
  let cβ : groupCohomology.cocycles₂ A :=
    ⟨groupCohomology.d₁₂ A β,
      groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩
  have hcβ : cβ = c - d := by
    apply Subtype.ext
    exact hβ
  have hβAdmissible : IsAkizukiWittAdmissible A N cβ := by
    rw [hcβ]
    exact isAkizukiWittAdmissible_sub A N c d hc hd
  apply (groupCohomology.H2π_eq_iff
    (aw₂ A N c hc) (aw₂ A N d hd)).2
  rw [groupCohomology.coboundaries₂]
  refine ⟨aw₁ A N β hβAdmissible, ?_⟩
  funext qr
  rcases qr with ⟨q, r⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction r using QuotientGroup.induction_on with
    | H h =>
      apply Subtype.ext
      change
        ((groupCohomology.d₁₂ (A.quotientToInvariants N)
          (aw₁ A N β hβAdmissible))
            (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 =
          ((aw₂ A N c hc) (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 -
            ((aw₂ A N d hd) (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1
      calc
        _ = awRaw A N cβ g (QuotientGroup.mk' N h) :=
          (awRaw_d₁₂_eq_d₁₂_aw₁ A N β hβAdmissible g
            (QuotientGroup.mk' N h)).symm
        _ = awRaw A N (⇑c - ⇑d) g (QuotientGroup.mk' N h) := by
          apply congrArg (fun α => awRaw A N α g (QuotientGroup.mk' N h))
          exact hβ
        _ = awRaw A N c g (QuotientGroup.mk' N h) -
            awRaw A N d g (QuotientGroup.mk' N h) := awRaw_sub A N c d g _
        _ = _ := by rw [aw₂_mk, aw₂_mk]

/-- The class-level Akizuki--Witt map obtained from a chosen normalized admissible representative. -/
noncomputable def awClass
    (A : Rep R G) (N : Subgroup G) [N.Normal] :
    groupCohomology.H2 A → groupCohomology.H2 (A.quotientToInvariants N) :=
  fun u =>
    let c := Classical.choose (normalizedAdmissibleH2Representative_exists A N u)
    groupCohomology.H2π (A.quotientToInvariants N)
      (aw₂ A N c
        (Classical.choose_spec
          (normalizedAdmissibleH2Representative_exists A N u)).2.2)

/-- The class-level Akizuki--Witt map evaluates on every admissible representative by descending
that representative. -/
theorem awClass_H2π
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c) :
    awClass A N (groupCohomology.H2π A c) =
      groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N c hc) := by
  let chosen := Classical.choose
    (normalizedAdmissibleH2Representative_exists A N (groupCohomology.H2π A c))
  have hchosen := Classical.choose_spec
    (normalizedAdmissibleH2Representative_exists A N (groupCohomology.H2π A c))
  change
    groupCohomology.H2π (A.quotientToInvariants N)
        (aw₂ A N chosen hchosen.2.2) =
      groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N c hc)
  exact aw₂_H2π_eq_of_H2π_eq A N chosen c hchosen.2.2 hc hchosen.1

/-- The zero cocycle is Akizuki--Witt admissible. -/
private theorem isAkizukiWittAdmissible_zero
    (A : Rep R G) (N : Subgroup G) :
    IsAkizukiWittAdmissible A N (0 : groupCohomology.cocycles₂ A) := by
  intro g m
  change A.ρ (m : G) (∑ _n : N, (0 : A)) = ∑ _n : N, (0 : A)
  simp

/-- Admissibility is preserved by addition of cocycles. -/
private theorem isAkizukiWittAdmissible_add
    (A : Rep R G) (N : Subgroup G)
    (c d : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c)
    (hd : IsAkizukiWittAdmissible A N d) :
    IsAkizukiWittAdmissible A N (c + d) := by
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
        (∑ n : N, (c ((n : G), g) + d ((n : G), g))) =
      ∑ n : N, (c ((n : G), g) + d ((n : G), g))
  rw [Finset.sum_add_distrib, map_add]
  exact congrArg₂ (· + ·) hc' hd'

/-- Akizuki--Witt descent sends the zero cocycle to the zero quotient cocycle. -/
private theorem aw₂_zero
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (hzero : IsAkizukiWittAdmissible A N
      (0 : groupCohomology.cocycles₂ A)) :
    aw₂ A N (0 : groupCohomology.cocycles₂ A) hzero = 0 := by
  apply Subtype.ext
  funext qr
  rcases qr with ⟨q, r⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction r using QuotientGroup.induction_on with
    | H h =>
      apply Subtype.ext
      change awRaw A N (0 : G × G → A) g (QuotientGroup.mk' N h) = 0
      rw [awRaw_mk]
      simp

/-- Akizuki--Witt descent preserves pointwise addition of admissible cocycles. -/
private theorem aw₂_add
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c d : groupCohomology.cocycles₂ A)
    (hc : IsAkizukiWittAdmissible A N c)
    (hd : IsAkizukiWittAdmissible A N d)
    (hadd : IsAkizukiWittAdmissible A N (c + d)) :
    aw₂ A N (c + d) hadd = aw₂ A N c hc + aw₂ A N d hd := by
  apply Subtype.ext
  funext qr
  rcases qr with ⟨q, r⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction r using QuotientGroup.induction_on with
    | H h =>
      apply Subtype.ext
      change
        (∑ n : N,
            ((c (g, (n : G) * h) + d (g, (n : G) * h)) -
              (c (g, (n : G)) + d (g, (n : G))))) =
          (∑ n : N, (c (g, (n : G) * h) - c (g, (n : G)))) +
            ∑ n : N, (d (g, (n : G) * h) - d (g, (n : G)))
      calc
        _ = ∑ n : N,
            ((c (g, (n : G) * h) - c (g, (n : G))) +
              (d (g, (n : G) * h) - d (g, (n : G)))) := by
          apply Finset.sum_congr rfl
          intro n _
          abel
        _ = _ := Finset.sum_add_distrib

/-- The class-level Akizuki--Witt map sends zero to zero. -/
theorem awClass_zero (A : Rep R G) (N : Subgroup G) [N.Normal] :
    awClass A N 0 = 0 := by
  let hzero : IsAkizukiWittAdmissible A N
      (0 : groupCohomology.cocycles₂ A) :=
    isAkizukiWittAdmissible_zero A N
  have h := awClass_H2π A N (0 : groupCohomology.cocycles₂ A) hzero
  rw [aw₂_zero A N hzero] at h
  simpa using h

/-- The class-level Akizuki--Witt map preserves addition. -/
theorem awClass_add (A : Rep R G) (N : Subgroup G) [N.Normal]
    (u v : groupCohomology.H2 A) :
    awClass A N (u + v) = awClass A N u + awClass A N v := by
  obtain ⟨c, hcu, _, hc⟩ := normalizedAdmissibleH2Representative_exists A N u
  obtain ⟨d, hdv, _, hd⟩ := normalizedAdmissibleH2Representative_exists A N v
  let hadd : IsAkizukiWittAdmissible A N (c + d) :=
    isAkizukiWittAdmissible_add A N c d hc hd
  have hsum : groupCohomology.H2π A (c + d) = u + v := by
    rw [map_add, hcu, hdv]
  have hcClass := awClass_H2π A N c hc
  have hdClass := awClass_H2π A N d hd
  rw [hcu] at hcClass
  rw [hdv] at hdClass
  calc
    awClass A N (u + v) =
        awClass A N (groupCohomology.H2π A (c + d)) := by rw [hsum]
    _ = groupCohomology.H2π (A.quotientToInvariants N)
        (aw₂ A N (c + d) hadd) := awClass_H2π A N (c + d) hadd
    _ = groupCohomology.H2π (A.quotientToInvariants N)
        (aw₂ A N c hc + aw₂ A N d hd) := by rw [aw₂_add A N c d hc hd hadd]
    _ = groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N c hc) +
        groupCohomology.H2π (A.quotientToInvariants N) (aw₂ A N d hd) := by
      rw [map_add]
    _ = awClass A N u + awClass A N v := by rw [← hcClass, ← hdClass]

/-- The additive-homomorphism form of the class-level Akizuki--Witt map. -/
noncomputable def awClassHom
    (A : Rep R G) (N : Subgroup G) [N.Normal] :
    groupCohomology.H2 A →+ groupCohomology.H2 (A.quotientToInvariants N) where
  toFun := awClass A N
  map_zero' := awClass_zero A N
  map_add' := awClass_add A N

end LocalFieldBasics
