import Otriangle.LFB.Tate.AkizukiWittOne
import Otriangle.LFB.Tate.NormalizedCocycles

/-!
# Normalized admissible Akizuki--Witt representatives

This module constructs, in every ordinary degree-two cohomology class, a normalized cocycle whose
Akizuki--Witt kernel sums are invariant under the normal subgroup.

## Main results

- `awRaw_d₁₂_eq_awOneRaw_mixed`: the hypothesis-free mixed coboundary formula.
- `normalizedAdmissibleH2Representative_exists`: existence of a normalized admissible
  representative of every ordinary degree-two cohomology class.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awAdaptedSubgroupFintype
    (N : Subgroup G) : Fintype N := Fintype.ofFinite N

/-- The classical decidable equality on the quotient used by the normalized selector. -/
noncomputable local instance awAdaptedQuotientDecidableEq
    (N : Subgroup G) : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)

/-- The raw Akizuki--Witt sum of a coboundary is the mixed coboundary of the raw degree-one
Akizuki--Witt sum, without an admissibility hypothesis. -/
theorem awRaw_d₁₂_eq_awOneRaw_mixed
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A) (g : G) (q : G ⧸ N) :
    awRaw A N
        (⟨groupCohomology.d₁₂ A β,
          groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
          groupCohomology.cocycles₂ A)
        g q =
      A.ρ g (awOneRaw A N β q) -
        awOneRaw A N β (QuotientGroup.mk' N g * q) +
          awOneRaw A N β (QuotientGroup.mk' N g) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change
      (∑ n : N,
          ((groupCohomology.d₁₂ A β) (g, (n : G) * h) -
            (groupCohomology.d₁₂ A β) (g, (n : G)))) =
        A.ρ g (∑ n : N, (β ((n : G) * h) - β (n : G))) -
          (∑ n : N, (β ((n : G) * (g * h)) - β (n : G))) +
            ∑ n : N, (β ((n : G) * g) - β (n : G))
    have hpoint (n : N) :
        (groupCohomology.d₁₂ A β) (g, (n : G) * h) -
            (groupCohomology.d₁₂ A β) (g, (n : G)) =
          A.ρ g (β ((n : G) * h) - β (n : G)) -
            (β (g * ((n : G) * h)) - β (g * (n : G))) := by
      simp only [groupCohomology.d₁₂_hom_apply, map_sub]
      abel
    let e : N ≃ N := (MulAut.conjNormal g).toEquiv
    have he (n : N) : ((e n : N) : G) = g * (n : G) * g⁻¹ := by
      exact MulAut.conjNormal_apply g n
    have hconjH :
        (∑ n : N, β (g * ((n : G) * h))) =
          ∑ n : N, β ((n : G) * (g * h)) := by
      calc
        _ = ∑ n : N, β (((e n : N) : G) * (g * h)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [he]
          simp [mul_assoc]
        _ = _ := Equiv.sum_comp e
          (fun n : N => β ((n : G) * (g * h)))
    have hconjOne :
        (∑ n : N, β (g * (n : G))) =
          ∑ n : N, β ((n : G) * g) := by
      calc
        _ = ∑ n : N, β (((e n : N) : G) * g) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [he]
          simp [mul_assoc]
        _ = _ := Equiv.sum_comp e
          (fun n : N => β ((n : G) * g))
    calc
      (∑ n : N,
          ((groupCohomology.d₁₂ A β) (g, (n : G) * h) -
            (groupCohomology.d₁₂ A β) (g, (n : G)))) =
          ∑ n : N,
            (A.ρ g (β ((n : G) * h) - β (n : G)) -
              (β (g * ((n : G) * h)) - β (g * (n : G)))) := by
        apply Finset.sum_congr rfl
        intro n _
        exact hpoint n
      _ = (∑ n : N, A.ρ g (β ((n : G) * h) - β (n : G))) -
          ∑ n : N, (β (g * ((n : G) * h)) - β (g * (n : G))) := by
        simp only [Finset.sum_sub_distrib]
      _ = A.ρ g (∑ n : N, (β ((n : G) * h) - β (n : G))) -
          ((∑ n : N, β (g * ((n : G) * h))) -
            ∑ n : N, β (g * (n : G))) := by
        rw [map_sum, Finset.sum_sub_distrib]
      _ = A.ρ g (∑ n : N, (β ((n : G) * h) - β (n : G))) -
          ((∑ n : N, β ((n : G) * (g * h))) -
            ∑ n : N, β ((n : G) * g)) := by
        rw [hconjH, hconjOne]
      _ = A.ρ g (∑ n : N, (β ((n : G) * h) - β (n : G))) -
          (∑ n : N, (β ((n : G) * (g * h)) - β (n : G))) +
            ∑ n : N, (β ((n : G) * g) - β (n : G)) := by
        simp only [Finset.sum_sub_distrib]
        abel

/-- A normalized choice of representative for every quotient element. -/
private noncomputable def awAdmissibleRepresentative
    (N : Subgroup G) [N.Normal] (q : G ⧸ N) : G :=
  if _h : q = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective N q)

/-- The normalized representative maps to the quotient element it represents. -/
private theorem awAdmissibleRepresentative_mk {H : Type u} [Group H]
    (N : Subgroup H) [N.Normal] (q : H ⧸ N) :
    QuotientGroup.mk' N (awAdmissibleRepresentative N q) = q := by
  classical
  by_cases h : q = 1
  · simp [awAdmissibleRepresentative, h]
  · simp only [awAdmissibleRepresentative, h, ↓reduceDIte]
    exact Classical.choose_spec (QuotientGroup.mk'_surjective N q)

/-- The chosen representative of the identity quotient element is the identity. -/
@[simp]
private theorem awAdmissibleRepresentative_one {H : Type u} [Group H]
    (N : Subgroup H) [N.Normal] :
    awAdmissibleRepresentative N 1 = 1 := by
  simp [awAdmissibleRepresentative]

/-- On a subgroup element, the raw sum is the kernel sum minus its translate. -/
private theorem awRaw_subgroup_kernel_formula
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (m : N) (h : G) :
    awRaw A N c (m : G) (QuotientGroup.mk' N h) =
      akizukiWittKernelSum A N c h -
        A.ρ (m : G) (akizukiWittKernelSum A N c h) := by
  rw [awRaw_mk, akizukiWittKernelSum, map_sum]
  have hpoint (n : N) :
      c ((m : G), (n : G) * h) - c ((m : G), (n : G)) =
        c (((m * n : N) : G), h) - A.ρ (m : G) (c ((n : G), h)) := by
    have hc := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2
      (m : G) (n : G) h
    apply (sub_eq_sub_iff_add_eq_add).2
    simpa [add_comm] using hc.symm
  calc
    (∑ n : N, (c ((m : G), (n : G) * h) - c ((m : G), (n : G)))) =
        ∑ n : N, (c (((m * n : N) : G), h) -
          A.ρ (m : G) (c ((n : G), h))) := by
      apply Finset.sum_congr rfl
      intro n _
      exact hpoint n
    _ = (∑ n : N, c (((m * n : N) : G), h)) -
        ∑ n : N, A.ρ (m : G) (c ((n : G), h)) := by
      simp [Finset.sum_sub_distrib]
    _ = (∑ n : N, c ((n : G), h)) -
        ∑ n : N, A.ρ (m : G) (c ((n : G), h)) := by
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft m)
        (fun n : N => c ((n : G), h))

/-- **(Taïbi, Lemma 3.1.1, additive form)** Every ordinary degree-two cohomology class has a
representative normalized at the identity pair and admissible for Akizuki--Witt descent. -/
theorem normalizedAdmissibleH2Representative_exists
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (u : groupCohomology.H2 A) :
    ∃ c : groupCohomology.cocycles₂ A,
      groupCohomology.H2π A c = u ∧ c (1, 1) = 0 ∧
        IsAkizukiWittAdmissible A N c := by
  obtain ⟨c, hcu, hcOne⟩ := normalizedH2Representative_exists A u
  let b : G ⧸ N → A := fun q =>
    -akizukiWittKernelSum A N c (awAdmissibleRepresentative N q)
  have hkernelOne : akizukiWittKernelSum A N c 1 = 0 := by
    rw [akizukiWittKernelSum]
    apply Finset.sum_eq_zero
    intro n _
    rw [groupCohomology.cocycles₂_map_one_snd c (n : G), hcOne]
    simp
  have hb : b 1 = 0 := by
    simp only [b, awAdmissibleRepresentative_one, neg_eq_zero]
    exact hkernelOne
  obtain ⟨β, hβOne, hβRaw⟩ := awOneRaw_normalized_surjective A N b hb
  let dβ : groupCohomology.cocycles₂ A :=
    ⟨groupCohomology.d₁₂ A β,
      groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩
  let c' : groupCohomology.cocycles₂ A := c - dβ
  have hawSub (g : G) (q : G ⧸ N) :
      awRaw A N c' g q = awRaw A N c g q - awRaw A N dβ g q := by
    induction q using QuotientGroup.induction_on with
    | H h =>
      change
        (∑ n : N,
            ((c (g, (n : G) * h) - dβ (g, (n : G) * h)) -
              (c (g, (n : G)) - dβ (g, (n : G))))) =
          (∑ n : N, (c (g, (n : G) * h) - c (g, (n : G)))) -
            ∑ n : N, (dβ (g, (n : G) * h) - dβ (g, (n : G)))
      calc
        _ = ∑ n : N,
            ((c (g, (n : G) * h) - c (g, (n : G))) -
              (dβ (g, (n : G) * h) - dβ (g, (n : G)))) := by
          apply Finset.sum_congr rfl
          intro n _
          abel
        _ = _ := by simp only [Finset.sum_sub_distrib]
  refine ⟨c', ?_, ?_, ?_⟩
  · rw [← hcu]
    apply (groupCohomology.H2π_eq_iff c' c).2
    rw [groupCohomology.coboundaries₂]
    refine ⟨-β, ?_⟩
    funext gh
    change (groupCohomology.d₁₂ A).hom (-β) gh =
      (c - dβ : groupCohomology.cocycles₂ A) gh - c gh
    simp only [map_neg]
    change -((groupCohomology.d₁₂ A).hom β gh) =
      (c gh - (groupCohomology.d₁₂ A).hom β gh) - c gh
    abel
  · change c (1, 1) - (groupCohomology.d₁₂ A).hom β (1, 1) = 0
    rw [hcOne]
    simp [groupCohomology.d₁₂_hom_apply, hβOne]
  · rw [isAkizukiWittAdmissible_iff_awRaw_subgroup]
    intro m q
    let s : G := awAdmissibleRepresentative N q
    have hs : QuotientGroup.mk' N s = q :=
      awAdmissibleRepresentative_mk N q
    have hm : QuotientGroup.mk' N (m : G) = 1 :=
      (QuotientGroup.eq_one_iff (m : G)).2 m.2
    have hawOne : awOneRaw A N β 1 = 0 := by
      change awOneRaw A N β (QuotientGroup.mk' N 1) = 0
      rw [awOneRaw_mk]
      simp
    have hcRaw :
        awRaw A N c (m : G) q =
          akizukiWittKernelSum A N c s -
            A.ρ (m : G) (akizukiWittKernelSum A N c s) := by
      calc
        awRaw A N c (m : G) q =
            awRaw A N c (m : G) (QuotientGroup.mk' N s) := by rw [hs]
        _ = _ := awRaw_subgroup_kernel_formula A N c m s
    have hdRaw := awRaw_d₁₂_eq_awOneRaw_mixed A N β (m : G) q
    rw [hm, one_mul, hawOne, add_zero, congrFun hβRaw q] at hdRaw
    have hdRaw' :
        awRaw A N dβ (m : G) q =
          akizukiWittKernelSum A N c s -
            A.ρ (m : G) (akizukiWittKernelSum A N c s) := by
      change
        awRaw A N dβ (m : G) q =
          A.ρ (m : G)
              (-akizukiWittKernelSum A N c (awAdmissibleRepresentative N q)) -
            (-akizukiWittKernelSum A N c (awAdmissibleRepresentative N q)) at hdRaw
      rw [hdRaw]
      dsimp [s]
      rw [map_neg]
      abel
    rw [hawSub, hcRaw, hdRaw', sub_self]

end LocalFieldBasics
