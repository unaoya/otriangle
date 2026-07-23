import Otriangle.LFB.Tate.Corestriction
import Otriangle.LFB.Tate.Nakayama

/-!
# Relation-only Akizuki--Witt kernel

This module isolates the finite-group calculation needed for Akizuki--Witt compatibility of the
explicit Nakayama cocycle sum.  It does not construct an Akizuki--Witt map.  Instead, it takes a
strict pair of compatible cocycle representatives and proves directly that the difference of their
Nakayama sums is a norm for the quotient action on subgroup invariants.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

section GenericCoefficients

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awSubgroupFintype (N : Subgroup G) : Fintype N :=
  Fintype.ofFinite N

/-- The noncomputable finite structure on the quotient by a subgroup. -/
noncomputable local instance awQuotientFintype (N : Subgroup G) : Fintype (G ⧸ N) :=
  N.fintypeQuotientOfFiniteIndex

/-- The kernel sum `T_c(g) = ∑ n : N, c(n, g)` in the modified Akizuki--Witt formula. -/
noncomputable def akizukiWittKernelSum (A : Rep R G) (N : Subgroup G)
    (c : groupCohomology.cocycles₂ A) (g : G) : A :=
  ∑ n : N, c ((n : G), g)

/-- A normalized pair of two-cocycles satisfying the additive modified Akizuki--Witt formula.

This relation is deliberately strict and representative-level.  In particular, it makes no claim
that every upper cocycle admits such a quotient cocycle. -/
structure IsAkizukiWitt₂Pair (A : Rep R G) (N : Subgroup G) [N.Normal]
    (cG : groupCohomology.cocycles₂ A)
    (cQ : groupCohomology.cocycles₂ (A.quotientToInvariants N)) : Prop where
  normalized_quotient : cQ (1, 1) = 0
  formula : ∀ g h : G,
    (cQ (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 =
      ∑ n : N, (cG (g, (n : G) * h) - cG (g, (n : G)))

/-- The kernel sum of a strict Akizuki--Witt pair is fixed by the normal subgroup. -/
private theorem akizukiWittKernelSum_fixed
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (cG : groupCohomology.cocycles₂ A)
    (cQ : groupCohomology.cocycles₂ (A.quotientToInvariants N))
    (hAW : IsAkizukiWitt₂Pair A N cG cQ) (g : G) :
    ∀ m : N,
      A.ρ (m : G) (akizukiWittKernelSum A N cG g) =
        akizukiWittKernelSum A N cG g := by
  letI : Module R A := A.hV2
  intro m
  have hm : QuotientGroup.mk' N (m : G) = 1 :=
    (QuotientGroup.eq_one_iff (m : G)).2 m.2
  have hzeroQ : cQ (QuotientGroup.mk' N (m : G),
      QuotientGroup.mk' N g) = 0 := by
    rw [hm]
    exact (groupCohomology.cocycles₂_map_one_fst cQ _).trans
      hAW.normalized_quotient
  have hdiff :
      (∑ n : N, (cG ((m : G), (n : G) * g) -
        cG ((m : G), (n : G)))) = 0 := by
    rw [← hAW.formula (m : G) g]
    exact congrArg Subtype.val hzeroQ
  have hc (n : N) :=
    (groupCohomology.mem_cocycles₂_iff (⇑cG)).1 cG.2
      (m : G) (n : G) g
  have hpoint (n : N) :
      A.ρ (m : G) (cG ((n : G), g)) =
        cG ((m : G) * (n : G), g) -
          (cG ((m : G), (n : G) * g) -
            cG ((m : G), (n : G))) := by
    have h := hc n
    calc
      A.ρ (m : G) (cG ((n : G), g)) =
          (A.ρ (m : G) (cG ((n : G), g)) +
            cG ((m : G), (n : G) * g)) -
              cG ((m : G), (n : G) * g) := by abel
      _ = (cG ((m : G) * (n : G), g) +
            cG ((m : G), (n : G))) -
              cG ((m : G), (n : G) * g) := by rw [← h]
      _ = cG ((m : G) * (n : G), g) -
          (cG ((m : G), (n : G) * g) -
            cG ((m : G), (n : G))) := by abel
  change A.ρ (m : G) (∑ n : N, cG ((n : G), g)) =
    ∑ n : N, cG ((n : G), g)
  rw [map_sum]
  calc
    (∑ n : N, A.ρ (m : G) (cG ((n : G), g))) =
        ∑ n : N, (cG ((m : G) * (n : G), g) -
          (cG ((m : G), (n : G) * g) -
            cG ((m : G), (n : G)))) := by
      apply Finset.sum_congr rfl
      intro n _
      exact hpoint n
    _ = (∑ n : N, cG ((m : G) * (n : G), g)) -
        ∑ n : N, (cG ((m : G), (n : G) * g) -
          cG ((m : G), (n : G))) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ n : N, cG ((n : G), g)) - 0 := by
      rw [hdiff]
      congr 1
      change (∑ n : N, cG (((m * n : N) : G), g)) =
        ∑ n : N, cG ((n : G), g)
      exact Equiv.sum_comp (Equiv.mulLeft m)
        (fun n : N => cG ((n : G), g))
    _ = ∑ n : N, cG ((n : G), g) := sub_zero _

/-- The kernel sum bundled in the quotient representation on subgroup invariants. -/
noncomputable def akizukiWittKernelSumInvariant
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (cG : groupCohomology.cocycles₂ A)
    (cQ : groupCohomology.cocycles₂ (A.quotientToInvariants N))
    (hAW : IsAkizukiWitt₂Pair A N cG cQ) (g : G) :
    A.quotientToInvariants N := by
  letI : Module R A := A.hV2
  refine ⟨akizukiWittKernelSum A N cG g, ?_⟩
  change ∀ m : N, _
  exact akizukiWittKernelSum_fixed A N cG cQ hAW g

/-- Summing the modified Akizuki--Witt formula over quotient representatives separates the upper
Nakayama sum from the quotient norm of the kernel sum. -/
private theorem akizukiWitt_doubleSum
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (T : N.LeftTransversal) (c : groupCohomology.cocycles₂ A) (g : G) :
    (∑ q : G ⧸ N, ∑ n : N,
        (c (transferRepresentative N T q, (n : G) * g) -
          c (transferRepresentative N T q, (n : G)))) =
      (∑ x : G, c (x, g)) -
        ∑ q : G ⧸ N,
          A.ρ (transferRepresentative N T q)
            (akizukiWittKernelSum A N c g) := by
  letI : Module R A := A.hV2
  have hc (q : G ⧸ N) (n : N) :=
    (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2
      (transferRepresentative N T q) (n : G) g
  calc
    (∑ q : G ⧸ N, ∑ n : N,
        (c (transferRepresentative N T q, (n : G) * g) -
          c (transferRepresentative N T q, (n : G)))) =
        ∑ q : G ⧸ N, ∑ n : N,
          (c (transferRepresentative N T q * (n : G), g) -
            A.ρ (transferRepresentative N T q) (c ((n : G), g))) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro n _
      have h := hc q n
      apply (sub_eq_sub_iff_add_eq_add).2
      simpa [add_comm] using h.symm
    _ = (∑ q : G ⧸ N, ∑ n : N,
          c (transferRepresentative N T q * (n : G), g)) -
        ∑ q : G ⧸ N, ∑ n : N,
          A.ρ (transferRepresentative N T q) (c ((n : G), g)) := by
      simp_rw [Finset.sum_sub_distrib]
    _ = (∑ q : G ⧸ N, ∑ n : N,
          c (transferRepresentative N T q * (n : G), g)) -
        ∑ q : G ⧸ N,
          A.ρ (transferRepresentative N T q)
            (akizukiWittKernelSum A N c g) := by
      rw [akizukiWittKernelSum]
      simp_rw [map_sum]
    _ = (∑ x : G, c (x, g)) -
        ∑ q : G ⧸ N,
          A.ρ (transferRepresentative N T q)
            (akizukiWittKernelSum A N c g) := by
      congr 1
      letI : Fintype T.1 := Fintype.ofFinite T.1
      calc
        (∑ q : G ⧸ N, ∑ n : N,
            c (transferRepresentative N T q * (n : G), g)) =
            ∑ t : T.1, ∑ n : N, c ((t : G) * (n : G), g) := by
          simpa only [transferRepresentative] using
            Equiv.sum_comp T.2.leftQuotientEquiv
              (fun t : T.1 => ∑ n : N, c ((t : G) * (n : G), g))
        _ = ∑ p : T.1 × N, c ((p.1 : G) * (p.2 : G), g) :=
          (Fintype.sum_prod_type
            (fun p : T.1 × N => c ((p.1 : G) * (p.2 : G), g))).symm
        _ = ∑ x : G, c (x, g) := by
          let e : T.1 × N ≃ G := T.2.equiv.symm
          exact Fintype.sum_equiv e
            (fun p : T.1 × N => c ((p.1 : G) * (p.2 : G), g))
            (fun x : G => c (x, g)) (fun p => by
              rw [Subgroup.IsComplement.equiv_symm_apply])

end GenericCoefficients

section IntegralNakayama

/-!
The Nakayama-sum comparison below stays over `ℤ` at `Type 0`: it is stated against
`nakayamaCocycleSum` from `Otriangle.LFB.Tate.Nakayama`, whose interface is still fixed at
integral coefficients.  It reuses the (now universe-polymorphic) declarations above at
`R := ℤ`, `u := 0`.
-/

variable {G : Type} [Group G] [Fintype G]

attribute [local instance] awSubgroupFintype awQuotientFintype

/-- For a strict Akizuki--Witt pair, the upper Nakayama sum minus the quotient Nakayama sum is the
norm of the invariant-valued kernel sum. -/
theorem nakayamaCocycleSum_sub_aw₂_eq_norm
    (A : Rep ℤ G) (N : Subgroup G) [N.Normal]
    (cG : groupCohomology.cocycles₂ A)
    (cQ : groupCohomology.cocycles₂ (A.quotientToInvariants N))
    (hAW : IsAkizukiWitt₂Pair A N cG cQ) (g : G) :
    let sG : A.quotientToInvariants N :=
      ⟨nakayamaCocycleSum A cG g,
        fun n => nakayamaCocycleSum_mem_invariants A cG g (n : G)⟩
    (Rep.norm (A.quotientToInvariants N)).hom
        (akizukiWittKernelSumInvariant A N cG cQ hAW g) =
      sG - nakayamaCocycleSum (A.quotientToInvariants N) cQ
        (QuotientGroup.mk' N g) := by
  classical
  letI : Module ℤ A := A.hV2
  let T : N.LeftTransversal := default
  let z : A.quotientToInvariants N :=
    akizukiWittKernelSumInvariant A N cG cQ hAW g
  let sG : A.quotientToInvariants N :=
    ⟨nakayamaCocycleSum A cG g,
      fun n => nakayamaCocycleSum_mem_invariants A cG g (n : G)⟩
  dsimp only
  apply Subtype.ext
  rw [Rep.norm_apply]
  simp only [Representation.norm, LinearMap.sum_apply, Submodule.coe_sub,
    Submodule.coe_sum]
  have haction (q : G ⧸ N) :
      (((A.quotientToInvariants N).ρ q) z).1 =
        A.ρ (transferRepresentative N T q) z.1 := by
    conv_lhs => rw [← transferRepresentative_quotient N T q]
    rfl
  have hz : z.1 = akizukiWittKernelSum A N cG g := by
    rfl
  have hbottom :
      (nakayamaCocycleSum (A.quotientToInvariants N) cQ
        (QuotientGroup.mk' N g)).1 =
        ∑ q : G ⧸ N, ∑ n : N,
          (cG (transferRepresentative N T q, (n : G) * g) -
            cG (transferRepresentative N T q, (n : G))) := by
    rw [nakayamaCocycleSum]
    simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro q _
    conv_lhs => rw [← transferRepresentative_quotient N T q]
    exact hAW.formula (transferRepresentative N T q) g
  have hnorm :
      (∑ q : G ⧸ N, (((A.quotientToInvariants N).ρ q) z).1) =
        ∑ q : G ⧸ N,
          A.ρ (transferRepresentative N T q)
            (akizukiWittKernelSum A N cG g) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [haction q, hz]
  rw [hnorm, hbottom]
  change (∑ q : G ⧸ N,
      A.ρ (transferRepresentative N T q)
        (akizukiWittKernelSum A N cG g)) =
    nakayamaCocycleSum A cG g -
      ∑ q : G ⧸ N, ∑ n : N,
        (cG (transferRepresentative N T q, (n : G) * g) -
          cG (transferRepresentative N T q, (n : G)))
  rw [nakayamaCocycleSum]
  have hdouble := akizukiWitt_doubleSum A N T cG g
  rw [hdouble]
  abel

end IntegralNakayama

end LocalFieldBasics
