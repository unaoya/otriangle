import Otriangle.LFB.Tate.AkizukiWittDescent

/-!
# Degree-one Akizuki--Witt descent

This module implements the additive degree-one Akizuki--Witt construction and its compatibility
with coboundaries.

## Main results

- `awOneRaw`: the representative-independent raw degree-one Akizuki--Witt sum.
- `aw₁`: the invariant-valued quotient cochain attached to an admissible upper coboundary.
- `awRaw_d₁₂_eq_d₁₂_aw₁`: compatibility of the raw construction with coboundaries.
- `isAkizukiWitt₂Pair_d₁₂_aw₁`: the resulting strict Akizuki--Witt pair.
- `awOneRaw_normalized_surjective`: normalized surjectivity of the raw construction.
- `aw₁_surjective_normalized`: normalized surjectivity for invariant-valued quotient cochains.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awOneSubgroupFintype
    (N : Subgroup G) : Fintype N := Fintype.ofFinite N

/-- The classical decidable equality on the finite ambient group used by the selector. -/
noncomputable local instance awOneGroupDecidableEq : DecidableEq G := Classical.decEq G

/-- The classical decidable equality on a subgroup used by the one-point support calculation. -/
noncomputable local instance awOneSubgroupDecidableEq
    (N : Subgroup G) : DecidableEq N := Classical.decEq N

/-- The classical decidable equality on the quotient used by the normalized selector. -/
noncomputable local instance awOneQuotientDecidableEq
    (N : Subgroup G) : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)

/-- **(Taïbi, Definition 3.1.4, additive form)** The representative-independent degree-one
Akizuki--Witt sum. -/
noncomputable def awOneRaw (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A) (q : G ⧸ N) : A :=
  Quotient.liftOn' q
    (fun h => ∑ n : N, (β ((n : G) * h) - β (n : G)))
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      let z : N := ⟨b * a⁻¹, Subgroup.Normal.mem_comm (inferInstance : N.Normal) hab⟩
      have hb : (z : G) * a = b := by
        dsimp [z]
        simp
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      rw [← hb]
      calc
        (∑ n : N, β ((n : G) * a)) =
            ∑ n : N, β (((n * z : N) : G) * a) :=
          (Equiv.sum_comp (Equiv.mulRight z)
            (fun n : N => β ((n : G) * a))).symm
        _ = ∑ n : N, β ((n : G) * ((z : G) * a)) := by
          simp only [Subgroup.coe_mul, mul_assoc]
    )

/-- **(Taïbi, Definition 3.1.4, additive form)** Evaluation of the degree-one raw sum on a
quotient representative. -/
@[simp]
theorem awOneRaw_mk (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A) (h : G) :
    awOneRaw A N β (QuotientGroup.mk' N h) =
      ∑ n : N, (β ((n : G) * h) - β (n : G)) := rfl

/-- The degree-one raw sum is normalized at the identity quotient element. -/
private theorem awOneRaw_one (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A) : awOneRaw A N β 1 = 0 := by
  change awOneRaw A N β (QuotientGroup.mk' N 1) = 0
  rw [awOneRaw_mk]
  simp

/-- On the subgroup, the upper coboundary raw sum is the invariance defect of the degree-one raw
sum. -/
private theorem awRaw_coboundary_subgroup
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A) (m : N) (q : G ⧸ N) :
    awRaw A N
        (⟨groupCohomology.d₁₂ A β,
          groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
          groupCohomology.cocycles₂ A)
        (m : G) q =
      A.ρ (m : G) (awOneRaw A N β q) - awOneRaw A N β q := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    change
      awRaw A N (groupCohomology.d₁₂ A β) (m : G) (QuotientGroup.mk' N h) =
        A.ρ (m : G) (awOneRaw A N β (QuotientGroup.mk' N h)) -
          awOneRaw A N β (QuotientGroup.mk' N h)
    rw [awRaw_mk, awOneRaw_mk]
    have hpoint (n : N) :
        (groupCohomology.d₁₂ A β) ((m : G), (n : G) * h) -
            (groupCohomology.d₁₂ A β) ((m : G), (n : G)) =
          A.ρ (m : G) (β ((n : G) * h) - β (n : G)) -
            (β (((m * n : N) : G) * h) - β ((m * n : N) : G)) := by
      simp only [groupCohomology.d₁₂_hom_apply, map_sub, Subgroup.coe_mul]
      simp only [mul_assoc]
      abel
    calc
      (∑ n : N,
          ((groupCohomology.d₁₂ A β) ((m : G), (n : G) * h) -
            (groupCohomology.d₁₂ A β) ((m : G), (n : G)))) =
          ∑ n : N,
            (A.ρ (m : G) (β ((n : G) * h) - β (n : G)) -
              (β (((m * n : N) : G) * h) - β ((m * n : N) : G))) := by
        apply Finset.sum_congr rfl
        intro n _
        exact hpoint n
      _ = (∑ n : N, A.ρ (m : G) (β ((n : G) * h) - β (n : G))) -
          ∑ n : N,
            (β (((m * n : N) : G) * h) - β ((m * n : N) : G)) := by
        simp only [Finset.sum_sub_distrib]
      _ = A.ρ (m : G) (∑ n : N, (β ((n : G) * h) - β (n : G))) -
          ∑ n : N, (β ((n : G) * h) - β (n : G)) := by
        rw [map_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft m)
          (fun n : N => β ((n : G) * h) - β (n : G))

/-- Admissibility of the upper coboundary makes every degree-one raw value invariant. -/
private theorem awOneRaw_mem_invariants
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A)
    (hβ : IsAkizukiWittAdmissible A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A))
    (q : G ⧸ N) :
    ∀ m : N, A.ρ (m : G) (awOneRaw A N β q) = awOneRaw A N β q := by
  intro m
  have hzero :=
    (isAkizukiWittAdmissible_iff_awRaw_subgroup A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A)).1 hβ m q
  rw [awRaw_coboundary_subgroup] at hzero
  exact sub_eq_zero.mp hzero

/-- **(Taïbi, Definition 3.1.4, additive form)** The invariant-valued degree-one
Akizuki--Witt cochain of an admissible upper coboundary. -/
noncomputable def aw₁ (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A)
    (hβ : IsAkizukiWittAdmissible A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A)) :
    G ⧸ N → A.quotientToInvariants N :=
  fun q => ⟨awOneRaw A N β q, awOneRaw_mem_invariants A N β hβ q⟩

/-- **(Taïbi, Definition 3.1.4, additive form)** Evaluation of the invariant-valued degree-one
cochain on a quotient representative. -/
@[simp]
theorem aw₁_mk (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A)
    (hβ : IsAkizukiWittAdmissible A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A))
    (h : G) :
    ((aw₁ A N β hβ) (QuotientGroup.mk' N h)).1 =
      ∑ n : N, (β ((n : G) * h) - β (n : G)) := rfl

/-- **(Taïbi, Proposition 3.1.5, additive form)** The raw Akizuki--Witt sum of an upper
coboundary is the quotient coboundary of the degree-one Akizuki--Witt cochain. -/
theorem awRaw_d₁₂_eq_d₁₂_aw₁
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A)
    (hβ : IsAkizukiWittAdmissible A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A))
    (g : G) (q : G ⧸ N) :
    awRaw A N
        (⟨groupCohomology.d₁₂ A β,
          groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
          groupCohomology.cocycles₂ A)
        g q =
      ((groupCohomology.d₁₂ (A.quotientToInvariants N) (aw₁ A N β hβ))
        (QuotientGroup.mk' N g, q)).1 := by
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

/-- **(Taïbi, Proposition 3.1.5, additive form)** The upper coboundary and quotient coboundary
form a strict Akizuki--Witt pair. -/
theorem isAkizukiWitt₂Pair_d₁₂_aw₁
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (β : G → A)
    (hβ : IsAkizukiWittAdmissible A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A)) :
    IsAkizukiWitt₂Pair A N
      (⟨groupCohomology.d₁₂ A β,
        groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
        groupCohomology.cocycles₂ A)
      (⟨groupCohomology.d₁₂ (A.quotientToInvariants N) (aw₁ A N β hβ),
        groupCohomology.d₁₂_apply_mem_cocycles₂ (aw₁ A N β hβ)⟩ :
        groupCohomology.cocycles₂ (A.quotientToInvariants N)) where
  normalized_quotient := by
    apply Subtype.ext
    have hraw :
        awRaw A N
            (⟨groupCohomology.d₁₂ A β,
              groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
              groupCohomology.cocycles₂ A)
            1 1 = 0 := by
      change
        awRaw A N (groupCohomology.d₁₂ A β) 1 (QuotientGroup.mk' N 1) = 0
      rw [awRaw_mk]
      simp
    exact
      (awRaw_d₁₂_eq_d₁₂_aw₁ A N β hβ 1 1).symm.trans hraw
  formula := by
    intro g h
    exact
      (awRaw_d₁₂_eq_d₁₂_aw₁ A N β hβ g (QuotientGroup.mk' N h)).symm.trans
        (awRaw_mk A N
          (⟨groupCohomology.d₁₂ A β,
            groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
            groupCohomology.cocycles₂ A)
          g h)

/-- A normalized choice of representative for every quotient element. -/
private noncomputable def awOneRepresentative (N : Subgroup G) [N.Normal]
    (q : G ⧸ N) : G :=
  if _h : q = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective N q)

/-- The normalized representative maps to the quotient element it represents. -/
private theorem awOneRepresentative_mk {H : Type u} [Group H]
    (N : Subgroup H) [N.Normal] (q : H ⧸ N) :
    QuotientGroup.mk' N (awOneRepresentative N q) = q := by
  classical
  by_cases h : q = 1
  · simp [awOneRepresentative, h]
  · simp only [awOneRepresentative, h, ↓reduceDIte]
    exact Classical.choose_spec (QuotientGroup.mk'_surjective N q)

/-- The chosen representative of the identity quotient element is the identity. -/
@[simp]
private theorem awOneRepresentative_one {H : Type u} [Group H]
    (N : Subgroup H) [N.Normal] :
    awOneRepresentative N 1 = 1 := by
  simp [awOneRepresentative]

/-- A cochain supported on the normalized quotient representatives. -/
private noncomputable def awOneLift (A : Rep R G) (N : Subgroup G) [N.Normal]
    (b : G ⧸ N → A) (g : G) : A :=
  if g = awOneRepresentative N (QuotientGroup.mk' N g)
    then b (QuotientGroup.mk' N g)
    else 0

/-- The representative-supported lift vanishes on the normal subgroup when the quotient cochain
is normalized. -/
private theorem awOneLift_subgroup
    {H : Type u} [Group H] (A : Rep R H) (N : Subgroup H) [N.Normal]
    (b : H ⧸ N → A) (hb : b 1 = 0) (m : N) :
    awOneLift A N b (m : H) = 0 := by
  classical
  have hm : QuotientGroup.mk' N (m : H) = 1 :=
    (QuotientGroup.eq_one_iff (m : H)).2 m.2
  unfold awOneLift
  rw [hm, awOneRepresentative_one]
  by_cases h : (m : H) = 1
  · simp [h, hb]
  · simp [h]

/-- On a translated chosen representative, the lift is nonzero exactly at the identity subgroup
element. -/
private theorem awOneLift_mul_representative
    {H : Type u} [Group H] (A : Rep R H) (N : Subgroup H) [N.Normal]
    (b : H ⧸ N → A) (n : N) (q : H ⧸ N) :
    awOneLift A N b ((n : H) * awOneRepresentative N q) =
      if n = 1 then b q else 0 := by
  classical
  have hmk :
      QuotientGroup.mk' N ((n : H) * awOneRepresentative N q) = q := by
    have hn : QuotientGroup.mk' N (n : H) = 1 :=
      (QuotientGroup.eq_one_iff (n : H)).2 n.2
    rw [map_mul, hn, awOneRepresentative_mk, one_mul]
  have heq :
      ((n : H) * awOneRepresentative N q = awOneRepresentative N q) ↔ n = 1 := by
    constructor
    · intro h
      apply Subtype.ext
      have h' := congrArg (fun x : H => x * (awOneRepresentative N q)⁻¹) h
      simpa [mul_assoc] using h'
    · intro h
      subst n
      simp
  unfold awOneLift
  rw [hmk]
  simp only [heq]

/-- The representative-supported lift has prescribed degree-one Akizuki--Witt raw sum. -/
private theorem awOneRaw_awOneLift
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (b : G ⧸ N → A) (hb : b 1 = 0) :
    awOneRaw A N (awOneLift A N b) = b := by
  funext q
  conv_lhs => rw [← awOneRepresentative_mk N q]
  rw [awOneRaw_mk]
  simp_rw [awOneLift_mul_representative A N b]
  simp_rw [awOneLift_subgroup A N b hb]
  simp

/-- **(Taïbi, Lemma 3.1.6, additive form)** Every normalized quotient one-cochain is the
degree-one Akizuki--Witt raw sum of a normalized upper one-cochain. -/
theorem awOneRaw_normalized_surjective
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (b : G ⧸ N → A) (hb : b 1 = 0) :
    ∃ β : G → A, β 1 = 0 ∧ awOneRaw A N β = b := by
  refine ⟨awOneLift A N b, ?_, awOneRaw_awOneLift A N b hb⟩
  simpa using awOneLift_subgroup A N b hb (1 : N)

/-- **(Taïbi, Lemma 3.1.6, additive form)** Every normalized invariant-valued quotient
one-cochain is the degree-one Akizuki--Witt cochain of a normalized upper cochain with admissible
coboundary. -/
theorem aw₁_surjective_normalized
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (b : G ⧸ N → A.quotientToInvariants N) (hb : b 1 = 0) :
    ∃ (β : G → A)
      (hβ : IsAkizukiWittAdmissible A N
        (⟨groupCohomology.d₁₂ A β,
          groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
          groupCohomology.cocycles₂ A)),
      β 1 = 0 ∧ aw₁ A N β hβ = b := by
  have hbval : (fun q => (b q).1) 1 = 0 := by
    have h := congrArg Subtype.val hb
    simpa using h
  obtain ⟨β, hβone, hraw⟩ :=
    awOneRaw_normalized_surjective A N (fun q => (b q).1) hbval
  have hβ :
      IsAkizukiWittAdmissible A N
        (⟨groupCohomology.d₁₂ A β,
          groupCohomology.d₁₂_apply_mem_cocycles₂ β⟩ :
          groupCohomology.cocycles₂ A) := by
    rw [isAkizukiWittAdmissible_iff_awRaw_subgroup]
    intro m q
    rw [awRaw_coboundary_subgroup, congrFun hraw q]
    exact sub_eq_zero.mpr ((b q).2 m)
  refine ⟨β, hβ, hβone, ?_⟩
  funext q
  apply Subtype.ext
  exact congrFun hraw q

end LocalFieldBasics
