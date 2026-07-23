import Otriangle.LFB.Tate.AkizukiWitt

/-!
# Admissible Akizuki--Witt descent

This module defines the raw modified Akizuki--Witt formula on a quotient and isolates the exact
admissibility condition under which it descends to an invariant-valued quotient two-cocycle.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The noncomputable finite structure on a subgroup of the finite ambient group. -/
noncomputable local instance awDescentSubgroupFintype (N : Subgroup G) : Fintype N :=
  Fintype.ofFinite N

/-- The representative-independent raw modified Akizuki--Witt sum. -/
noncomputable def awRaw (A : Rep R G) (N : Subgroup G) [N.Normal]
    (α : G × G → A) (g : G) (q : G ⧸ N) : A :=
  Quotient.liftOn' q
    (fun h => ∑ n : N, (α (g, (n : G) * h) - α (g, (n : G))))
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
        (∑ n : N, α (g, (n : G) * a)) =
            ∑ n : N, α (g, (((n * z : N) : G) * a)) :=
          (Equiv.sum_comp (Equiv.mulRight z)
            (fun n : N => α (g, (n : G) * a))).symm
        _ = ∑ n : N, α (g, (n : G) * ((z : G) * a)) := by
          simp only [Subgroup.coe_mul, mul_assoc]
    )

/-- Evaluation of the raw sum on a quotient representative. -/
@[simp]
theorem awRaw_mk (A : Rep R G) (N : Subgroup G) [N.Normal]
    (α : G × G → A) (g h : G) :
    awRaw A N α g (QuotientGroup.mk' N h) =
      ∑ n : N, (α (g, (n : G) * h) - α (g, (n : G))) := rfl

/-- The raw modified Akizuki--Witt sum of a two-cocycle satisfies the mixed cocycle identity. -/
theorem awRaw_mixed_cocycle (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (g h : G) (q : G ⧸ N) :
    awRaw A N c (g * h) q + awRaw A N c g (QuotientGroup.mk' N h) =
      A.ρ g (awRaw A N c h q) +
        awRaw A N c g (QuotientGroup.mk' N h * q) := by
  induction q using QuotientGroup.induction_on with
  | H j =>
    change
      awRaw A N c (g * h) (QuotientGroup.mk' N j) +
          awRaw A N c g (QuotientGroup.mk' N h) =
        A.ρ g (awRaw A N c h (QuotientGroup.mk' N j)) +
          awRaw A N c g (QuotientGroup.mk' N (h * j))
    rw [awRaw_mk, awRaw_mk, awRaw_mk, awRaw_mk]
    have hc (n : N) (x : G) :=
      (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 g h ((n : G) * x)
    have hpoint (n : N) :
        c (g * h, (n : G) * j) - c (g * h, (n : G)) =
          A.ρ g (c (h, (n : G) * j) - c (h, (n : G))) +
            (c (g, h * ((n : G) * j)) - c (g, h * (n : G))) := by
      have h₁ := hc n j
      have h₀ := hc n 1
      simp only [mul_one] at h₀
      have h₁' : c (g * h, (n : G) * j) =
          A.ρ g (c (h, (n : G) * j)) + c (g, h * ((n : G) * j)) - c (g, h) :=
        (eq_sub_iff_add_eq).2 h₁
      have h₀' : c (g * h, (n : G)) =
          A.ρ g (c (h, (n : G))) + c (g, h * (n : G)) - c (g, h) :=
        (eq_sub_iff_add_eq).2 h₀
      rw [h₁', h₀', map_sub]
      abel
    have hsumPoint :
        (∑ n : N, (c (g * h, (n : G) * j) - c (g * h, (n : G)))) =
          (∑ n : N, A.ρ g (c (h, (n : G) * j) - c (h, (n : G)))) +
            ∑ n : N, (c (g, h * ((n : G) * j)) - c (g, h * (n : G))) := by
      calc
        _ = ∑ n : N,
            (A.ρ g (c (h, (n : G) * j) - c (h, (n : G))) +
              (c (g, h * ((n : G) * j)) - c (g, h * (n : G)))) := by
          apply Finset.sum_congr rfl
          intro n _
          exact hpoint n
        _ = _ := Finset.sum_add_distrib
    let e : N ≃ N := (MulAut.conjNormal h).toEquiv
    have he (n : N) : ((e n : N) : G) = h * (n : G) * h⁻¹ := by
      exact MulAut.conjNormal_apply h n
    have hconjJ :
        (∑ n : N, c (g, h * ((n : G) * j))) =
          ∑ n : N, c (g, (n : G) * (h * j)) := by
      calc
        _ = ∑ n : N, c (g, ((e n : N) : G) * (h * j)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [he]
          simp [mul_assoc]
        _ = _ := Equiv.sum_comp e
          (fun n : N => c (g, (n : G) * (h * j)))
    have hconjOne :
        (∑ n : N, c (g, h * (n : G))) =
          ∑ n : N, c (g, (n : G) * h) := by
      calc
        _ = ∑ n : N, c (g, ((e n : N) : G) * h) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [he]
          simp [mul_assoc]
        _ = _ := Equiv.sum_comp e
          (fun n : N => c (g, (n : G) * h))
    rw [hsumPoint]
    simp_rw [map_sum, map_sub]
    have hsplitMap :
        (∑ n : N, (A.ρ g (c (h, (n : G) * j)) - A.ρ g (c (h, (n : G))))) =
          (∑ n : N, A.ρ g (c (h, (n : G) * j))) -
            ∑ n : N, A.ρ g (c (h, (n : G))) := by
      simp [Finset.sum_sub_distrib]
    have hsplitConj :
        (∑ n : N, (c (g, h * ((n : G) * j)) - c (g, h * (n : G)))) =
          (∑ n : N, c (g, h * ((n : G) * j))) -
            ∑ n : N, c (g, h * (n : G)) := by
      simp [Finset.sum_sub_distrib]
    have hsplitH :
        (∑ n : N, (c (g, (n : G) * h) - c (g, (n : G)))) =
          (∑ n : N, c (g, (n : G) * h)) - ∑ n : N, c (g, (n : G)) := by
      simp [Finset.sum_sub_distrib]
    have hsplitHJ :
        (∑ n : N, (c (g, (n : G) * (h * j)) - c (g, (n : G)))) =
          (∑ n : N, c (g, (n : G) * (h * j))) - ∑ n : N, c (g, (n : G)) := by
      simp [Finset.sum_sub_distrib]
    rw [hsplitMap, hsplitConj, hsplitH, hsplitHJ, hconjJ, hconjOne]
    abel

/-- The admissibility condition for the modified Akizuki--Witt construction: every kernel sum is
fixed by the normal subgroup. -/
def IsAkizukiWittAdmissible (A : Rep R G) (N : Subgroup G)
    (c : groupCohomology.cocycles₂ A) : Prop :=
  ∀ g : G, ∀ m : N,
    A.ρ (m : G) (akizukiWittKernelSum A N c g) =
      akizukiWittKernelSum A N c g

/-- On a subgroup element, the raw sum is the defect of invariance of the kernel sum. -/
private theorem awRaw_subgroup_eq_kernelSum_sub_action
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

/-- Admissibility is equivalent to the raw mixed cocycle vanishing when its first argument lies
in the normal subgroup. -/
theorem isAkizukiWittAdmissible_iff_awRaw_subgroup
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) :
    IsAkizukiWittAdmissible A N c ↔
      ∀ m : N, ∀ q : G ⧸ N, awRaw A N c (m : G) q = 0 := by
  constructor
  · intro hc m q
    induction q using QuotientGroup.induction_on with
    | H h =>
      change awRaw A N c (m : G) (QuotientGroup.mk' N h) = 0
      rw [awRaw_subgroup_eq_kernelSum_sub_action]
      rw [hc h m]
      exact sub_self _
  · intro hc g m
    have hzero := hc m (QuotientGroup.mk' N g)
    rw [awRaw_subgroup_eq_kernelSum_sub_action] at hzero
    exact (sub_eq_zero.mp hzero).symm

/-- The raw sum vanishes at the identity quotient element. -/
private theorem awRaw_one (A : Rep R G) (N : Subgroup G) [N.Normal]
    (α : G × G → A) (g : G) : awRaw A N α g 1 = 0 := by
  change awRaw A N α g (QuotientGroup.mk' N 1) = 0
  rw [awRaw_mk]
  simp

/-- An admissible raw cocycle is constant under right multiplication of its first argument by the
normal subgroup. -/
private theorem awRaw_mul_subgroup (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c)
    (g : G) (m : N) (q : G ⧸ N) :
    awRaw A N c (g * (m : G)) q = awRaw A N c g q := by
  have hm : QuotientGroup.mk' N (m : G) = 1 :=
    (QuotientGroup.eq_one_iff (m : G)).2 m.2
  have hzero := (isAkizukiWittAdmissible_iff_awRaw_subgroup A N c).1 hc
  have h := awRaw_mixed_cocycle A N c g (m : G) q
  rw [hm, awRaw_one, hzero m] at h
  simpa using h

/-- Every value of an admissible raw cocycle is fixed by the normal subgroup. -/
private theorem awRaw_mem_invariants (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c)
    (g : G) (q : G ⧸ N) :
    ∀ m : N, A.ρ (m : G) (awRaw A N c g q) = awRaw A N c g q := by
  intro m
  have hzero := (isAkizukiWittAdmissible_iff_awRaw_subgroup A N c).1 hc
  have h := awRaw_mixed_cocycle A N c (m : G) g q
  rw [hzero m, hzero m] at h
  simp only [add_zero] at h
  let z : N := MulAut.conjNormal g⁻¹ m
  have hz : (z : G) = g⁻¹ * (m : G) * g := by
    change ((MulAut.conjNormal g⁻¹ m : N) : G) = g⁻¹ * (m : G) * g
    simpa only [inv_inv] using (MulAut.conjNormal_apply g⁻¹ m)
  have hmg : (m : G) * g = g * (z : G) := by
    rw [hz]
    simp [mul_assoc]
  rw [hmg, awRaw_mul_subgroup A N c hc g z q] at h
  exact h.symm

/-- The invariant-valued raw cocycle descended in its first variable. -/
private noncomputable def awDescended
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c)
    (q r : G ⧸ N) : A.quotientToInvariants N :=
  Quotient.liftOn' q
    (fun g => ⟨awRaw A N c g r, awRaw_mem_invariants A N c hc g r⟩)
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      let m : N := ⟨a⁻¹ * b, hab⟩
      have hb : a * (m : G) = b := by
        dsimp [m]
        simp
      apply Subtype.ext
      change awRaw A N c a r = awRaw A N c b r
      rw [← hb]
      exact (awRaw_mul_subgroup A N c hc a m r).symm)

/-- Evaluation of the descended raw cocycle on a quotient representative. -/
@[simp]
private theorem awDescended_mk
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c)
    (g : G) (q : G ⧸ N) :
    awDescended A N c hc (QuotientGroup.mk' N g) q =
      ⟨awRaw A N c g q, awRaw_mem_invariants A N c hc g q⟩ := rfl

/-- The modified Akizuki--Witt quotient two-cocycle attached to an admissible upper cocycle. -/
noncomputable def aw₂ (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c) :
    groupCohomology.cocycles₂ (A.quotientToInvariants N) := by
  let f : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N :=
    fun qr => awDescended A N c hc qr.1 qr.2
  refine ⟨f, ?_⟩
  rw [groupCohomology.mem_cocycles₂_iff]
  intro q r t
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction r using QuotientGroup.induction_on with
    | H h =>
      induction t using QuotientGroup.induction_on with
      | H j =>
        apply Subtype.ext
        change
          awRaw A N c (g * h) (QuotientGroup.mk' N j) +
              awRaw A N c g (QuotientGroup.mk' N h) =
            A.ρ g (awRaw A N c h (QuotientGroup.mk' N j)) +
              awRaw A N c g (QuotientGroup.mk' N (h * j))
        exact awRaw_mixed_cocycle A N c g h (QuotientGroup.mk' N j)

/-- Evaluation of the descended Akizuki--Witt cocycle on quotient representatives. -/
@[simp]
theorem aw₂_mk (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c)
    (g h : G) :
    ((aw₂ A N c hc) (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 =
      awRaw A N c g (QuotientGroup.mk' N h) := rfl

/-- The quotient cocycle constructed from an admissible upper cocycle forms a strict
Akizuki--Witt pair with it. -/
theorem isAkizukiWitt₂Pair_aw₂
    (A : Rep R G) (N : Subgroup G) [N.Normal]
    (c : groupCohomology.cocycles₂ A) (hc : IsAkizukiWittAdmissible A N c) :
    IsAkizukiWitt₂Pair A N c (aw₂ A N c hc) where
  normalized_quotient := by
    apply Subtype.ext
    change awRaw A N c 1 1 = 0
    exact awRaw_one A N c 1
  formula := by
    intro g h
    rw [aw₂_mk, awRaw_mk]

end LocalFieldBasics
