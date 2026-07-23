import Otriangle.LFB.Tate.Nakayama

/-!
# Corestriction identity for the Nakayama cocycle sum

The explicit cochain form of the projection formula `cor(x ⌣ res c) = cor(x) ⌣ c` in the
degrees used by the Nakayama map: applying the coset-representative relative norm to the
Nakayama sum of the restricted cocycle recovers the Nakayama sum of the ambient cocycle,
as an exact identity of module elements — no passage to the norm quotient is needed.
This is the computational heart of the restriction-side Nakayama square (N0 step 3 and the
transfer coordinate theorem T3 both consume it).

## Main results

* `LocalFieldBasics.quotientProdSubgroupEquiv`: the representative factorisation
  `(G ⧸ H) × H ≃ G`.
* `LocalFieldBasics.nakayamaCocycleSum_corestriction`: the exact corestriction identity.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- 剰余類代表と部分群の積分解 `(G ⧸ H) × H ≃ G`（代表 = `Quotient.out`）。 -/
noncomputable def quotientProdSubgroupEquiv (H : Subgroup G) :
    (G ⧸ H) × H ≃ G where
  toFun x := x.1.out * x.2
  invFun g := ⟨QuotientGroup.mk g,
    ⟨(QuotientGroup.mk g : G ⧸ H).out⁻¹ * g, by
      rw [← QuotientGroup.eq]
      simp⟩⟩
  left_inv := by
    rintro ⟨q, h⟩
    have hq : QuotientGroup.mk (q.out * (h : G)) = q := by
      rw [← QuotientGroup.out_eq' q, QuotientGroup.mk_mul_of_mem]
      · simp
      · exact h.2
    refine Prod.ext ?_ ?_
    · exact hq
    · apply Subtype.ext
      change (QuotientGroup.mk (q.out * (h : G)) : G ⧸ H).out⁻¹ *
        (q.out * (h : G)) = (h : G)
      rw [hq]
      group
  right_inv g := by
    change (QuotientGroup.mk g : G ⧸ H).out *
      ((QuotientGroup.mk g : G ⧸ H).out⁻¹ * g) = g
    group

/-- **Nakayama cocycle 和の corestriction 恒等式（要素レベル・厳密）**:
部分群 `H` に制限した cocycle の Nakayama 和に剰余類代表の相対ノルムを施すと、
全体群の Nakayama 和に一致する。射影公式 `cor(x ⌣ res c) = cor(x) ⌣ c` の
明示 cochain 版であり、剰余への商や norm 補正なしに `A` の要素として成立する。 -/
theorem nakayamaCocycleSum_corestriction (A : Rep R G) (H : Subgroup G)
    [Fintype H] [Fintype (G ⧸ H)] (c : groupCohomology.cocycles₂ A) (h₀ : H) :
    (∑ q : G ⧸ H, A.ρ q.out
        (nakayamaCocycleSum (Rep.res H.subtype A)
          (groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A)) c)
          h₀)) =
      nakayamaCocycleSum A c (h₀ : G) := by
  classical
  -- 制限 cocycle の Nakayama 和は H 上の和
  have hres : nakayamaCocycleSum (Rep.res H.subtype A)
      (groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A)) c) h₀ =
      ∑ h : H, c ((h : G), (h₀ : G)) := by
    rw [nakayamaCocycleSum]
    apply Finset.sum_congr rfl
    intro h _
    rfl
  rw [hres]
  -- cocycle 恒等式で展開
  have hstep : ∀ (r : G) (h : H),
      A.ρ r (c ((h : G), (h₀ : G))) =
        c (r * (h : G), (h₀ : G)) + c (r, (h : G)) -
          c (r, (h : G) * (h₀ : G)) := by
    intro r h
    have hc := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 r (h : G) (h₀ : G)
    exact (eq_sub_iff_add_eq).2 hc.symm
  calc
    (∑ q : G ⧸ H, A.ρ q.out (∑ h : H, c ((h : G), (h₀ : G)))) =
        ∑ q : G ⧸ H, ∑ h : H,
          (c (q.out * (h : G), (h₀ : G)) + c (q.out, (h : G)) -
            c (q.out, (h : G) * (h₀ : G))) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [map_sum]
      exact Finset.sum_congr rfl fun h _ => hstep q.out h
    _ = (∑ q : G ⧸ H, ∑ h : H, c (q.out * (h : G), (h₀ : G))) +
        ((∑ q : G ⧸ H, ∑ h : H, c (q.out, (h : G))) -
          (∑ q : G ⧸ H, ∑ h : H, c (q.out, (h : G) * (h₀ : G)))) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    _ = (∑ g : G, c (g, (h₀ : G))) + 0 := by
      congr 1
      · -- 主項: (q, h) ↦ q.out * h の再指数化
        rw [← Equiv.sum_comp (quotientProdSubgroupEquiv H)
          (fun g => c (g, (h₀ : G)))]
        rw [Fintype.sum_prod_type]
        rfl
      · -- 補正項: h ↦ h * h₀ の H 上再指数化で相殺
        rw [sub_eq_zero]
        apply Finset.sum_congr rfl
        intro q _
        have := Equiv.sum_comp (Equiv.mulRight h₀)
          (fun h : H => c (q.out, ((h : H) : G)))
        calc
          (∑ h : H, c (q.out, (h : G))) =
              ∑ h : H, c (q.out, ((h * h₀ : H) : G)) := by
            exact (Equiv.sum_comp (Equiv.mulRight h₀)
              (fun h : H => c (q.out, ((h : H) : G)))).symm
          _ = ∑ h : H, c (q.out, (h : G) * (h₀ : G)) := by
            apply Finset.sum_congr rfl
            intro h _
            rfl
    _ = ∑ g : G, c (g, (h₀ : G)) := by abel

end LocalFieldBasics
