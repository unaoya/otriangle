import Otriangle.LFB.Tate.TateLowDegree

/-!
# 左正則表現の Tate コホモロジー消滅

任意の可換環 `R` と有限巡回群 `G` に対し、左正則表現 `Rep.leftRegular R G` の
Tate コホモロジーが全非負次数で消滅することを示す。
-/

open CategoryTheory Rep Rep.TateLowDegree Rep.FiniteCyclicGroup Additive Limits

noncomputable section

namespace LocalFieldBasics.LeftRegularTate

universe u

variable {R G : Type u} [CommRing R] [CommGroup G]

/-- 不変元は正則表現の生成元核に属す（`ρg x = x`）。 -/
theorem leftRegular_mem_ker_sub_of_invariant (g : G)
    (x : (Rep.leftRegular R G))
    (hx : x ∈ (Rep.leftRegular R G).ρ.invariants) :
    (applyAsHom (Rep.leftRegular R G) g - 𝟙 _).hom.toLinearMap x = 0 := by
  simp only [sub_hom, Rep.hom_id, Representation.IntertwiningMap.sub_toLinearMap,
    LinearMap.sub_apply, Representation.IntertwiningMap.coe_toLinearMap, sub_eq_zero]
  exact hx g

variable [Fintype G]

/-- **`Ĥ⁰(G, leftRegular) = 0`**（一般 `R`）。 -/
theorem isZero_tateH0_leftRegular (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsZero (tateCohomology (Rep.leftRegular R G) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : (tateCohomology (Rep.leftRegular R G) 0), y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective (tateH0π (Rep.leftRegular R G))).1 inferInstance y
  rw [← hx]
  refine (tateH0π_eq_zero_iff (Rep.leftRegular R G) x).2 ?_
  rw [leftRegular.range_norm_eq_ker_applyAsHom_sub R g hg]
  have hxinv : (↑x : (Rep.leftRegular R G)) ∈ (Rep.leftRegular R G).ρ.invariants := by
    rw [← tateH0_ker_eq_invariants]; exact x.2
  exact leftRegular_mem_ker_sub_of_invariant g _ hxinv

/-- **`Ĥⁿ(G, leftRegular) = 0`**（`n ≥ 1`・一般 `R`）。 -/
theorem isZero_tate_leftRegular (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (Rep.leftRegular R G) n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  by_cases hn : Even n
  · suffices h : ∀ y : (tateCohomology (Rep.leftRegular R G) n), y = 0 by
      exact ⟨fun y z => by rw [h y, h z]⟩
    intro y
    obtain ⟨x, hx⟩ :=
      (ModuleCat.epi_iff_surjective (tateπEven (Rep.leftRegular R G) g hg n hn)).1 inferInstance y
    rw [← hx]
    refine (tateπEven_eq_zero_iff (Rep.leftRegular R G) g hg n hn x).2 ?_
    rw [leftRegular.range_norm_eq_ker_applyAsHom_sub R g hg]
    exact x.2
  · rw [Nat.not_even_iff_odd] at hn
    suffices h : ∀ y : (tateCohomology (Rep.leftRegular R G) n), y = 0 by
      exact ⟨fun y z => by rw [h y, h z]⟩
    intro y
    obtain ⟨x, hx⟩ :=
      (ModuleCat.epi_iff_surjective (tateπOdd (Rep.leftRegular R G) g hg n hn)).1 inferInstance y
    rw [← hx]
    refine (tateπOdd_eq_zero_iff (Rep.leftRegular R G) g hg n hn x).2 ?_
    rw [leftRegular.range_applyAsHom_sub_eq_ker_norm R g hg]
    exact x.2

end LocalFieldBasics.LeftRegularTate
