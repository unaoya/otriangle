import Otriangle.LFB.GaloisAction.IntegralNormalBasis
import Otriangle.LFB.GaloisAction.HigherUnitFiltration
import Otriangle.LFB.Tate.LeftRegularTate
import Otriangle.LFB.Tate.TateLowDegree

/-!
# WP5 整数環加法群の Tate コホモロジー消滅（CP5-4-D）

有限**不分岐** Galois 局所拡大 `L/k` に対し、整基底から整数環の加法群 `𝒪[L]⁺` を
左正則表現と同一視し、その Tate コホモロジーが全次数で消滅することを示す。
`ResidueCohomology` と並ぶ CP5-4（不分岐コホモロジー消滅）の加法側の部品である。

## 主結果（namespace `LocalFieldBasics.IntegralNormalBasis`）

* `isZero_tateH0_intAdd` / `isZero_tate_intAdd`：`Ĥⁿ(Gal(L/k), 𝒪[L]⁺) = 0`。

将来は E4（`𝒪[L]ˣ` の acyclic、blueprint の `isZero_tate_integerUnits`）を実装する受け皿とする。
-/

open ValuativeRel CategoryTheory
open CategoryTheory.Limits
open Rep Rep.TateLowDegree Additive
open IsLocalRing

noncomputable section

namespace LocalFieldBasics.IntegralNormalBasis

universe u
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-! ## Tate 全次数 acyclic -/

attribute [local instance] IsCyclic.commGroup

/-- **`Ĥ⁰(Gal, 𝒪[L]⁺) = 0`**（整基底 free ⇒ 正則表現から Rep 同型で移送）。 -/
theorem isZero_tateH0_intAdd (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (intAddRep k L) 0) := by
  haveI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  obtain ⟨g, hg⟩ : ∃ g : (L ≃ₐ[k] L), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := L ≃ₐ[k] L)
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  exact (LocalFieldBasics.LeftRegularTate.isZero_tateH0_leftRegular (R := 𝒪[k]) g hg).of_iso
    ((tateCohomologyFunctor 0).mapIso (intAddRepIso h).symm)

/-- **`Ĥⁿ(Gal, 𝒪[L]⁺) = 0`**（`n ≥ 1`・全次数）。 -/
theorem isZero_tate_intAdd (h : IsUnramifiedLocalExt k L) (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (intAddRep k L) n) := by
  haveI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  obtain ⟨g, hg⟩ : ∃ g : (L ≃ₐ[k] L), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := L ≃ₐ[k] L)
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  exact (LocalFieldBasics.LeftRegularTate.isZero_tate_leftRegular (R := 𝒪[k]) g hg n).of_iso
    ((tateCohomologyFunctor (n : ℤ)).mapIso (intAddRepIso h).symm)

end LocalFieldBasics.IntegralNormalBasis

namespace LocalFieldBasics

universe u

variable {R k L : Type u} [CommRing R]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- **`𝓂[L]^i` is Tate-acyclic in every positive degree.**

The statement accepts any representation over any coefficient ring whose underlying additive
group is equivariantly equivalent to the `i`-th power of the maximal ideal; over `ℤ` this is the
integral case.  Vanishing is first transported from the integral normal basis along
`maximalIdealPow_repIso_intAdd`, then across the change of coefficient ring by
`isZero_tate_restrictScalars`, which is insensitive to both coefficient rings. -/
theorem isZero_tate_maximalIdealPow (h : IsUnramifiedLocalExt k L) (i n : ℕ)
    [NeZero n] (P : Rep R (L ≃ₐ[k] L))
    (e : P ≃+ ↥((maximalIdeal 𝒪[L]) ^ i))
    (he : ∀ σ x, ((e (P.ρ σ x) : ↥((maximalIdeal 𝒪[L]) ^ i)) : 𝒪[L]) =
      σ • ((e x : ↥((maximalIdeal 𝒪[L]) ^ i)) : 𝒪[L])) :
    IsZero (tateCohomology P n) := by
  apply isZero_tate_restrictScalars (maximalIdealPowRep (k := k) (L := L) i) P e.symm
      (n := (n : ℤ)) ?_ ?_
  · intro σ x
    change e.symm (σ • (show ↥((maximalIdeal 𝒪[L]) ^ i) from x)) =
      P.ρ σ (e.symm (show ↥((maximalIdeal 𝒪[L]) ^ i) from x))
    apply e.injective
    apply Subtype.ext
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
    rfl
  · exact (IntegralNormalBasis.isZero_tate_intAdd h n).of_iso
      ((tateCohomologyFunctor (n : ℤ)).mapIso (maximalIdealPow_repIso_intAdd h i))

end LocalFieldBasics

end
