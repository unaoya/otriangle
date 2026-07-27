import Otriangle.LFB.Tate.LeftRegularTate
import Otriangle.LFB.GaloisAction.ResidueRep
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# WP5 剰余体コホモロジーの消滅（CP5-4a）

有限体の巡回 Galois 拡大 `F'/F`（`[Finite F']`）に対し、`ResidueRep.lean` で定義した
乗法群 `F'ˣ` と加法群 `F'⁺` の表現の Tate コホモロジーが**全次数で消滅**することを示す。
これは CP5-4（不分岐コホ消滅
`Ĥⁱ(Gal(L/k), 𝒪_Lˣ) = 0`）の剰余体パート——単数 filtration `1 → U⁽¹⁾ → 𝒪_Lˣ → 𝓀[L]ˣ → 1`
および graded `U⁽ⁿ⁾/U⁽ⁿ⁺¹⁾ ≅ 𝓀[L]⁺` の各段で消費される部品。

## 主結果（namespace `LocalFieldBasics.ResidueCohomology`）

* 乗法：`isZero_tateH0_residueUnits`（`Ĥ⁰(F'ˣ) = 0`）・
  `isZero_tate_residueUnits`（`Ĥⁿ(F'ˣ) = 0`・`n ≥ 1`・巡回周期性で全次数）。
  H90（`H1ofAutOnUnitsUnique`）＋有限体ノルム全射（`FiniteField.unitsMap_norm_surjective`）を
  CP5-3 の Tate 低次 API（`tateH0π_eq_zero_iff`・`tateπEven/Odd_eq_zero_iff`）に接続。
* 加法：`isZero_tateH0_residueAdd`・`isZero_tate_residueAdd`。正規基底 `IsGalois.normalBasis` による
  `F'⁺ ≅ leftRegular` の Rep 同型で、巡回正則表現の norm 複体完全性
  （`leftRegular.range_norm_eq_ker_applyAsHom_sub`）から消滅を移送。

## CP5-4c への引き継ぎ

`residueGalEquiv`（CP5-2・`Gal(L/k) ≃* Gal(𝓀[L]/𝓀[k])`）でコホを `Gal(L/k)` 側へ引き戻して消費。
-/

open CategoryTheory groupCohomology Rep Rep.TateLowDegree Rep.FiniteCyclicGroup Additive
open CategoryTheory.Limits

namespace LocalFieldBasics.ResidueCohomology

attribute [local instance] IsCyclic.commGroup

/-! ## 乗法：`Ĥⁿ(Gal, F'ˣ) = 0`

乗法表現の係数環は `ℤ : Type 0` なので、`tateCohomology` の単一 universe 制約により
剰余体は `Type 0` に固定される。 -/

section Multiplicative

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']

/-- **不変単数はノルム像に属す**（有限体ノルム全射 + `L^Gal = F`）。`Ĥ⁰`/`Ĥ^even` 消滅の核。 -/
theorem mem_range_norm_of_invariant
    (a : (residueUnitsRep (F := F) (F' := F')))
    (ha : a ∈ (residueUnitsRep (F := F) (F' := F')).ρ.invariants) :
    a ∈ LinearMap.range (residueUnitsRep (F := F) (F' := F')).norm.hom.toLinearMap := by
  set u : F'ˣ := Additive.toMul a with hu
  have hfix : ∀ σ : F' ≃ₐ[F] F', σ • u = u := by
    intro σ
    have h1 : (residueUnitsRep (F := F) (F' := F')).ρ σ a = a := ha σ
    have h2 : (residueUnitsRep (F := F) (F' := F')).ρ σ a = Additive.ofMul (σ • u) := rfl
    rw [h2] at h1
    have := congrArg Additive.toMul h1
    simpa [hu] using this
  have hmem : (u : F') ∈ (⊥ : IntermediateField F F') := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    have hval : ((σ • u : F'ˣ) : F') = ((u : F'ˣ) : F') := congrArg Units.val (hfix σ)
    simpa using hval
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hv
    exact u.ne_zero hv.symm
  obtain ⟨w, hw⟩ := FiniteField.unitsMap_norm_surjective F F' (Units.mk0 v hv0)
  refine ⟨Additive.ofMul w, ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  have key := norm_ofAlgebraAutOnUnits_eq (K := F) (L := F') w
  have hval : Algebra.norm F (w : F') = v := by
    have := congrArg Units.val hw
    simpa using this
  have huv2 : ((Additive.toMul a : F'ˣ) : F') = algebraMap F F' (Algebra.norm F (w : F')) := by
    rw [hval]; exact hv.symm
  exact key.trans huv2.symm

/-- 巡回の下、生成元 `g` に固定される元は不変（安定化部分群が `zpowers g` を含む）。 -/
theorem mem_invariants_of_ker_sub
    (g : F' ≃ₐ[F] F') (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (x : (residueUnitsRep (F := F) (F' := F')))
    (hx : (applyAsHom (residueUnitsRep (F := F) (F' := F')) g - 𝟙 _).hom.toLinearMap x = 0) :
    x ∈ (residueUnitsRep (F := F) (F' := F')).ρ.invariants := by
  have hgx : (residueUnitsRep (F := F) (F' := F')).ρ g x = x := by
    have h := hx
    simp only [sub_hom, Rep.hom_id, Representation.IntertwiningMap.sub_toLinearMap,
      LinearMap.sub_apply, Representation.IntertwiningMap.coe_toLinearMap, applyAsHom_apply,
      sub_eq_zero] at h
    exact h
  let H : Subgroup (F' ≃ₐ[F] F') :=
    { carrier := {σ | (residueUnitsRep (F := F) (F' := F')).ρ σ x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul]; simp only [Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have h := congrArg ((residueUnitsRep (F := F) (F' := F')).ρ a⁻¹) ha
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
        exact h.symm }
  intro σ
  exact (Subgroup.zpowers_le.mpr (show g ∈ H from hgx)) (hg σ)

/-- **ノルム核は `(ρg-1)` の像に属す**（巡回 Hilbert 90 `exists_div_of_norm_eq_one`）。`Ĥ^odd` 消滅の核。 -/
theorem mem_range_sub_of_ker_norm
    (g : F' ≃ₐ[F] F') (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (x : (residueUnitsRep (F := F) (F' := F')))
    (hx : (residueUnitsRep (F := F) (F' := F')).norm.hom.toLinearMap x = 0) :
    x ∈ LinearMap.range (applyAsHom (residueUnitsRep (F := F) (F' := F')) g - 𝟙 _).hom.toLinearMap := by
  set u : F'ˣ := Additive.toMul x with hu
  -- ノルム核 ⇒ Algebra.norm F u = 1
  have hn1 : Algebra.norm F ((u : F')) = 1 := by
    have key := norm_ofAlgebraAutOnUnits_eq (K := F) (L := F') (Additive.toMul x)
    have e2 : ((Additive.toMul ((residueUnitsRep (F := F) (F' := F')).norm.hom.toLinearMap x) : F'ˣ) : F') = 1 := by
      rw [hx]; rfl
    have h0 : algebraMap F F' (Algebra.norm F ((Additive.toMul x : F'ˣ) : F')) = 1 := key.symm.trans e2
    exact (algebraMap F F').injective (h0.trans (map_one _).symm)
  have hninv : Algebra.norm F (((u : F')⁻¹)) = 1 := by
    have h := congrArg (Algebra.norm F) (mul_inv_cancel₀ (u.ne_zero))
    rw [map_mul, map_one, hn1, one_mul] at h
    exact h
  obtain ⟨y, hy⟩ := exists_div_of_norm_eq_one (K := F) (L := F') hg hninv
  refine ⟨(Additive.ofMul y : (residueUnitsRep (F := F) (F' := F'))), ?_⟩
  apply Additive.toMul.injective
  have hval : Additive.toMul
      ((applyAsHom (residueUnitsRep (F := F) (F' := F')) g - 𝟙 _).hom.toLinearMap
        (Additive.ofMul y : (residueUnitsRep (F := F) (F' := F'))))
      = (g • y) / y := rfl
  refine hval.trans ?_
  show (g • y) / y = u
  rw [div_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul]
  have hgy : ((g • y : F'ˣ) : F') = g (y : F') := by simp
  rw [hgy]
  have hyne : g (y : F') ≠ 0 := by
    have hy0 : (y : F') ≠ 0 := Units.ne_zero y
    simp only [ne_eq, map_eq_zero]; exact hy0
  field_simp at hy
  linear_combination -hy

/-- **`Ĥ⁰(Gal, F'ˣ) = 0`**（不変元 = ノルム）。 -/
theorem isZero_tateH0_residueUnits :
    IsZero (tateCohomology (residueUnitsRep (F := F) (F' := F')) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : (tateCohomology (residueUnitsRep (F := F) (F' := F')) 0), y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective (tateH0π (residueUnitsRep (F := F) (F' := F')))).1 inferInstance y
  rw [← hx]
  have hxinv : (↑x : (residueUnitsRep (F := F) (F' := F'))) ∈
      (residueUnitsRep (F := F) (F' := F')).ρ.invariants := by
    rw [← tateH0_ker_eq_invariants]; exact x.2
  exact (tateH0π_eq_zero_iff (residueUnitsRep (F := F) (F' := F')) x).2
    (mem_range_norm_of_invariant _ hxinv)

/-- **`Ĥⁿ(Gal, F'ˣ) = 0`**（`n ≥ 1`・巡回周期性で全次数）。偶＝ノルム全射、奇＝H90。 -/
theorem isZero_tate_residueUnits (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (residueUnitsRep (F := F) (F' := F')) n) := by
  obtain ⟨g, hg⟩ :
      ∃ g : (F' ≃ₐ[F] F'), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := F' ≃ₐ[F] F')
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  by_cases hn : Even n
  · suffices h : ∀ y : (tateCohomology (residueUnitsRep (F := F) (F' := F')) n), y = 0 by
      exact ⟨fun y z => by rw [h y, h z]⟩
    intro y
    obtain ⟨x, hx⟩ :=
      (ModuleCat.epi_iff_surjective (tateπEven (residueUnitsRep (F := F) (F' := F')) g hg n hn)).1
        inferInstance y
    rw [← hx]
    exact (tateπEven_eq_zero_iff (residueUnitsRep (F := F) (F' := F')) g hg n hn x).2
      (mem_range_norm_of_invariant _ (mem_invariants_of_ker_sub g hg _ x.2))
  · rw [Nat.not_even_iff_odd] at hn
    suffices h : ∀ y : (tateCohomology (residueUnitsRep (F := F) (F' := F')) n), y = 0 by
      exact ⟨fun y z => by rw [h y, h z]⟩
    intro y
    obtain ⟨x, hx⟩ :=
      (ModuleCat.epi_iff_surjective (tateπOdd (residueUnitsRep (F := F) (F' := F')) g hg n hn)).1
        inferInstance y
    rw [← hx]
    exact (tateπOdd_eq_zero_iff (residueUnitsRep (F := F) (F' := F')) g hg n hn x).2
      (mem_range_sub_of_ker_norm g hg _ x.2)

end Multiplicative

/-! ## 加法：`Ĥⁿ(Gal, F'⁺) = 0`

`ResidueRep.lean` の Rep 同型 `residueAddRep ≅ leftRegular` で、巡回正則表現の
norm 複体完全性（`leftRegular.range_norm_eq_ker_applyAsHom_sub` 等）から消滅を移送する。

加法表現の係数環は `F` 自身なので、係数環と群が同一 universe にあり、剰余体を任意の
universe に取れる。 -/

section Additive

universe u

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [Finite F']

/-- **`Ĥ⁰(Gal, F'⁺) = 0`**（正則表現から Rep 同型で移送）。 -/
theorem isZero_tateH0_residueAdd :
    IsZero (tateCohomology (residueAddRep (F := F) (F' := F')) 0) := by
  obtain ⟨g, hg⟩ :
      ∃ g : (F' ≃ₐ[F] F'), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := F' ≃ₐ[F] F')
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  exact (LocalFieldBasics.LeftRegularTate.isZero_tateH0_leftRegular (R := F) g hg).of_iso
    ((tateCohomologyFunctor 0).mapIso (residueAddRepIso (F := F) (F' := F'))).symm

/-- **`Ĥⁿ(Gal, F'⁺) = 0`**（`n ≥ 1`・全次数）。 -/
theorem isZero_tate_residueAdd (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (residueAddRep (F := F) (F' := F')) n) := by
  obtain ⟨g, hg⟩ :
      ∃ g : (F' ≃ₐ[F] F'), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := F' ≃ₐ[F] F')
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  exact (LocalFieldBasics.LeftRegularTate.isZero_tate_leftRegular (R := F) g hg n).of_iso
    (((tateCohomologyFunctor (n : ℤ)).mapIso (residueAddRepIso (F := F) (F' := F'))).symm)

end Additive

end LocalFieldBasics.ResidueCohomology
