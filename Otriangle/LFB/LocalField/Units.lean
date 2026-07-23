/-
移植元: IUTFormalization/LFB_準備/移植キット/Base_実構成部分.lean（2026-06-16 キット、
元は IUTFormalization/HoshiNumberField/Section1/Base.lean の実構成部分のみ抜粋）。
元ファイルの柱1核 axiom（LocalPrincipalUnitsZp）・柱2核 axiom（LocalValExtension）は含まない。
柱1核 axiom 依存部（finite_rootsOfUnityMu の元 instance 供給）は hypothesis 化のまま維持
（`[IsMulTorsionFree ↥(principalUnits k)]` を仮定に持つ。WP1 で axiom を新設しない）。
WP1-1 で namespace LFB（元 HoshiNumberField.Section1）→ LocalFieldBasics として配置
（2026-07-06、rev v4.32.0-rc1/c093ecaf。WP0 T3-g 実測により旧 pin の Base 2 fix は適用しない）。
-/
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Units — 単一局所体の単数論

非アルキメデス局所体 `k` の単数群の基本構造: 付値環の `ValuationSubring` 化
（`valuationSubringOf`）、主単数群 `principalUnits`（U⁽¹⁾ = 1+𝓂[k]・`Subgroup 𝒪[k]ˣ`）、
**Prop5.3** `residueUnitsEquiv : 𝒪[k]ˣ/U⁽¹⁾ ≃* 𝓀[k]ˣ`（剰余体乗法群との同型・実構成）、
1 の冪根 `rootsOfUnityMu`（= torsion 𝒪[k]ˣ）とその有限性 `finite_rootsOfUnityMu`
（前提 `IsMulTorsionFree ↥(principalUnits k)` は Extension/UnitGroupExtension・
IUTInterface/PadicUnitGroup が供給）。
-/

open scoped ValuativeRel

namespace LocalFieldBasics

/-! ### グルー: 剰余標数が素数 -/

/-- 剰余体 `𝓀[k]` は有限体ゆえその標数 `ringChar 𝓀[k]` は素数。 -/
instance instFactResidueCharPrime (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : Fact (Nat.Prime (ringChar 𝓀[k])) :=
  ⟨CharP.char_is_prime 𝓀[k] (ringChar 𝓀[k])⟩

/-- `m` が `♯𝓀[k]` と互いに素なら `m` は正である。 -/
theorem pos_of_coprime_card (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {m : ℕ} (hm : m.Coprime (Nat.card 𝓀[k])) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exfalso
    have h1 : Nat.card 𝓀[k] = 1 := Nat.coprime_zero_left _ |>.mp hm
    have h2 : 1 < Nat.card 𝓀[k] := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  · exact h

section Pillar1
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- k の付値環を `ValuationSubring k` として取る。`.toSubring = 𝒪[k]` は defeq。 -/
noncomputable def valuationSubringOf : ValuationSubring k := (ValuativeRel.valuation k).valuationSubring

/-- グルー: 付値環の剰余体の有限性（`𝓀[k]` と defeq、`inferInstanceAs` で transport）。 -/
instance instFiniteResidueValuationSubring :
    Finite (IsLocalRing.ResidueField ↥(valuationSubringOf k)) :=
  inferInstanceAs (Finite 𝓀[k])

/-- グルー: `𝒪[k]ˣ ≃* (valuationSubringOf k).unitGroup`。`(↥(valuationSubringOf k))ˣ = 𝒪[k]ˣ` は defeq。 -/
noncomputable def integerUnitsEquivUnitGroup : 𝒪[k]ˣ ≃* (valuationSubringOf k).unitGroup :=
  ((valuationSubringOf k).unitGroupMulEquiv).symm

/-- 主単数群 U⁽¹⁾ = 1+𝓂[k]（`Subgroup 𝒪[k]ˣ`）。
    `ValuationSubring.principalUnitGroup` を `unitGroup` へ制限し `integerUnitsEquivUnitGroup` で移送。 -/
noncomputable def principalUnits : Subgroup 𝒪[k]ˣ :=
  (Subgroup.comap (valuationSubringOf k).unitGroup.subtype (valuationSubringOf k).principalUnitGroup).map
    (integerUnitsEquivUnitGroup k).symm.toMonoidHom

/-- **Prop5.3**: `𝒪[k]ˣ / U⁽¹⁾ ≃* 𝓀[k]ˣ`（剰余体乗法群との同型）。**実構成（sorry なし・axiom 非依存）**。
    ★LFB の A2 early win の核。`unitsModPrincipalUnitsEquivResidueFieldUnits` ＋ グルー。 -/
noncomputable def residueUnitsEquiv : (𝒪[k]ˣ ⧸ principalUnits k) ≃* (𝓀[k])ˣ := by
  refine (QuotientGroup.congr (principalUnits k)
    (Subgroup.comap (valuationSubringOf k).unitGroup.subtype (valuationSubringOf k).principalUnitGroup)
    (integerUnitsEquivUnitGroup k) ?_).trans
    ((valuationSubringOf k).unitsModPrincipalUnitsEquivResidueFieldUnits)
  rw [principalUnits, Subgroup.map_map]
  convert Subgroup.map_id _
  ext x
  simp

/-- グルー帰結: `𝒪[k]ˣ / U⁽¹⁾` は有限（Prop5.3 ＋ `Finite 𝓀[k]ˣ`）。axiom 非依存。 -/
instance instFiniteQuotPrincipalUnits : Finite (𝒪[k]ˣ ⧸ principalUnits k) :=
  Finite.of_equiv _ (residueUnitsEquiv k).symm.toEquiv

end Pillar1

/-! ### μ(k) の有限性（★柱1核依存部は hypothesis 化のまま維持） -/

section Mu
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- μ(k) = 単数群 `𝒪[k]ˣ` の torsion 部分群（1 の冪根全体）。axiom 非依存。 -/
noncomputable def rootsOfUnityMu : Subgroup 𝒪[k]ˣ := CommGroup.torsion 𝒪[k]ˣ

/- U⁽¹⁾ の torsion-free 性は解決済み。一般版は
`Extension.UnitGroupExtension.isMulTorsionFree_principalUnits_of_cond`、ℚ_p 版 instance は
`IUTInterface/PadicUnitGroup.lean` の `instIsMulTorsionFreePrincipalUnitsPadic` が供給する。
本ファイルの一般定理は引き続き性質を instance 引数として受け取る。 -/

/-- **μ(k) の有限性**（実構成、ただし `IsMulTorsionFree ↥(principalUnits k)` を前提）:
    torsion μ(k) は有限商 `𝒪[k]ˣ/U⁽¹⁾ ≅ 𝓀[k]ˣ` に単射に落ちる（核 = μ(k) ∩ U⁽¹⁾ = U⁽¹⁾ の torsion = ⊥）。
    ★LFB: `[IsMulTorsionFree ↥(principalUnits k)]` を instance 引数にするか、柱1核実証明後に供給。
    論法自体は axiom 非依存（前提さえ満たせば成立）。 -/
theorem finite_rootsOfUnityMu [IsMulTorsionFree ↥(principalUnits k)] :
    Finite ↥(rootsOfUnityMu k) := by
  have hinj : Function.Injective
      (fun t : CommGroup.torsion 𝒪[k]ˣ => (QuotientGroup.mk' (principalUnits k) (t : 𝒪[k]ˣ))) := by
    intro a b hab
    simp only [QuotientGroup.mk'_apply, QuotientGroup.eq] at hab
    have hfo : IsOfFinOrder (((a : 𝒪[k]ˣ)⁻¹ * (b : 𝒪[k]ˣ)) : 𝒪[k]ˣ) :=
      (CommGroup.mem_torsion _).1 (mul_mem (inv_mem a.2) b.2)
    set x : ↥(principalUnits k) := ⟨(a : 𝒪[k]ˣ)⁻¹ * (b : 𝒪[k]ˣ), hab⟩ with hx
    have hfoH : IsOfFinOrder x := Submonoid.isOfFinOrder_coe.mp hfo
    have hx1 : x = 1 := by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfoH
      exact (pow_eq_one_iff_left hn.ne').1 hpow
    have : (a : 𝒪[k]ˣ)⁻¹ * (b : 𝒪[k]ˣ) = 1 := congrArg Subtype.val hx1
    exact Subtype.ext (by rw [inv_mul_eq_one] at this; exact this)
  exact Finite.of_injective _ hinj

end Mu

end LocalFieldBasics
