/-
移植元: IUTFormalization/LFB_準備/移植キット/LocalCFT_実構成部品.lean（2026-06-16 キット、
元は IUTFormalization/Common/LocalCFT.lean の実構成部品 ordHom・integerUnitsHom のみ抜粋）。
axiom 依存なし（Mathlib のみ）。
WP1-1 で namespace Common → LocalFieldBasics として配置（2026-07-06、rev v4.32.0-rc1/c093ecaf）。
ordHom の符号規約（素元 π ↦ `ofAdd(負)`）はキットの docstring ごと保持（再検討は WP5 で）。
-/
import Otriangle.LFB.Extension.CompleteIntegralClosure
import Mathlib.Algebra.Order.Hom.Units
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Extension

/-!
# OrdHom — 単一局所体の ord 写像とその基本 API

非アルキメデス局所体 `L` の付値由来の ord 写像 `ordHom L : Lˣ →* Multiplicative ℤ`
（値群同型 `ValueGroupWithZero L ≃*o ℤᵐ⁰` 経由）と、整数環単数の包含
`integerUnitsHom L : 𝒪[L]ˣ →* Lˣ` を定義し、基本 API（付値との対応・全射性・
核判定 `ordHom_eq_one_iff`＝整数環単数の像）を揃える。付値短完全列
`1 → 𝒪[L]ˣ → Lˣ → ℤ → 0` の素材（mono / epi / 複体条件の実体）。

符号規約（凍結）: 素元 π ↦ `ofAdd`(負)＝古典的正規化付値の符号反転。
基本 API は GaloisLocalExtension から移動（2026-07-11・Galois 仮定不要のため）。
-/

open ValuativeRel
open scoped ValuativeRel

namespace LocalFieldBasics

/-- 付値由来の ord 写像 `kˣ →* Multiplicative ℤ`。
    `valuation`（→ `ValueGroupWithZero k`）を単数に制限し、局所体の値群同型
    `valueGroupWithZeroIsoInt : ValueGroupWithZero k ≃*o ℤᵐ⁰` と `(WithZero α)ˣ ≃* α` を合成する。

    **符号の点検（cft-2 凍結前点検）**: `valueGroupWithZeroIsoInt` は順序保存
    （`≃*o`）であり、素元 π（非単数）は付値 `v(π) < 1 = v(1)`。順序保存ゆえ像も `< 1`。
    `WithZero (Multiplicative ℤ)` で `1 = ofAdd 0`、`< 1` の単数は `ofAdd n`（`n < 0`）。
    よって本 `ordHom` は素元を `ofAdd (負)` に送る（＝古典的正規化付値 ord_k（π↦+1）の **符号反転**）。
    ★LFB 注意: reciprocity の ord 整合を扱う際、この符号規約を踏襲するか再検討すること。 -/
noncomputable def ordHom (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : kˣ →* Multiplicative ℤ :=
  ((Units.mapEquiv (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k).toMulEquiv).trans
      WithZero.unitsWithZeroEquiv).toMonoidHom.comp
    (Units.map (ValuativeRel.valuation k : k →* ValuativeRel.ValueGroupWithZero k))

/-- 整数環の単数の包含 `𝒪[k]ˣ →* kˣ`（`Subring.subtype` を単数へ持ち上げ）。 -/
noncomputable def integerUnitsHom (k : Type*) [Field k] [ValuativeRel k] : 𝒪[k]ˣ →* kˣ :=
  Units.map (𝒪[k]).subtype.toMonoidHom

variable {L : Type*}
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-! ## 付値短完全列の加法化 -/

/-- 整数環単数の包含（加法化）: `Additive 𝒪[L]ˣ →+ Additive Lˣ`。 -/
noncomputable def integerUnitsAddHom : Additive 𝒪[L]ˣ →+ Additive Lˣ :=
  MonoidHom.toAdditive (integerUnitsHom L)

/-- `ordHom` の加法化: `Additive Lˣ →+ ULift.{u} ℤ`。
`ULift` は台加群 `Additive Lˣ` と ℤ の universe 整合のために用いる。 -/
noncomputable def ordAddHom {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] : Additive Lˣ →+ ULift.{u} ℤ where
  toFun a := ULift.up (Multiplicative.toAdd (ordHom L a.toMul))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp only [toMul_add, map_mul, toAdd_mul, ULift.add_down]

/-! ## ordHom の値群ブリッジ（`ValueGroupWithZero L ≅ ℤᵐ⁰`） -/

/-- `ordHom` の下部となる合成同型 `(ValueGroupWithZero L)ˣ ≃* Multiplicative ℤ`。 -/
private noncomputable def ordEquiv (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] : (ValueGroupWithZero L)ˣ ≃* Multiplicative ℤ :=
  (Units.mapEquiv (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L).toMulEquiv).trans
    WithZero.unitsWithZeroEquiv

/-- `ordHom` の値は付値で単数を写してから `ordEquiv` を適用したものに等しい。 -/
theorem ordHom_apply_eq (u : Lˣ) :
    ordHom L u = ordEquiv L (Units.map (valuation L : L →* ValueGroupWithZero L) u) := rfl

/-- 二つの単数の `ordHom` が等しければ、その付値も等しい。 -/
theorem valuation_eq_of_ordHom_eq {u u' : Lˣ} (h : ordHom L u = ordHom L u') :
    valuation L (u : L) = valuation L (u' : L) := by
  rw [ordHom_apply_eq, ordHom_apply_eq] at h
  have h2 := (ordEquiv L).injective h
  have h3 := congrArg Units.val h2
  rwa [Units.coe_map, Units.coe_map] at h3

/-- 二つの単数の付値が等しければ、その `ordHom` も等しい。 -/
theorem ordHom_eq_of_valuation_eq {u u' : Lˣ} (h : valuation L (u : L) = valuation L (u' : L)) :
    ordHom L u = ordHom L u' := by
  rw [ordHom_apply_eq, ordHom_apply_eq]
  congr 1
  apply Units.ext
  rw [Units.coe_map, Units.coe_map]; exact h

/-- `ordHom u = 1` であることは `u` の付値が `1` であることと同値である。 -/
theorem ordHom_eq_one_iff_val (u : Lˣ) : ordHom L u = 1 ↔ valuation L (u : L) = 1 := by
  rw [ordHom_apply_eq, MulEquiv.map_eq_one_iff, ← Units.val_eq_one, Units.coe_map]
  rfl

/-- `ordHom u ≤ 1` であることは `u` の付値が `1` 以下であることと同値である。 -/
theorem ordHom_le_one_iff (u : Lˣ) : ordHom L u ≤ 1 ↔ valuation L (u : L) ≤ 1 := by
  set Φ := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L).unitsCongr.trans
      OrderMonoidIso.unitsWithZero with hΦ
  have e1 : ordHom L u = Φ (Units.map (valuation L : L →* ValueGroupWithZero L) u) := rfl
  have e2 : (1 : Multiplicative ℤ) = Φ 1 := (map_one Φ).symm
  rw [e1, e2, map_le_map_iff, ← Units.val_le_val, Units.coe_map, Units.val_one]
  exact Iff.rfl

/-- **`ordHom` は全射**（値群 ≅ ℤᵐ⁰・付値全射）。付値 SES の epi の実体。 -/
theorem ordHom_surjective : Function.Surjective (ordHom L) := by
  have hU : Function.Surjective (Units.map (valuation L : L →* ValueGroupWithZero L)) := by
    intro γ
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero L)
    have hx0 : x ≠ 0 := fun h => (Units.ne_zero γ) (by rw [← hx, h, map_zero])
    refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
    rw [Units.coe_map]; exact hx
  intro z
  obtain ⟨γ, hγ⟩ := (ordEquiv L).surjective z
  obtain ⟨u, hu⟩ := hU γ
  exact ⟨u, by rw [ordHom_apply_eq, hu, hγ]⟩

/-- 整数環単数は `ordHom` の核（`v(単数) = 1`）。SES の複体条件。 -/
theorem integerUnits_mem_ker_ord (u : 𝒪[L]ˣ) : ordHom L (integerUnitsHom L u) = 1 := by
  rw [ordHom_eq_one_iff_val]
  have hcoe : ((integerUnitsHom L u : Lˣ) : L) = ((u : 𝒪[L]) : L) := rfl
  rw [hcoe]
  exact (Valuation.integer.integers (valuation L)).valuation_unit u

/-- An irreducible element of the valuation ring has normalized order `-1` for the frozen
`ordHom` sign convention.

Proved by choosing an element of order `-1`, factoring its integral representative into a unit
times a power of the given irreducible, and using divisibility of `1` to show that the exponent is
one. -/
theorem ordHom_irreducible {π : 𝒪[L]} (hπ : Irreducible π) :
    ordHom L (Units.mk0 (π : L) (by exact_mod_cast hπ.ne_zero)) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  obtain ⟨v, hv⟩ := ordHom_surjective (L := L) (Multiplicative.ofAdd (-1 : ℤ))
  have hvle : valuation L (v : L) ≤ 1 := by
    apply (ordHom_le_one_iff v).mp
    rw [hv]
    exact (show (-1 : ℤ) ≤ 0 by omega)
  let a : 𝒪[L] := ⟨(v : L), (Valuation.mem_integer_iff _ _).mpr hvle⟩
  have ha0 : a ≠ 0 := by
    intro ha
    have : (v : L) = 0 := congrArg Subtype.val ha
    exact Units.ne_zero v this
  obtain ⟨n, w, hw⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  let uπ : Lˣ := Units.mk0 (π : L) (by exact_mod_cast hπ.ne_zero)
  have hvfactor : v = integerUnitsHom L w * uπ ^ n := by
    apply Units.ext
    change (v : L) = ((w : 𝒪[L]) : L) * (π : L) ^ n
    simpa [a] using congrArg Subtype.val hw
  have hord := congrArg (ordHom L) hvfactor
  rw [map_mul, integerUnits_mem_ker_ord, one_mul, map_pow, hv] at hord
  have hadd := congrArg Multiplicative.toAdd hord
  change (-1 : ℤ) = n • Multiplicative.toAdd (ordHom L uπ) at hadd
  simp only [nsmul_eq_mul] at hadd
  have hn : n = 1 := by
    have hdivZ : (n : ℤ) ∣ (1 : ℤ) := by
      refine ⟨-Multiplicative.toAdd (ordHom L uπ), ?_⟩
      calc
        (1 : ℤ) = -(-1) := by norm_num
        _ = -((n : ℤ) * Multiplicative.toAdd (ordHom L uπ)) :=
          congrArg Neg.neg hadd
        _ = (n : ℤ) * -Multiplicative.toAdd (ordHom L uπ) := by ring
    apply Nat.eq_one_of_dvd_one
    exact Int.ofNat_dvd.mp (by simpa using hdivZ)
  subst n
  apply Multiplicative.toAdd.injective
  simpa [uπ] using hadd.symm

/-- **完全性の核**: `ordHom u = 1 ↔ u ∈ Im(𝒪[L]ˣ)`（`v(u) = 1 ⇔ u, u⁻¹ ∈ 𝒪[L]`）。 -/
theorem ordHom_eq_one_iff (u : Lˣ) :
    ordHom L u = 1 ↔ ∃ w : 𝒪[L]ˣ, integerUnitsHom L w = u := by
  rw [ordHom_eq_one_iff_val]
  constructor
  · intro h
    have hu1 : (u : L) ∈ 𝒪[L] := (Valuation.mem_integer_iff _ _).mpr (le_of_eq h)
    have hu2 : ((u⁻¹ : Lˣ) : L) ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
    refine ⟨⟨⟨(u : L), hu1⟩, ⟨((u⁻¹ : Lˣ) : L), hu2⟩, ?_, ?_⟩, ?_⟩
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp)
    · exact Units.ext rfl
  · rintro ⟨w, rfl⟩
    exact (ordHom_eq_one_iff_val _).mp (integerUnits_mem_ker_ord w)

/-! ## Ramification scaling -/

/-- Extension of the base maximal ideal is the ramification-index power of the target maximal
ideal in a finite extension of local fields. -/
private theorem map_maximalIdeal_eq_pow_ramificationIdx
    {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [ValuativeExtension K E] :
    Ideal.map (algebraMap 𝒪[K] 𝒪[E]) 𝓂[K] =
      𝓂[E] ^ Ideal.ramificationIdx' 𝓂[K] 𝓂[E] := by
  let pS := Ideal.map (algebraMap 𝒪[K] 𝒪[E]) 𝓂[K]
  have hpS0 : pS ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot
    (IsDiscreteValuationRing.not_a_field 𝒪[K])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hpS0 hϖ
  have hpow : pS = 𝓂[E] ^ n := by
    rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hidx : Ideal.ramificationIdx' 𝓂[K] 𝓂[E] = n := by
    apply Ideal.ramificationIdx'_spec
    · rw [← hpow]
    · change ¬pS ≤ 𝓂[E] ^ (n + 1)
      rw [hpow, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
        Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton,
        pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
      omega
  rw [show Ideal.map (algebraMap 𝒪[K] 𝒪[E]) 𝓂[K] = pS from rfl,
    hpow, hidx]

/-- A base uniformizer acquires normalized order equal to the negative ramification index after
extension to a finite local overfield. -/
private theorem ordHom_map_uniformizer
    {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [ValuativeExtension K E]
    {π : 𝒪[K]} (hπ : Irreducible π) :
    ordHom E
        (Units.map (algebraMap K E).toMonoidHom
          (Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero))) =
      Multiplicative.ofAdd
        (-(Ideal.ramificationIdx' 𝓂[K] 𝓂[E] : ℤ)) := by
  let e := Ideal.ramificationIdx' 𝓂[K] 𝓂[E]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hideal :
      Ideal.span {(algebraMap 𝒪[K] 𝒪[E]) π} =
        Ideal.span {ϖ ^ e} := by
    calc
      Ideal.span {(algebraMap 𝒪[K] 𝒪[E]) π} =
          Ideal.map (algebraMap 𝒪[K] 𝒪[E]) 𝓂[K] := by
            rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
      _ = 𝓂[E] ^ e := map_maximalIdeal_eq_pow_ramificationIdx
      _ = Ideal.span {ϖ ^ e} := by
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hideal
  let uK : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  let uE : Eˣ := Units.map (algebraMap K E).toMonoidHom uK
  let vE : Eˣ := Units.mk0 (ϖ : E) (by exact_mod_cast hϖ.ne_zero)
  have hfactor : uE * integerUnitsHom E u = vE ^ e := by
    apply Units.ext
    change algebraMap K E (π : K) * ((u : 𝒪[E]) : E) = (ϖ : E) ^ e
    have hmap :
        (((algebraMap 𝒪[K] 𝒪[E]) π : 𝒪[E]) : E) =
          algebraMap K E (π : K) := by
      change algebraMap 𝒪[E] E (algebraMap 𝒪[K] 𝒪[E] π) =
        algebraMap K E (algebraMap 𝒪[K] K π)
      rw [← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[E] E,
        IsScalarTower.algebraMap_apply 𝒪[K] K E]
    rw [← hmap]
    simpa using congrArg (fun z : 𝒪[E] => (z : E)) hu
  have hord := congrArg (ordHom E) hfactor
  rw [map_mul, integerUnits_mem_ker_ord, mul_one, map_pow,
    ordHom_irreducible hϖ] at hord
  apply Multiplicative.toAdd.injective
  simpa [uE, uK, vE, e] using congrArg Multiplicative.toAdd hord

/-- Normalized order scales by the ramification index under a finite extension of local fields.

Proved by comparing an arbitrary unit with the matching power of a base uniformizer.  Their
quotient is an integer-ring unit, while the mapped uniformizer has order equal to the negative
ramification index. -/
theorem ordHom_map_eq_ramificationIdx
    {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [ValuativeExtension K E]
    (x : Kˣ) :
    Multiplicative.toAdd
        (ordHom E (Units.map (algebraMap K E).toMonoidHom x)) =
      (Ideal.ramificationIdx' 𝓂[K] 𝓂[E] : ℤ) *
        Multiplicative.toAdd (ordHom K x) := by
  let e := Ideal.ramificationIdx' 𝓂[K] 𝓂[E]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let uπ : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  let z : ℤ := Multiplicative.toAdd (ordHom K x)
  let y : Kˣ := uπ ^ (-z)
  have hordπ : ordHom K uπ = Multiplicative.ofAdd (-1 : ℤ) :=
    ordHom_irreducible hπ
  have hordy : ordHom K y = ordHom K x := by
    apply Multiplicative.toAdd.injective
    simp [y, z, hordπ]
  have hr : ordHom K (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hordy, mul_inv_cancel]
  obtain ⟨w, hw⟩ := (ordHom_eq_one_iff (x * y⁻¹)).mp hr
  let wE : 𝒪[E]ˣ := Units.map (algebraMap 𝒪[K] 𝒪[E]).toMonoidHom w
  have hmapw :
      Units.map (algebraMap K E).toMonoidHom (integerUnitsHom K w) =
        integerUnitsHom E wE := by
    apply Units.ext
    change algebraMap K E (((w : 𝒪[K]) : K)) =
      (((algebraMap 𝒪[K] 𝒪[E]) (w : 𝒪[K]) : 𝒪[E]) : E)
    rw [show ((w : 𝒪[K]) : K) = algebraMap 𝒪[K] K (w : 𝒪[K]) from rfl,
      ← IsScalarTower.algebraMap_apply 𝒪[K] K E,
      IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[E] E]
    rfl
  have hker :
      ordHom E
        (Units.map (algebraMap K E).toMonoidHom (x * y⁻¹)) = 1 := by
    rw [← hw, hmapw]
    exact integerUnits_mem_ker_ord wE
  have hxy :
      ordHom E (Units.map (algebraMap K E).toMonoidHom x) =
        ordHom E (Units.map (algebraMap K E).toMonoidHom y) := by
    have h := hker
    rw [map_mul, map_inv, map_mul] at h
    calc
      _ = ((ordHom E (Units.map (algebraMap K E).toMonoidHom x)) *
          (ordHom E (Units.map (algebraMap K E).toMonoidHom y))⁻¹) *
          ordHom E (Units.map (algebraMap K E).toMonoidHom y) := by simp
      _ = _ := by
        have hh := congrArg
          (fun q => q * ordHom E
            (Units.map (algebraMap K E).toMonoidHom y)) h
        simpa using hh
  rw [hxy]
  have hmapπ := ordHom_map_uniformizer (K := K) (E := E) hπ
  have hmapπadd := congrArg Multiplicative.toAdd hmapπ
  change Multiplicative.toAdd
      (ordHom E (Units.map (algebraMap K E).toMonoidHom uπ)) = -(e : ℤ)
    at hmapπadd
  calc
    Multiplicative.toAdd
        (ordHom E (Units.map (algebraMap K E).toMonoidHom y)) =
      (-z) * Multiplicative.toAdd
        (ordHom E (Units.map (algebraMap K E).toMonoidHom uπ)) := by
          simp [y]
    _ = (e : ℤ) * Multiplicative.toAdd (ordHom K x) := by
      rw [hmapπadd]
      simp [z]
      ring

end LocalFieldBasics
