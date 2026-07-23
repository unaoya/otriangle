import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Otriangle.LFB.Extension.PadicIntExtension

/-!
# 有限拡大 k/ℚ_p への spectral norm 付値装着と位相橋（WP4-1）

柱2核（WP4: 付値の代数閉包延長＋分解群＋frob_tame）の基盤ファイル。
代数拡大 k/ℚ_p に spectral norm 経由の `NormedField`/`Valued` 構造を装着し（PadicAlgCl
パターン・Mathlib/NumberTheory/Padics/Complex.lean 踏襲）、WP2 着地（`PadicIntExtension`）の
ValuativeRel 付値位相との橋を証明する。

## 装着形式（★ロック済み・WP4-1 recon）

抽象 k では `NormedField k := spectralNorm.normedField ℚ_[p] k` を registered instance に
できない（head に p が現れず synthesization order が立たない）。そこで:

- **def パッケージ**: `spectralNormedField`・`spectralValued` を def として提供し、
  利用側が `letI := spectralNormedField p k; letI := spectralValued p k` で装着する。
  `@[implicit_reducible]` が必須（省くと letI 越しの `IsKrasner` 等の synthesis が失敗）。
- 位相橋の証明内部でのみ p を head に持つ private 型シノニム `SpectralAux` を使用
  （public API には出さない）。

## 主結果

- `spectralNormedField` / `spectralIsUltrametricDist` / `spectralNormedAlgebra` /
  `spectralValued`: 装着 def 群。`IsUltrametricDist` ステップ込み（CP0-4 実測の必須手順）。
- `spectral_topology_eq`: **位相橋**。spectral norm の metric 位相 = WP2 文脈の付値位相
  （`IsNonarchimedeanLocalField` の `[TopologicalSpace k]`）。完備体上有限次元の
  ノルム同値（`LinearMap.continuous_of_finiteDimensional` 両方向）による。
- `valuation_le_valuation_iff_spectralNorm_le` 等: **Compatible 系互換補題**。
  ValuativeRel 正準付値（`ValueGroupWithZero k` 値）と spectral norm（ℝ 値）の突き合わせ。
  statement は unbundled な `spectralNorm ℚ_[p] k` で表現され、letI 装着なしで消費可能。
- `spectralValued_v_compatible`: `(spectralValued p k).v` が正準 `ValuativeRel k` と
  Compatible であること（利用側 `haveI`）。

## 消費側（WP4-2・WP3 CP3-4）の使い方

解析（exp/log の収束・Krasner 系）は `letI := spectralNormedField p k` 装着下で行い、
結果は本ファイルの互換補題で ValuativeRel 語彙（`𝒪[k]`・`valuation k`）へ運ぶ。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing Filter
open scoped NNReal Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section GaloisIsometry

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]

/-- An automorphism over an intermediate field preserves the spectral norm over `ℚ_p`. -/
theorem spectralNorm_algEquiv (σ : L ≃ₐ[k] L) (x : L) :
    spectralNorm ℚ_[p] L (σ x) = spectralNorm ℚ_[p] L x := by
  rw [← AlgEquiv.restrictScalars_apply (R := ℚ_[p]) σ x]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm

end GaloisIsometry

/-! ## 装着 def 群（PadicAlgCl パターン） -/

section Attach

variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- 代数拡大 k/ℚ_p 上の spectral norm による `NormedField` 構造。
グローバル instance にはできない（head に p が現れない）ため、利用側が
`letI := spectralNormedField p k` で装着する。 -/
@[implicit_reducible]
def spectralNormedField : NormedField k := spectralNorm.normedField ℚ_[p] k

/-- spectral norm の距離は超距離（PadicAlgCl パターンの必須ステップ。省くと
`NormedField.toValued` ほかの synthesis が失敗する）。利用側 `haveI`。 -/
theorem spectralIsUltrametricDist :
    letI := spectralNormedField p k
    IsUltrametricDist k := by
  letI := spectralNormedField p k
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := k))

/-- spectral norm による `NormedAlgebra ℚ_[p] k` 構造（`spectralNormedField` 装着下）。 -/
@[implicit_reducible]
def spectralNormedAlgebra :
    letI := spectralNormedField p k
    NormedAlgebra ℚ_[p] k :=
  spectralNorm.normedAlgebra ℚ_[p] k

/-- spectral norm による `Valued k ℝ≥0` 構造（`NormedField.toValued` 経由）。
uniformity は `spectralNormedField` の metric uniformity と defeq。 -/
@[implicit_reducible]
def spectralValued : Valued k ℝ≥0 :=
  letI := spectralNormedField p k
  haveI := spectralIsUltrametricDist p k
  NormedField.toValued

/-- `spectralValued` の付値は spectral norm そのもの（letI 非依存でアクセス可能）。 -/
theorem spectralValued_v_eq (x : k) :
    (spectralValued p k).v x = ⟨spectralNorm ℚ_[p] k x, spectralNorm_nonneg x⟩ := rfl

end Attach

/-! ## 位相橋の内部装置（private・public API には出さない） -/

/-- 位相橋証明内部専用の型シノニム: p を head に持たせて spectral norm 系 instance を
局所的に registered にする。消費側はこの型を使わないこと。 -/
private def SpectralAux (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra ℚ_[p] k] : Type _ := k

namespace SpectralAux

variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

private instance : Field (SpectralAux p k) := ‹Field k›
private instance : Algebra ℚ_[p] (SpectralAux p k) := ‹Algebra ℚ_[p] k›
private instance : Algebra.IsAlgebraic ℚ_[p] (SpectralAux p k) := ‹Algebra.IsAlgebraic ℚ_[p] k›
private instance : NormedField (SpectralAux p k) :=
  spectralNorm.normedField ℚ_[p] (SpectralAux p k)
private instance : NormedAlgebra ℚ_[p] (SpectralAux p k) :=
  spectralNorm.normedAlgebra ℚ_[p] (SpectralAux p k)

/-- 明示 cast（`WithVal` パターン）: elaboration を `SpectralAux` 側 instance に固定する。 -/
private def of (x : k) : SpectralAux p k := x

end SpectralAux

/-! ## 位相橋と Compatible 系互換補題（WP2 文脈） -/

section Bridge

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

private instance : FiniteDimensional ℚ_[p] (SpectralAux p k) := ‹FiniteDimensional ℚ_[p] k›

private def spectralToValuative : SpectralAux p k →ₗ[ℚ_[p]] k :=
  { toFun := fun x => (x : k)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def valuativeToSpectral : k →ₗ[ℚ_[p]] SpectralAux p k :=
  { toFun := fun x => (x : SpectralAux p k)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- **位相橋**: spectral norm の metric 位相は WP2 文脈の付値位相
（`IsNonarchimedeanLocalField k` の `[TopologicalSpace k]`）と一致する。
完備体上有限次元のノルム同値（両方向 `LinearMap.continuous_of_finiteDimensional`）による。 -/
theorem spectral_topology_eq :
    (spectralNormedField p k).toMetricSpace.toUniformSpace.toTopologicalSpace
      = ‹TopologicalSpace k› := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp
      (LinearMap.continuous_of_finiteDimensional (spectralToValuative p k))
  · exact continuous_id_iff_le.mp
      (LinearMap.continuous_of_finiteDimensional (valuativeToSpectral p k))

/-- 位相橋の `Valued` 版: `spectralValued` の誘導位相も WP2 付値位相と一致する
（`spectralValued` の uniformity が metric uniformity と defeq であることによる）。 -/
theorem spectralValued_topology_eq :
    (spectralValued p k).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace k› :=
  spectral_topology_eq p k

private theorem nhds_zero_spectralAux_eq :
    (𝓝 (0 : SpectralAux p k)) = (𝓝 (0 : k)) :=
  congrArg (fun t => @nhds k t 0) (spectral_topology_eq p k)

end Bridge

/-! ### <1 判定: 両側の topologically nilpotent 特徴づけ -/

section ValuativeLimit

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

private theorem valuation_lt_one_iff_tendsto (x : k) :
    valuation k x < 1 ↔ Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := by
  obtain ⟨⟨f, hf⟩⟩ := IsRankLeOne.nonempty (R := k)
  constructor
  · intro hx
    rw [(IsValuativeTopology.hasBasis_nhds_zero k).tendsto_right_iff]
    rintro γ -
    have hf1 : f (valuation k x) < 1 := by simpa using hf hx
    have hfγ : (0 : ℝ≥0) < f γ := by
      simp only [pos_iff_ne_zero, ne_eq, map_eq_zero]
      exact γ.ne_zero
    have htends : Tendsto (fun n : ℕ => (f (valuation k x)) ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hf1
    filter_upwards [htends.eventually_lt_const hfγ] with n hn
    show valuation k (x ^ n) < γ
    rw [map_pow]
    exact hf.lt_iff_lt.mp (by rwa [map_pow])
  · intro hx
    rw [(IsValuativeTopology.hasBasis_nhds_zero k).tendsto_right_iff] at hx
    obtain ⟨n, hn⟩ := (hx 1 trivial).exists
    have hn' : valuation k x ^ n < 1 := by
      simpa [map_pow] using hn
    by_contra hge
    exact absurd hn' (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hge) n))

end ValuativeLimit

section SpectralLemmas

variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

private theorem spectralNorm_lt_one_iff_tendsto (x : k) :
    spectralNorm ℚ_[p] k x < 1 ↔
      Tendsto (fun n : ℕ => (SpectralAux.of p k x) ^ n) atTop (𝓝 0) := by
  have hnorm : ∀ n : ℕ, ‖(SpectralAux.of p k x) ^ n‖ = (spectralNorm ℚ_[p] k x) ^ n :=
    fun n => by rw [norm_pow]; rfl
  constructor
  · intro hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (spectralNorm_nonneg x) hx
  · intro hx
    have h := tendsto_zero_iff_norm_tendsto_zero.mp hx
    simp only [hnorm] at h
    have := tendsto_pow_atTop_nhds_zero_iff.mp h
    rwa [abs_of_nonneg (spectralNorm_nonneg x)] at this

private theorem spectralNorm_inv (x : k) :
    spectralNorm ℚ_[p] k x⁻¹ = (spectralNorm ℚ_[p] k x)⁻¹ := by
  letI := spectralNormedField p k
  exact norm_inv x

private theorem spectralNorm_eq_zero_iff (x : k) :
    spectralNorm ℚ_[p] k x = 0 ↔ x = 0 := by
  letI := spectralNormedField p k
  exact norm_eq_zero (a := x)

end SpectralLemmas

section Bridge

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

/-- **Compatible 系・<1 判定**: 正準付値の <1 と spectral norm の <1 は一致
（両側の topologically nilpotent 特徴づけ＋位相橋）。 -/
theorem valuation_lt_one_iff_spectralNorm_lt_one (x : k) :
    valuation k x < 1 ↔ spectralNorm ℚ_[p] k x < 1 := by
  rw [valuation_lt_one_iff_tendsto k x, spectralNorm_lt_one_iff_tendsto p k x,
    nhds_zero_spectralAux_eq p k]
  exact Iff.rfl

/-! ### ≤1・full 版への展開 -/

/-- **Compatible 系・≤1 判定**（整数環判定）。 -/
theorem valuation_le_one_iff_spectralNorm_le_one (x : k) :
    valuation k x ≤ 1 ↔ spectralNorm ℚ_[p] k x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [spectralNorm_zero]
  · have hv : valuation k x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    have hs : spectralNorm ℚ_[p] k x ≠ 0 := fun h =>
      hx ((spectralNorm_eq_zero_iff p k x).mp h)
    rw [← not_lt, ← not_lt]
    apply not_congr
    have key := valuation_lt_one_iff_spectralNorm_lt_one p k x⁻¹
    rw [map_inv₀, spectralNorm_inv p k x] at key
    rw [← inv_lt_one₀ (zero_lt_iff.mpr hv), key,
      inv_lt_one₀ (lt_of_le_of_ne (spectralNorm_nonneg x) (Ne.symm hs))]

/-- **Compatible 系・full 版**: 正準付値の大小と spectral norm の大小は一致する。 -/
theorem valuation_le_valuation_iff_spectralNorm_le (x y : k) :
    valuation k x ≤ valuation k y ↔
      spectralNorm ℚ_[p] k x ≤ spectralNorm ℚ_[p] k y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, Valuation.zero_iff, spectralNorm_zero]
    constructor
    · rintro rfl; simp [spectralNorm_zero]
    · intro h
      exact (spectralNorm_eq_zero_iff p k x).mp
        (le_antisymm h (spectralNorm_nonneg x))
  · have hsy : (0 : ℝ) < spectralNorm ℚ_[p] k y :=
      lt_of_le_of_ne (spectralNorm_nonneg y)
        (Ne.symm fun h => hy ((spectralNorm_eq_zero_iff p k y).mp h))
    have hvy : valuation k y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
    have hdiv : spectralNorm ℚ_[p] k (x / y) =
        spectralNorm ℚ_[p] k x / spectralNorm ℚ_[p] k y := by
      letI := spectralNormedField p k
      exact norm_div x y
    have := valuation_le_one_iff_spectralNorm_le_one p k (x / y)
    rw [map_div₀, hdiv, div_le_one₀ (zero_lt_iff.mpr hvy), div_le_one hsy] at this
    exact this

/-- **Compatible 系・lt 版**。 -/
theorem valuation_lt_valuation_iff_spectralNorm_lt (x y : k) :
    valuation k x < valuation k y ↔
      spectralNorm ℚ_[p] k x < spectralNorm ℚ_[p] k y :=
  lt_iff_lt_of_le_iff_le (valuation_le_valuation_iff_spectralNorm_le p k (x := y) (y := x))

/-- `spectralValued` の付値は正準 `ValuativeRel k` と Compatible（語彙突き合わせ:
`ValueGroupWithZero k` vs `ℝ≥0`）。`spectralValued` が letI 装着のため instance 化は
できない — 利用側 `haveI := spectralValued_v_compatible p k`。 -/
theorem spectralValued_v_compatible : ((spectralValued p k).v).Compatible := by
  constructor
  intro x y
  rw [Valuation.Compatible.vle_iff_le (v := valuation k),
    valuation_le_valuation_iff_spectralNorm_le p k]
  exact (NNReal.coe_le_coe (r₁ := (spectralValued p k).v x)
    (r₂ := (spectralValued p k).v y)).symm

/-- 整数環の互換: `𝒪[k]`（ValuativeRel 正準語彙）は spectral norm の単位閉球。 -/
theorem mem_integer_iff_spectralNorm_le_one (x : k) :
    x ∈ 𝒪[k] ↔ spectralNorm ℚ_[p] k x ≤ 1 :=
  (Valuation.mem_integer_iff _ _).trans (valuation_le_one_iff_spectralNorm_le_one p k x)

/-- 極大イデアルの互換: `𝓂[k]` は spectral norm の開単位球。 -/
theorem mem_maximalIdeal_iff_spectralNorm_lt_one (x : 𝒪[k]) :
    x ∈ 𝓂[k] ↔ spectralNorm ℚ_[p] k (x : k) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    valuation_lt_one_iff_spectralNorm_lt_one p k]

/-! ## Absolute ramification and the norm of a uniformizer -/

/-- A unit of the integer ring has spectral norm one in the fraction field.

Proved by combining:
- the closed-unit-ball description `mem_integer_iff_spectralNorm_le_one` for the unit and
  its inverse;
- multiplicativity of the spectral norm;
- the identity `u * u⁻¹ = 1`. -/
theorem spectralNorm_integer_unit (u : 𝒪[k]ˣ) :
    spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k)) = 1 := by
  letI := spectralNormedField p k
  change ‖(((u : 𝒪[k]) : k))‖ = 1
  have hle : ‖(((u : 𝒪[k]) : k))‖ ≤ 1 :=
    (mem_integer_iff_spectralNorm_le_one p k _).mp (u : 𝒪[k]).property
  have hinvle : ‖(((↑(u⁻¹) : 𝒪[k]) : k))‖ ≤ 1 :=
    (mem_integer_iff_spectralNorm_le_one p k _).mp ((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]).property
  have hprod :
      ‖(((u : 𝒪[k]) : k))‖ * ‖(((↑(u⁻¹) : 𝒪[k]) : k))‖ = 1 := by
    rw [← norm_mul]
    have hunit : (((u : 𝒪[k]) : k)) * (((↑(u⁻¹) : 𝒪[k]) : k)) = 1 := by
      change algebraMap 𝒪[k] k
        ((u : 𝒪[k]) * ((↑(u⁻¹) : 𝒪[k]))) = algebraMap 𝒪[k] k 1
      simp
    rw [hunit, norm_one]
  nlinarith [norm_nonneg (((u : 𝒪[k]) : k)),
    norm_nonneg (((↑(u⁻¹) : 𝒪[k]) : k))]

/-- If `π` is a uniformizer of `𝒪[k]`, then its spectral norm raised to the absolute
ramification index is `p⁻¹`.

Proved by combining:
- `map_maximalIdeal_eq_pow_absRamificationIdx` and the fact that the two maximal ideals are
  generated by `p` and `π` respectively;
- equality of principal ideals as association by an integer-ring unit;
- `spectralNorm_integer_unit` and `spectralNorm_extends`. -/
theorem spectralNorm_uniformizer_pow_absRamificationIdx {π : 𝒪[k]}
    (hπ : Irreducible π) :
    spectralNorm ℚ_[p] k (π : k) ^ absRamificationIdx (p := p) k = (p : ℝ)⁻¹ := by
  have hideal :
      Ideal.span {(algebraMap 𝒪[ℚ_[p]] 𝒪[k]) (p : 𝒪[ℚ_[p]])} =
        Ideal.span {π ^ absRamificationIdx (p := p) k} := by
    calc
      Ideal.span {(algebraMap 𝒪[ℚ_[p]] 𝒪[k]) (p : 𝒪[ℚ_[p]])} =
          Ideal.map (algebraMap 𝒪[ℚ_[p]] 𝒪[k]) 𝓂[ℚ_[p]] := by
            rw [maximalIdeal_integer_padic_eq_span_p, Ideal.map_span, Set.image_singleton]
      _ = 𝓂[k] ^ absRamificationIdx (p := p) k :=
        map_maximalIdeal_eq_pow_absRamificationIdx k
      _ = Ideal.span {π ^ absRamificationIdx (p := p) k} := by
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hideal
  have hmap :
      (((algebraMap 𝒪[ℚ_[p]] 𝒪[k]) (p : 𝒪[ℚ_[p]]) : 𝒪[k]) : k) =
        algebraMap ℚ_[p] k (p : ℚ_[p]) := by
    change algebraMap 𝒪[k] k (algebraMap 𝒪[ℚ_[p]] 𝒪[k] (p : 𝒪[ℚ_[p]])) = _
    rw [← IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] 𝒪[k] k,
      IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] k,
      algebraMap_integer_padic_apply]
    congr 1
  have hu_k :
      (((algebraMap 𝒪[ℚ_[p]] 𝒪[k]) (p : 𝒪[ℚ_[p]]) : 𝒪[k]) : k) *
          (((u : 𝒪[k]) : k)) = (π : k) ^ absRamificationIdx (p := p) k := by
    simpa using congrArg (fun z : 𝒪[k] ↦ (z : k)) hu
  letI := spectralNormedField p k
  have hu_norm := congrArg norm hu_k
  have hu_unit : ‖(((u : 𝒪[k]) : k))‖ = 1 := spectralNorm_integer_unit p k u
  have hbase : ‖algebraMap ℚ_[p] k (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    change spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k (p : ℚ_[p])) = _
    rw [spectralNorm_extends, Padic.norm_p]
  rw [norm_mul, norm_pow, hmap, hu_unit, hbase, mul_one] at hu_norm
  exact hu_norm.symm

/-- Integer form of the convergence-radius inequality for a uniformizer `π`:
the analytic inequality is equivalent to `n (p - 1) > e(k/ℚ_p)`.

Proved by combining:
- `spectralNorm_uniformizer_pow_absRamificationIdx`;
- positivity and strict subunit norm of a uniformizer;
- strict antitonicity of natural powers for a real number in `(0, 1)`. -/
theorem uniformizer_spectralNorm_numeric_iff {π : 𝒪[k]} (hπ : Irreducible π) (n : ℕ) :
    (spectralNorm ℚ_[p] k (π : k) ^ n) ^ (p - 1) * p < 1 ↔
      n * (p - 1) > absRamificationIdx (p := p) k := by
  let x := spectralNorm ℚ_[p] k (π : k)
  have hxpos : 0 < x := by
    letI := spectralNormedField p k
    exact norm_pos_iff.mpr (by exact_mod_cast hπ.ne_zero)
  have hxlt : x < 1 := by
    apply (mem_maximalIdeal_iff_spectralNorm_lt_one p k π).mp
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (x ^ n) ^ (p - 1) * (p : ℝ) < 1 ↔ _
  rw [← pow_mul, ← lt_div_iff₀ hp, one_div,
    ← spectralNorm_uniformizer_pow_absRamificationIdx p k hπ,
    pow_lt_pow_iff_right_of_lt_one₀ hxpos hxlt]

end Bridge

end

end LocalFieldBasics
