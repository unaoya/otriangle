import Otriangle.LFB.Extension.SpectralExpLog
import Otriangle.LFB.Extension.PadicIntExtension

/-!
# Gal 同変 relative exp/log（p-進限定）

有限 Galois 局所拡大に対する Gal 同変 exp/log
（`kExp_algEquiv` / `kLog_algEquiv`）を供給する。
`GaloisLocalExtension.lean` の変数文脈に p-進 scope
（`[Algebra ℚ_[p] k][Algebra ℚ_[p] L][IsScalarTower ℚ_[p] k L]` 塔）を敷いた新ファイル。

## 設計（CP5-4b2 recon 受理済）

- **CP-A（器 p-進 scope）**: 有限 Galois 局所拡大 `L/k` を ℚ_p 上の塔で捉え、`L` への spectral
  構造装着（`spectralNontriviallyNormedField`/`spectralCompleteSpace`）に必要な
  `FiniteDimensional ℚ_[p] L` を塔 trans で供給（`finiteDimensional_padic`）。
  `Module.Finite.trans` は synth ループ回避で instance 化されていないため、明示補題で供給する
  （section-local instance は `k` が metavariable ゆえ synthesization order を持てない・実測）。
- **CP-B（Gal 同変 relative exp/log）**: `SpectralExpLog.lean` の generic-K kit（`kExp`/`kLog`）は
  そのまま `L` に効く。`σ : L ≃ₐ[k] L` の spectral 等距（`spectralNorm_eq_of_equiv` の L 版）
  ⇒ 連続（norm bound）⇒ `map_tsum`（ring hom σ が係数固定・冪と可換）で
  `σ (kExp x) = kExp (σ x)`・`σ (kLog x) = kLog (σ x)` を得る。

## 罠 #1（ambient 付値位相 vs spectral 位相）の回避

`kExp`/`kLog` の `tsum` は装着した spectral `NormedField` の位相で計算される。器の
ambient 付値位相 `[TopologicalSpace L]`（`IsNonarchimedeanLocalField L`）が同時に在ると
`Summable`/`Continuous` の位相が二重化し diamond になる（spectral = ambient だが非 defeq）。
そこで **CP-B（equivariance）は ambient 付値位相を持たない最小 p-進文脈**
（`[TopologicalSpace L]`・`ValuativeRel L`・`IsNonarchimedeanLocalField L` を**入れない**）で述べる。
`σ : L ≃ₐ[k] L` と p-進代数構造のみで閉じるため、器の全文脈は不要（consumer が instantiate）。

## 消費（CP-C/CP-E への引き継ぎ）

- CP-C（`𝓂_L^n ≅ U⁽ⁿ⁾` Rep 同型）: 器 full context で `haveI := finiteDimensional_padic p k L`
  ののち `spectralNontriviallyNormedField p L` 装着、`kExp_algEquiv`/`kLog_algEquiv` で
  ball の Gal 同変性を得る（`σ` は `galMulSemiringAction` の `L ≃ₐ[k] L`）。
- 収束条件は unbundled `spectralNorm ℚ_[p] L` で表現（letI 非依存）。CP-C は
  `valuation_le_valuation_iff_spectralNorm_le`（WP4-1）で `𝓂_L^n = {v ≤ |π|ⁿ}` を
  spectralNorm 条件に翻訳して供給する。

`GaloisDeepUnits` が本モジュールと `GaloisLocalExtension` を import し、両系統は合流済み。
-/

open scoped NNReal Nat

namespace LocalFieldBasics

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-! ## CP-B: Gal 同変 relative exp/log

ambient 付値位相を持たない最小 p-進文脈（罠 #1 回避）。`σ : L ≃ₐ[k] L` と塔
`ℚ_p ⊆ k ⊆ L` のみを仮定する。`FiniteDimensional ℚ_[p] L` は consumer が
`finiteDimensional_padic` 等で供給する（`Algebra.IsAlgebraic ℚ_[p] L` が従い spectral 装着可）。 -/

section RelativeExpLog

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] L]

/-- **`kExp` の Gal 同変性**: `σ (kExp x) = kExp (σ x)`（strict 整数冪条件下）。
等距 ⇒ 連続（norm bound）⇒ `map_tsum`。係数 `(n!)⁻¹` は nat-cast 逆元で ring hom `σ` が固定し、
`σ (xⁿ) = (σ x)ⁿ`。収束条件は unbundled `spectralNorm ℚ_[p] L x` で表現。 -/
theorem kExp_algEquiv (σ : L ≃ₐ[k] L) {x : L}
    (hx : spectralNorm ℚ_[p] L x ^ (p - 1) * (p : ℝ) < 1) :
    letI := spectralNontriviallyNormedField p L
    σ (kExp x) = kExp (σ x) := by
  letI := spectralNontriviallyNormedField p L
  haveI := spectralIsUltrametricDist p L
  haveI := spectralNormedAlgebra p L
  haveI : CompleteSpace L := spectralCompleteSpace p L
  -- 連続性（spectral norm bound ⇒ kExp の tsum 位相と整合）
  have hc := AddMonoidHomClass.continuous_of_bound (σ.toRingEquiv.toRingHom : L →+* L) 1
    (fun y => by rw [one_mul]; exact le_of_eq (spectralNorm_algEquiv p σ y))
  have hxnorm : ‖x‖ ^ (p - 1) * (p : ℝ) < 1 := hx
  have hball := mem_eball_expSeries_radius_of_ultra p hxnorm
  have hsum : Summable (fun n : ℕ => ((n ! : L))⁻¹ * x ^ n) := by
    refine (NormedSpace.norm_expSeries_summable_of_mem_ball' x hball).of_norm.congr fun n => ?_
    rw [smul_eq_mul]
  have hmap := Summable.map_tsum hsum (σ.toRingEquiv.toRingHom : L →+* L) hc
  show (σ.toRingEquiv.toRingHom : L →+* L) (kExp x) = kExp (σ x)
  rw [kExp, hmap, kExp]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_inv₀, map_natCast, map_pow]
  rfl

/-- **`kLog` の Gal 同変性**: `σ (kLog x) = kLog (σ x)`（`‖x − 1‖ < 1`）。
等距 ⇒ 連続 ⇒ `map_tsum`。係数 `(-1)^(n+1)·n⁻¹` は ring hom `σ` が固定し、`σ ((x−1)ⁿ) = (σx−1)ⁿ`。 -/
theorem kLog_algEquiv (σ : L ≃ₐ[k] L) {x : L}
    (hx : spectralNorm ℚ_[p] L (x - 1) < 1) :
    letI := spectralNontriviallyNormedField p L
    σ (kLog x) = kLog (σ x) := by
  letI := spectralNontriviallyNormedField p L
  haveI := spectralIsUltrametricDist p L
  haveI := spectralNormedAlgebra p L
  have hc := AddMonoidHomClass.continuous_of_bound (σ.toRingEquiv.toRingHom : L →+* L) 1
    (fun y => by rw [one_mul]; exact le_of_eq (spectralNorm_algEquiv p σ y))
  have hx1 : ‖x - 1‖ < 1 := hx
  have hsum := kLog_summable p hx1
  have hmap := Summable.map_tsum hsum (σ.toRingEquiv.toRingHom : L →+* L) hc
  show (σ.toRingEquiv.toRingHom : L →+* L) (kLog x) = kLog (σ x)
  rw [kLog, hmap, kLog]
  refine tsum_congr fun n => ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, map_natCast, map_sub]
  rfl

end RelativeExpLog

end

end LocalFieldBasics
