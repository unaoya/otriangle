import Otriangle.LFB.Extension.AlgClosureValuation
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# 代数閉包の付値環の分解群（WP4-2・柱2核本体）

柱2核の Galois 作用部分。`Extension/AlgClosureValuation.lean` の `Avs` 環論を消費し、

- 有限拡大の付値保存は `GaloisLocalExtension`の一般版を参照。その版は
  `IsGalois` 文脈なので、非 Galois 有限拡大で必要なら `Algebra.IsSeparable` へ弱めるのが将来課題。
- **S3（③雛形版）**: 出口雛形 `decomp_top` の現行語彙
  `algClosure_decompositionSubgroup_eq_top`。

## 証明の設計（★ロック済み・WP4-2 recon）

σ の付値保存は spectral norm の一意性経由（確定済み設計）。mathlib 既存の
`spectralNorm_eq_of_equiv`（Gal 作用は minpoly を変えないため spectral norm の等距）で
`‖σx‖ = ‖x‖` を出し、WP4-1 の `valuation_le_valuation_iff_spectralNorm_le` で正準付値語彙
（`ValueGroupWithZero k`）へ運ぶ。分解群 = ⊤ は stabilizer 帰着
（`MulAction.mem_stabilizer_iff` → `ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem`）。

④（frob_tame・wildInertia）は本ファイルのスコープ外（WP4-3 に分割・★ロック裁定）。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing
open scoped Pointwise NNReal

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-! ## S3: 分解群 = ⊤（出口雛形 decomp_top） -/

/-- **分解群 = ⊤（出口雛形 decomp_top・③本体）**: `Avs` の `Gal(k̄/k)` における
分解群は全体（完備局所体上の付値延長の Galois 不変性）。 -/
theorem algClosure_decompositionSubgroup_eq_top :
    ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  refine MulAction.mem_stabilizer_iff.mpr ?_
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    mem_algClosureValuationSubring_iff]
  show spectralNorm ℚ_[p] (AlgebraicClosure k) (σ⁻¹ x) ≤ 1
    ↔ spectralNorm ℚ_[p] (AlgebraicClosure k) x ≤ 1
  rw [spectralNorm_algEquiv p σ⁻¹ x]

end

end LocalFieldBasics
