import Otriangle.LFB.Analysis.NonarchimedeanExpLog
import Otriangle.LFB.Extension.SpectralExtension

/-!
# spectral norm 上の exp/log 装着部品

`NonarchimedeanExpLog.lean` の汎用 exp/log ライブラリを有限次 ℚ_p 拡大へ適用するため、
spectral norm に `NontriviallyNormedField` と `CompleteSpace` を装着する。
-/

namespace LocalFieldBasics

open Filter NormedSpace
open scoped NNReal ENNReal Topology Nat

noncomputable section

/-! ## 有限拡大 k への装着部品 -/

section Attach

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- spectral norm の非自明性 witness 付き `NontriviallyNormedField` 装着
（WP4-1 `spectralNormedField` の拡張・利用側 letI）。 -/
@[implicit_reducible]
def spectralNontriviallyNormedField : NontriviallyNormedField k :=
  letI := spectralNormedField p k
  { spectralNormedField p k with
    non_trivial := by
      refine ⟨algebraMap ℚ_[p] k ((p : ℚ_[p])⁻¹), ?_⟩
      have h1 : ‖algebraMap ℚ_[p] k ((p : ℚ_[p])⁻¹)‖
          = spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k ((p : ℚ_[p])⁻¹)) := rfl
      rw [h1, spectralNorm_extends, norm_inv, Padic.norm_p, inv_inv]
      exact_mod_cast hp.out.one_lt }

/-- `CompleteSpace k`（spectral norm 位相・有限次元）。利用側 `haveI`。 -/
theorem spectralCompleteSpace [FiniteDimensional ℚ_[p] k] :
    letI := spectralNormedField p k
    letI := spectralNormedAlgebra p k
    CompleteSpace k := by
  letI := spectralNormedField p k
  letI := spectralNormedAlgebra p k
  exact FiniteDimensional.complete ℚ_[p] k

end Attach

end

end LocalFieldBasics
