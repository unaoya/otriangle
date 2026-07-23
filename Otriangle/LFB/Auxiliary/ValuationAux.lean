import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# LocalFieldBasics.ValuationAux — 分岐理論の補助

IUT 局所復元向けの補題は `IUTInterface.LocalReconstruction` へ分離し、
本モジュールには惰性群の正規性のみを残す。
-/

namespace LocalFieldBasics

/-- 惰性群 `inertiaSubgroup K A` は分解群の正規部分群（剰余体自己同型への準同型の核ゆえ）。axiom 非依存。 -/
instance instInertiaSubgroupNormal {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) : (ValuationSubring.inertiaSubgroup K A).Normal := by
  unfold ValuationSubring.inertiaSubgroup; infer_instance

end LocalFieldBasics
