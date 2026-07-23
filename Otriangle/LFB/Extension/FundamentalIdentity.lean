import Otriangle.LFB.Extension.CompleteIntegralClosure
import Mathlib.NumberTheory.RamificationInertia.Basic

/-!
# 局所体の基本等式 [L:K] = e·f

非アルキメデス局所体の有限分離拡大 `L/K` に対して

  `Module.finrank K L = e · f`

を示す。ここで `e` は整数環の極大イデアルの分岐指数、
`f` は惰性次数（剰余体拡大次数）。

本体は Mathlib `Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing` の適用であり、
必要な instance 設定は `CompleteIntegralClosure.lean` で構築済み。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing

universe u v

/-- **局所体の基本等式（一般版）** `[L:K] = e·f`。
`e` は `𝓂[K]` の `𝒪[L]` における分岐指数、`f` は惰性次数。 -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_ext
    (k : Type u) (L : Type v)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
    [Algebra.IsSeparable k L] :
    Module.finrank k L =
      Ideal.ramificationIdx' 𝓂[k] 𝓂[L] * Ideal.inertiaDeg' 𝓂[k] 𝓂[L] := by
  have hbot : 𝓂[k] ≠ ⊥ := fun h =>
    IsDiscreteValuationRing.not_isField 𝒪[k] (isField_iff_maximalIdeal_eq.mpr h)
  exact (Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing (S := 𝒪[L])
    (K := k) (L := L) hbot).symm

end LocalFieldBasics
