import Otriangle.LFB.LocalField.Units

/-!
# Higher units — 単一局所体の高次単数 filtration

局所体 `L` の高次単数群 `U⁽ⁱ⁾ = 1 + 𝓂[L]^i`、降下包含、およびその加法化を定義する。
Galois 作用や次数付き商は `GaloisAction.HigherUnitFiltration` で扱う。
-/

open ValuativeRel IsLocalRing

noncomputable section

namespace LocalFieldBasics

universe u

/-- The `i`-th higher-unit subgroup `U⁽ⁱ⁾ = 1 + 𝓂[L]^i` of `𝒪[L]ˣ`. -/
def higherUnitGroup (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (i : ℕ) : Subgroup 𝒪[L]ˣ where
  carrier := {a | (a : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (↑(a * b) : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i
    rw [show (↑(a * b) : 𝒪[L]) - 1 = ((a : 𝒪[L]) - 1) * (b : 𝒪[L]) +
        ((b : 𝒪[L]) - 1) by
      change (a : 𝒪[L]) * (b : 𝒪[L]) - 1 = _
      ring]
    exact ((maximalIdeal 𝒪[L]) ^ i).add_mem
      (((maximalIdeal 𝒪[L]) ^ i).mul_mem_right _ ha) hb
  inv_mem' := by
    intro a ha
    change (↑a⁻¹ : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i
    rw [show (↑a⁻¹ : 𝒪[L]) - 1 = -((a : 𝒪[L]) - 1) * (↑a⁻¹ : 𝒪[L]) by
      have hmul : (a : 𝒪[L]) * (↑a⁻¹ : 𝒪[L]) = 1 :=
        congrArg Units.val (mul_inv_cancel a)
      rw [neg_mul, sub_mul, one_mul, hmul]
      ring]
    exact ((maximalIdeal 𝒪[L]) ^ i).mul_mem_right _
      (((maximalIdeal 𝒪[L]) ^ i).neg_mem ha)

/-- 高次単数 filtration は降下的で、`U⁽ⁱ⁺¹⁾ ≤ U⁽ⁱ⁾` である。 -/
theorem higherUnitGroup_succ_le (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (i : ℕ) :
    higherUnitGroup L (i + 1) ≤ higherUnitGroup L i := by
  intro a ha
  exact (Ideal.pow_le_pow_right (I := maximalIdeal 𝒪[L]) (Nat.le_succ i)) ha

/-- `U⁽ⁱ⁺¹⁾` から `U⁽ⁱ⁾` への包含を乗法準同型として束ねる。 -/
def higherUnitInclMonoidHom (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (i : ℕ) :
    ↥(higherUnitGroup L (i + 1)) →* ↥(higherUnitGroup L i) :=
  Subgroup.inclusion (higherUnitGroup_succ_le L i)

/-- 高次単数群の包含を加法化した準同型。 -/
def higherUnitInclAddHom (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (i : ℕ) :
    Additive ↥(higherUnitGroup L (i + 1)) →+ Additive ↥(higherUnitGroup L i) :=
  (higherUnitInclMonoidHom L i).toAdditive

/-- 高次単数群の包含を `ℤ`-線形写像として束ねる。 -/
def higherUnitInclLinearMap (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (i : ℕ) :
    Additive ↥(higherUnitGroup L (i + 1)) →ₗ[ℤ] Additive ↥(higherUnitGroup L i) :=
  (higherUnitInclAddHom L i).toIntLinearMap

/-- `U⁽ⁱ⁾` の加法化の中で、次段 `U⁽ⁱ⁺¹⁾` の像がなす部分加群。 -/
def higherUnitNextSubmodule (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (i : ℕ) :
    Submodule ℤ (Additive ↥(higherUnitGroup L i)) :=
  LinearMap.range (higherUnitInclLinearMap L i)

end LocalFieldBasics
