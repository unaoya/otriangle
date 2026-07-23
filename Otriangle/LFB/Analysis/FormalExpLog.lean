import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# exp/log の形式相互逆

`PowerSeries.exp` と `PowerSeries.log` の形式的な相互逆恒等式を、位相体や p 進数に
依存しない `ℚ`-algebra 上で与える。
-/

namespace LocalFieldBasics

noncomputable section

open PowerSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- 形式恒等式 `(1 + X) · log' = 1`（`deriv_log` の係数 telescoping）。 -/
theorem one_add_X_mul_derivative_log : (1 + X : A⟦X⟧) * d⁄dX A (log A) = 1 := by
  rw [deriv_log]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk]
    simp [pow_succ, zero_add]

/-- `(1 + X) · log' = 1` に `exp - 1` を代入した形: `exp · log'(exp - 1) = 1`。 -/
theorem exp_mul_derivative_log_subst_exp_sub_one :
    exp A * (d⁄dX A (log A)).subst (exp A - 1) = 1 := by
  have h := congrArg (substAlgHom (HasSubst.exp_sub_one (A := A)))
    (one_add_X_mul_derivative_log A)
  simp only [map_mul, map_add, map_one, coe_substAlgHom] at h
  have h1 : (1 : A⟦X⟧) + (exp A - 1) = exp A := by ring
  rw [subst_X HasSubst.exp_sub_one, h1] at h
  exact h

variable [IsAddTorsionFree A]

/-- **形式相互逆（順方向）**: `log(exp X − 1 について) = X`。微分方程式
（両辺の微分が 1・定数項 0）による。 -/
theorem log_subst_exp_sub_one : (log A).subst (exp A - 1) = X := by
  apply derivative.ext
  · rw [derivative_subst A HasSubst.exp_sub_one, derivative_X]
    have hde : d⁄dX A (exp A - 1) = exp A := by
      rw [map_sub, derivative_exp]
      simp
    rw [hde, mul_comm]
    exact exp_mul_derivative_log_subst_exp_sub_one A
  · rw [constantCoeff_X, ← logOf_eq]
    exact constantCoeff_logOf constantCoeff_exp

/-- **形式相互逆（逆方向）**: `exp(log(1+X)) − 1 = X` 相当。`substInvOfIsUnit` の
一意性論法（順方向＋両側恒等式）による。 -/
theorem exp_sub_one_subst_log : (exp A - 1).subst (log A) = X := by
  have hE : HasSubst (exp A - 1) := HasSubst.exp_sub_one
  have hE0 : constantCoeff (exp A - 1) = 0 := by
    rw [map_sub, constantCoeff_exp]
    simp
  have hE1 : IsUnit ((exp A - 1).coeff 1) := by
    have : (exp A - 1).coeff 1 = 1 := by
      rw [map_sub, coeff_exp]
      simp [Nat.factorial]
    rw [this]
    exact isUnit_one
  have hInv : HasSubst ((exp A - 1).substInvOfIsUnit hE1) :=
    HasSubst.substInvOfIsUnit _ _
  have hright : (exp A - 1).subst ((exp A - 1).substInvOfIsUnit hE1) = X :=
    subst_substInvOfIsUnit_right _ hE0 hE1
  have hlog_eq : log A = (exp A - 1).substInvOfIsUnit hE1 := by
    have h := subst_comp_subst_apply hE hInv (log A)
    rw [log_subst_exp_sub_one, hright, X_subst, subst_X hInv] at h
    exact h.symm
  rw [hlog_eq]
  exact hright

/-- 逆方向の `exp` そのものの形: `(exp A).subst (log A) = 1 + X`。 -/
theorem exp_subst_log : (exp A).subst (log A) = 1 + X := by
  have hL : HasSubst (log A) := HasSubst.log
  have h := exp_sub_one_subst_log A
  rw [← coe_substAlgHom hL, map_sub, map_one, coe_substAlgHom, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

end


end LocalFieldBasics
