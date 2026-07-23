import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.CompletelyRegular
import Otriangle.LFB.Analysis.FormalExpLog

/-!
# 汎用非アルキメデス exp/log ライブラリ

任意の `NormedField` 上で `kLog` と `kExp` を定義し、完備 ultrametric 体かつ
ℚ_p-Banach 代数上で収束、相互逆、準同型性、縮小性を示す汎用ライブラリ。
形式相互逆には `FormalExpLog.lean` の体に依存しない恒等式を使用する。
有限拡大や spectral norm に依存せず、mathlib 上流化の候補となる部分を収録する。

## 前提束と設計

- kit は abstract `K`: `[NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]`（NontriviallyNormedField は expSeries/radius 語彙の要求）。
- **p は explicit 引数**: K からは ℚ_p が推論できない（`NormedAlgebra ℚ_[p] K` の p は
  metavariable のまま解決不能）ため、p 依存の全定理は p を第一引数に取る。
- **全 statement は整数冪条件** `‖x‖^(p-1) * p ≤ 1`（closed）/ `< 1`（strict）で表現
  （rpow 完全回避・技法バンク #7 の一般化）。strict 条件は付値語彙で
  `n > e/(p−1)`（教科書の exp 同型域）と正確に対応する。
- norm 計算は natCast 転送 `‖(n : K)‖ = ‖(n : ℚ_[p])‖` で ℚ_p 側の付値計算に帰着。
- log 項 bound の新規 content: ℕ-Bernoulli `1 + (p−1)·v ≤ p^v` で
  `(p−1)·v_p(n) ≤ n−1` を出す（ℚ_p 版の粗評価 `‖n⁻¹‖ ≤ n` は一般 K の収束域では閉じない）。

## 主結果

- `le_expSeries_radius_of_ultra` / `mem_eball_expSeries_radius_of_ultra`: 収束域。
- `kLog` / `kLog_summable` / `kLog_hasSum` / `kLog_one`: log。
- `kExp` / `kExp_eq_exp`: 位相引数を持たない exp（tsum 直定義・ambient 位相と非接触）。
- `kLog_kExp` / `kExp_kLog`: **相互逆**（strict 整数冪条件）。
- `kExp_add` / `kLog_mul`: 準同型性。
- `norm_kLog_le` / `norm_kExp_sub_one_le`: **縮小性**（public・「3 度目問題」の恒久解）。
-/

namespace LocalFieldBasics

open Filter NormedSpace
open scoped NNReal ENNReal Topology Nat

noncomputable section

/-! ## log の定義（p 非依存・任意の NormedField） -/

section KLogDef

variable {K : Type*} [NormedField K]

/-- K 上の p-adic logarithm（定義域 `‖x − 1‖ < 1`・それ以外は tsum 規約で junk）。
係数は標準の log 級数（級数自体は p に依存しない）。 -/
def kLog (x : K) : K :=
  ∑' n : ℕ, (-1) ^ (n + 1) * ((n : K))⁻¹ * (x - 1) ^ n

/-- K 上の p-adic exponential（tsum 直定義）。`NormedSpace.exp` と収束域で一致する
（`kExp_eq_exp`）が、**位相引数を持たない plain 関数**なので ambient 位相
（有限拡大 k の付値位相）と衝突しない（罠 #1 の構造的回避・CP3-4b の要請）。 -/
def kExp (x : K) : K :=
  ∑' n : ℕ, ((n ! : K))⁻¹ * x ^ n

/-- `kExp` はゼロを単位元へ送る。 -/
@[simp]
theorem kExp_zero : kExp (0 : K) = 1 := by
  rw [kExp, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [Nat.factorial]

/-- `kLog` は単位元をゼロへ送る。 -/
@[simp]
theorem kLog_one : kLog (1 : K) = 0 := by
  rw [kLog]
  convert tsum_zero with n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [zero_pow hn.ne']

end KLogDef

/-! ## 数値部品（整数冪・ℚ_p 帰着） -/

section Numeric

variable (p : ℕ) [hp : Fact p.Prime]
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

/-- natCast norm の ℚ_p 転送。 -/
private lemma norm_natCast_transfer (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
  rw [show (n : K) = algebraMap ℚ_[p] K (n : ℚ_[p]) by rw [map_natCast], norm_algebraMap']

/-- 核補題（(p−1) 乗トリック）: `(p−1)·v ≤ m` なら `p^v · c^m ≤ 1`（`c^(p-1)·p ≤ 1`）。 -/
private lemma pow_padic_mul_pow_le_one {v m : ℕ} (hvm : (p - 1) * v ≤ m) {c : ℝ}
    (hc0 : 0 ≤ c) (hcp : c ^ (p - 1) * p ≤ 1) : (p : ℝ) ^ v * c ^ m ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have key : ((p : ℝ) ^ v * c ^ m) ^ (p - 1) ≤ 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v (p - 1)]
    calc (p : ℝ) ^ ((p - 1) * v) * c ^ (m * (p - 1))
        ≤ (p : ℝ) ^ m * c ^ (m * (p - 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le hvm) (by positivity)
      _ = ((p : ℝ) * c ^ (p - 1)) ^ m := by rw [mul_pow, ← pow_mul, mul_comm (p - 1) m]
      _ ≤ 1 ^ m := pow_le_pow_left₀ (by positivity) (by rwa [mul_comm]) m
      _ = 1 := one_pow m
  have hbase : (0 : ℝ) ≤ (p : ℝ) ^ v * c ^ m := by positivity
  exact (pow_le_one_iff_of_nonneg hbase (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mp key

/-- 整数冪条件からの `c < 1`（consumer 向け public）。 -/
theorem lt_one_of_cond {c : ℝ} (_hc0 : 0 ≤ c) (hcp : c ^ (p - 1) * p ≤ 1) : c < 1 := by
  by_contra hge
  push Not at hge
  have h1 : (1 : ℝ) ≤ c ^ (p - 1) := one_le_pow₀ hge
  have h2 : (p : ℝ) ≤ c ^ (p - 1) * p := by
    calc (p : ℝ) = 1 * p := (one_mul _).symm
      _ ≤ c ^ (p - 1) * p := by gcongr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  linarith

/-- Legendre 帰結: `(p−1)·v_p(n!) ≤ n − 1`（n ≥ 1）。 -/
private lemma legendre_factorial {n : ℕ} (hn : 1 ≤ n) :
    (p - 1) * padicValNat p (n !) ≤ n - 1 :=
  Nat.le_sub_one_of_lt
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.one_le_iff_ne_zero.mp hn))

/-- ℕ-Bernoulli 帰結: `(p−1)·v_p(n) ≤ n − 1`（n ≥ 1）。log 項 bound の鍵。 -/
private lemma bernoulli_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n ≤ n - 1 := by
  set v := padicValNat p n with hv
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  have hle : p ^ v ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)) hdvd
  have hbern : 1 + (p - 1) * v ≤ p ^ v := by
    clear hle hdvd hv
    induction v with
    | zero => simp
    | succ w ih =>
        have hpw : 1 ≤ p ^ w := Nat.one_le_pow _ _ hp.out.pos
        have hstep : (p - 1) ≤ (p - 1) * p ^ w := Nat.le_mul_of_pos_right _ hpw
        have hpq : 1 + (p - 1) = p := by
          have := hp.out.two_le
          omega
        have hpow : p ^ w + (p - 1) * p ^ w = p ^ (w + 1) := by
          calc p ^ w + (p - 1) * p ^ w = (1 + (p - 1)) * p ^ w := by ring
            _ = p * p ^ w := by rw [hpq]
            _ = p ^ (w + 1) := by rw [pow_succ, Nat.mul_comm]
        have hexp : (p - 1) * (w + 1) = (p - 1) * w + (p - 1) := by ring
        omega
  omega

/-- ℚ_p 側の付値 norm 公式（転送用・n ≠ 0）。 -/
private lemma norm_natCast_padic_eq {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = ((p : ℝ) ^ (padicValNat p n : ℤ))⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast,
    ← zpow_neg]

/-- log 項 bound（K 版・整数冪条件）: `‖(n : K)⁻¹‖ · c^n ≤ c`（n ≥ 1・`c^(p-1)·p ≤ 1`）。 -/
private lemma norm_log_term_le_K {c : ℝ} (hc0 : 0 ≤ c) (hcp : c ^ (p - 1) * p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖((n : K))⁻¹‖ * c ^ n ≤ c := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have h1 : ‖((n : K))⁻¹‖ = (p : ℝ) ^ (padicValNat p n : ℤ) := by
    rw [norm_inv, norm_natCast_transfer p, norm_natCast_padic_eq p hn0, inv_inv]
  have h2 : c ^ n = c ^ (n - 1) * c := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h1, h2, zpow_natCast, ← mul_assoc]
  calc (p : ℝ) ^ padicValNat p n * c ^ (n - 1) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right
          (pow_padic_mul_pow_le_one p (bernoulli_padicValNat p hn) hc0 hcp) hc0
    _ = c := one_mul c

/-- exp 項 bound（K 版・整数冪条件）: `‖(n! : K)‖⁻¹ · c^n ≤ c`（n ≥ 1・`c^(p-1)·p ≤ 1`）。 -/
private lemma norm_exp_term_le_K {c : ℝ} (hc0 : 0 ≤ c) (hcp : c ^ (p - 1) * p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖((n ! : K))‖⁻¹ * c ^ n ≤ c := by
  have h1 : ‖((n ! : K))‖⁻¹ = (p : ℝ) ^ (padicValNat p (n !) : ℤ) := by
    rw [norm_natCast_transfer p, norm_natCast_padic_eq p (Nat.factorial_ne_zero n), inv_inv]
  have h2 : c ^ n = c ^ (n - 1) * c := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h1, h2, zpow_natCast, ← mul_assoc]
  calc (p : ℝ) ^ padicValNat p (n !) * c ^ (n - 1) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right
          (pow_padic_mul_pow_le_one p (legendre_factorial p hn) hc0 hcp) hc0
    _ = c := one_mul c

include p hp in
/-- log 係数の粗評価（summability 用・十分）: `‖(n : K)⁻¹‖ ≤ n`。 -/
private lemma norm_natCast_inv_le_K {n : ℕ} (hn : n ≠ 0) :
    ‖((n : K))⁻¹‖ ≤ n := by
  rw [norm_inv, norm_natCast_transfer p, norm_natCast_padic_eq p hn, inv_inv]
  calc ((p : ℝ) ^ (padicValNat p n : ℤ)) = ((p ^ padicValNat p n : ℕ) : ℝ) := by
        push_cast
        norm_cast
    _ ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

end Numeric

/-! ## 収束域（radius 下界・K 版）と log の収束 -/

section Radius

variable (p : ℕ) [hp : Fact p.Prime]
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

/-- **expSeries の収束半径下界**（K 版・整数冪条件）。 -/
theorem le_expSeries_radius_of_ultra (r : ℝ≥0) (hr : (r : ℝ) ^ (p - 1) * p ≤ 1) :
    (r : ℝ≥0∞) ≤ (expSeries K K).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  have hnorm : ‖expSeries K K n‖ ≤ ‖((n ! : K))‖⁻¹ := by
    rw [expSeries]
    refine (norm_smul _ _).le.trans ?_
    have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin K n K‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero, norm_one]
      · exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hn
    calc ‖((n !⁻¹ : K))‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin K n K‖
        ≤ ‖((n !⁻¹ : K))‖ * 1 := by gcongr
      _ = ‖((n ! : K))‖⁻¹ := by rw [mul_one, norm_inv]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans (mul_le_mul_of_nonneg_right hnorm (by positivity)) ?_
    simp [Nat.factorial]
  refine le_trans (mul_le_mul_of_nonneg_right hnorm (by positivity)) ?_
  calc ‖((n ! : K))‖⁻¹ * (r : ℝ) ^ n ≤ (r : ℝ) := norm_exp_term_le_K p r.2 hr hn
    _ ≤ 1 := (lt_one_of_cond p r.2 hr).le

/-- **収束域 membership**（K 版・strict 整数冪条件）。 -/
theorem mem_eball_expSeries_radius_of_ultra {x : K} (hx : ‖x‖ ^ (p - 1) * p < 1) :
    x ∈ Metric.eball (0 : K) (expSeries K K).radius := by
  have hcont : ContinuousAt (fun s : ℝ => s ^ (p - 1) * p) ‖x‖ := by fun_prop
  have hev : ∀ᶠ s : ℝ in 𝓝 ‖x‖, s ^ (p - 1) * p < 1 :=
    Filter.Tendsto.eventually_lt_const hx hcont
  have hev' : ∀ᶠ s : ℝ in 𝓝[>] ‖x‖, s ^ (p - 1) * p < 1 :=
    hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr1, hr2⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hr0 : 0 ≤ r := (norm_nonneg x).trans hr2.le
  set r' : ℝ≥0 := ⟨r, hr0⟩ with hr'
  rw [Metric.mem_eball, edist_zero_right]
  calc ‖x‖ₑ = ((‖x‖₊ : ℝ≥0) : ℝ≥0∞) := rfl
    _ < (r' : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        exact_mod_cast hr2
    _ ≤ (expSeries K K).radius := le_expSeries_radius_of_ultra p r' hr1.le

variable [CompleteSpace K]

include p hp in
/-- `‖y‖ < 1` なら `kLog` を定義する冪級数は summable である。 -/
theorem kLog_summable {y : K} (hy : ‖y‖ < 1) :
    Summable (fun n : ℕ => (-1) ^ (n + 1) * ((n : K))⁻¹ * y ^ n) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) * ‖y‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)])
  refine Summable.of_norm_bounded_eventually hbase ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_inv_le_K p hn) (by positivity)

include p hp in
/-- `‖x - 1‖ < 1` なら対数級数は `kLog x` に収束する。 -/
theorem kLog_hasSum {x : K} (hx : ‖x - 1‖ < 1) :
    HasSum (fun n : ℕ => (-1) ^ (n + 1) * ((n : K))⁻¹ * (x - 1) ^ n) (kLog x) :=
  (kLog_summable p hx).hasSum

end Radius

/-! ## 評価転送核（K 版）

nonarchimedean 完備性のみ使用（p 非依存）。 -/

section Transfer

open PowerSeries

variable {K : Type*} [NormedField K]

/-- 級数 F の点 x での評価（本ファイル内部用）。 -/
private def sevalK (F : K⟦X⟧) (x : K) : K :=
  ∑' n : ℕ, coeff n F * x ^ n

private lemma coeff_pow_eq_zero_of_lt {G : K⟦X⟧} (hG0 : constantCoeff G = 0)
    {m n : ℕ} (h : n < m) : coeff n (G ^ m) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hG0) m) n h

section Complete

variable [CompleteSpace K]

private theorem sevalK_mul {F G : K⟦X⟧} {x : K}
    (hF : Summable fun n => ‖coeff n F * x ^ n‖)
    (hG : Summable fun n => ‖coeff n G * x ^ n‖) :
    sevalK (F * G) x = sevalK F x * sevalK G x := by
  rw [sevalK, sevalK, sevalK,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hn : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← hn, pow_add]
  ring

end Complete

private theorem summable_coeff_mul {F G : K⟦X⟧} {x : K}
    (hF : Summable fun n => ‖coeff n F * x ^ n‖)
    (hG : Summable fun n => ‖coeff n G * x ^ n‖) :
    Summable fun n => ‖coeff n (F * G) * x ^ n‖ := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG
  refine h.congr fun n => ?_
  congr 1
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hn : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← hn, pow_add]
  ring

private theorem summable_coeff_pow {G : K⟦X⟧} {x : K}
    (hG : Summable fun n => ‖coeff n G * x ^ n‖) (m : ℕ) :
    Summable fun n => ‖coeff n (G ^ m) * x ^ n‖ := by
  induction m with
  | zero =>
      rw [pow_zero]
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [coeff_one, hn0]
  | succ m ih =>
      rw [pow_succ]
      exact summable_coeff_mul ih hG

section Complete

variable [CompleteSpace K]

private theorem sevalK_pow {G : K⟦X⟧} {x : K}
    (hG : Summable fun n => ‖coeff n G * x ^ n‖) (m : ℕ) :
    sevalK (G ^ m) x = (sevalK G x) ^ m := by
  induction m with
  | zero =>
      rw [pow_zero, pow_zero, sevalK, tsum_eq_single 0 (fun n hn => by simp [coeff_one, hn])]
      simp
  | succ m ih =>
      rw [pow_succ, pow_succ, sevalK_mul (summable_coeff_pow hG m) hG, ih]

end Complete

section Ultrametric

variable [IsUltrametricDist K]

private theorem norm_coeff_pow_mul_le {G : K⟦X⟧} {x : K} {T : ℝ}
    (hbdd : ∀ n, ‖coeff n G * x ^ n‖ ≤ T) :
    ∀ m, 1 ≤ m → ∀ n, ‖coeff n (G ^ m) * x ^ n‖ ≤ T ^ m := by
  have hT0 : 0 ≤ T := le_trans (norm_nonneg _) (hbdd 0)
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
      intro _ n
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hbdd n
      have key : coeff n (G ^ (m + 1)) * x ^ n
          = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
              (coeff kl.1 (G ^ m) * x ^ kl.1) * (coeff kl.2 G * x ^ kl.2) := by
        rw [pow_succ, coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl => ?_
        have hn : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
        rw [← hn, pow_add]
        ring
      rw [key, pow_succ]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (pow_nonneg hT0 m) hT0) ?_
      intro kl _
      calc ‖(coeff kl.1 (G ^ m) * x ^ kl.1) * (coeff kl.2 G * x ^ kl.2)‖
          = ‖coeff kl.1 (G ^ m) * x ^ kl.1‖ * ‖coeff kl.2 G * x ^ kl.2‖ := norm_mul _ _
        _ ≤ T ^ m * T :=
            mul_le_mul (ih hm kl.1) (hbdd kl.2) (norm_nonneg _) (pow_nonneg hT0 m)

end Ultrametric

section CompleteUltrametric

variable [CompleteSpace K] [IsUltrametricDist K]

/-- **評価転送核**（K 版）: 形式合成 `F.subst G` の評価は評価の合成に一致する。 -/
private theorem sevalK_subst {F G : K⟦X⟧} {x : K} {T : ℝ}
    (hG0 : constantCoeff G = 0)
    (hGx : Summable fun n => ‖coeff n G * x ^ n‖)
    (hbdd : ∀ n, ‖coeff n G * x ^ n‖ ≤ T)
    (hF : Tendsto (fun m => ‖coeff m F‖ * T ^ m) cofinite (𝓝 0)) :
    sevalK (F.subst G) x = sevalK F (sevalK G x) := by
  classical
  have hT0 : 0 ≤ T := le_trans (norm_nonneg _) (hbdd 0)
  have hrow_sum : ∀ m, Summable fun n => coeff m F * (coeff n (G ^ m) * x ^ n) := fun m =>
    ((summable_coeff_pow hGx m).of_norm).mul_left _
  have hrow : ∀ m, ∑' n, coeff m F * (coeff n (G ^ m) * x ^ n)
      = coeff m F * (sevalK G x) ^ m := by
    intro m
    rw [tsum_mul_left, ← sevalK, sevalK_pow hGx m]
  have hcol : ∀ n, ∑' m, coeff m F * (coeff n (G ^ m) * x ^ n)
      = coeff n (F.subst G) * x ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun m hm => by
      have hlt : n < m := by
        simpa [Nat.lt_succ_iff, not_le] using (Finset.mem_range.not.mp hm)
      simp [coeff_pow_eq_zero_of_lt hG0 hlt])]
    have hcoeff : coeff n (F.subst G)
        = ∑ m ∈ Finset.range (n + 1), coeff m F • coeff n (G ^ m) := by
      rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG0)]
      refine finsum_eq_finsetSum_of_support_subset _ fun m hm => ?_
      rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      by_contra hle
      exact hm (by simp [coeff_pow_eq_zero_of_lt hG0 (not_le.mp hle)])
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_eq_mul]
    ring
  have hu_sum : Summable
      (Function.uncurry fun m n => coeff m F * (coeff n (G ^ m) * x ^ n)) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    have hsub : {mn : ℕ × ℕ |
          ¬ dist (Function.uncurry (fun m n => coeff m F * (coeff n (G ^ m) * x ^ n)) mn) 0 < ε}
        ⊆ ⋃ m ∈ {m | ε ≤ ‖coeff m F‖ * T ^ m} ∪ {0},
            Prod.mk m '' {n | ε ≤ ‖coeff m F * (coeff n (G ^ m) * x ^ n)‖} := by
      rintro ⟨m, n⟩ hmn
      rw [Set.mem_setOf_eq, Function.uncurry_apply_pair, dist_zero_right, not_lt] at hmn
      have hm_mem : m ∈ {m | ε ≤ ‖coeff m F‖ * T ^ m} ∪ {0} := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact Or.inr rfl
        · left
          rw [Set.mem_setOf_eq]
          calc ε ≤ ‖coeff m F * (coeff n (G ^ m) * x ^ n)‖ := hmn
            _ ≤ ‖coeff m F‖ * T ^ m := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (norm_coeff_pow_mul_le hbdd m hm n) (norm_nonneg _)
      exact Set.mem_biUnion hm_mem ⟨n, hmn, rfl⟩
    refine Set.Finite.subset (Set.Finite.biUnion ?_ ?_) hsub
    · refine Set.Finite.union ?_ (Set.finite_singleton 0)
      have htends := hF
      rw [Metric.tendsto_nhds] at htends
      have hev := htends ε hε
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun m hm => ?_
      rw [Set.mem_setOf_eq, dist_zero_right, not_lt, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hT0 m))]
      exact hm
    · intro m _
      refine Set.Finite.image _ ?_
      have htends := (hrow_sum m).tendsto_cofinite_zero
      rw [Metric.tendsto_nhds] at htends
      have hev := htends ε hε
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun n hn => ?_
      rw [Set.mem_setOf_eq, dist_zero_right, not_lt]
      exact hn
  calc sevalK (F.subst G) x = ∑' n, coeff n (F.subst G) * x ^ n := rfl
    _ = ∑' n, ∑' m, coeff m F * (coeff n (G ^ m) * x ^ n) :=
        tsum_congr fun n => (hcol n).symm
    _ = ∑' m, ∑' n, coeff m F * (coeff n (G ^ m) * x ^ n) := hu_sum.tsum_comm
    _ = ∑' m, coeff m F * (sevalK G x) ^ m := tsum_congr fun m => hrow m
    _ = sevalK F (sevalK G x) := rfl

end CompleteUltrametric

end Transfer

/-! ## 相互逆・準同型性・縮小性（K 版） -/

section MutualInverse

open PowerSeries

variable (p : ℕ)
variable {K : Type*} [NontriviallyNormedField K]

section Padic
variable [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
include p hp in
/-- `CharZero K` の導出（`algebraMap ℚ_p K` の単射性から）。利用側 `haveI`。 -/
private lemma charZero_K : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
end Padic

section WithCharZero

variable [CharZero K]

/-! ### PowerSeries と exp / kLog の接続 -/

private theorem sevalK_powerSeriesExp (x : K) :
    sevalK (PowerSeries.exp K) x = NormedSpace.exp x := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := K)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul]
  congr 1
  rw [one_div, map_inv₀, map_natCast]

private theorem sevalK_powerSeriesLog (y : K) :
    sevalK (PowerSeries.log K) y = kLog (1 + y) := by
  rw [kLog, add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_log]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg hn.ne', div_eq_mul_inv, map_mul, map_inv₀, map_natCast, map_pow]
    simp

/-- `kExp` と `NormedSpace.exp` の一致（abstract K・位相は NormedField 経由で一意）。 -/
theorem kExp_eq_exp (x : K) : kExp x = NormedSpace.exp x := by
  rw [kExp, NormedSpace.exp_eq_tsum (𝕂 := K)]
  exact tsum_congr fun n => by rw [smul_eq_mul]

/-! ### 転送核適用の条件出し -/

section Padic
variable [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

private lemma norm_coeff_expSubOne_mul_le {x : K} (hx : ‖x‖ ^ (p - 1) * p ≤ 1) (n : ℕ) :
    ‖coeff n (PowerSeries.exp K - 1) * x ^ n‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show (PowerSeries.coeff 0) (PowerSeries.exp K - 1) = 0 by
      simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]]
  · rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, if_neg hn.ne', sub_zero,
      one_div, map_inv₀, map_natCast, norm_mul, norm_pow, norm_inv]
    exact norm_exp_term_le_K p (norm_nonneg x) hx hn

private lemma norm_coeff_log_mul_le {y : K} (hy : ‖y‖ ^ (p - 1) * p ≤ 1) (n : ℕ) :
    ‖coeff n (PowerSeries.log K) * y ^ n‖ ≤ ‖y‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [PowerSeries.coeff_log, if_neg hn.ne', div_eq_mul_inv, map_mul, map_inv₀, map_natCast,
      norm_mul, norm_mul, norm_pow, map_pow, norm_pow]
    have h1 : ‖(algebraMap ℚ K) (-1)‖ = 1 := by
      rw [map_neg, map_one, norm_neg, norm_one]
    rw [h1, one_pow, one_mul]
    exact norm_log_term_le_K p (norm_nonneg y) hy hn

include p hp in
private lemma summable_norm_coeff_log {y : K} (hy : ‖y‖ < 1) :
    Summable fun n => ‖coeff n (PowerSeries.log K) * y ^ n‖ := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) * ‖y‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)])
  refine Summable.of_norm_bounded_eventually hbase ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  rw [norm_norm, PowerSeries.coeff_log, if_neg hn, div_eq_mul_inv, map_mul, map_inv₀,
    map_natCast, norm_mul, norm_mul, norm_pow]
  have h1 : ‖(algebraMap ℚ K) ((-1 : ℚ) ^ (n + 1))‖ = 1 := by
    rw [map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow]
  rw [h1, one_mul]
  exact mul_le_mul_of_nonneg_right (norm_natCast_inv_le_K p hn) (by positivity)

end Padic

private lemma summable_norm_coeff_expSubOne {x : K}
    (hball : x ∈ Metric.eball (0 : K) (expSeries K K).radius) :
    Summable fun n => ‖coeff n (PowerSeries.exp K - 1) * x ^ n‖ := by
  have hsum := NormedSpace.norm_expSeries_summable_of_mem_ball' x hball
  refine hsum.of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  rw [norm_norm, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, if_neg hn, sub_zero,
    one_div, map_inv₀, map_natCast, smul_eq_mul]

/-! ### 相互逆本体（内部・CharZero 前提） -/

section Strong
variable [hp : Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

private theorem kLog_exp_aux {x : K} (hx : ‖x‖ ^ (p - 1) * p < 1) :
    kLog (NormedSpace.exp x) = x := by
  have hball := mem_eball_expSeries_radius_of_ultra p hx
  have hy1 : ‖x‖ < 1 := lt_one_of_cond p (norm_nonneg x) hx.le
  have hG0 : constantCoeff (PowerSeries.exp K - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp]
    simp
  have hFlog : Tendsto (fun m => ‖coeff m (PowerSeries.log K)‖ * ‖x‖ ^ m)
      cofinite (𝓝 0) := by
    refine (summable_norm_coeff_log p hy1).tendsto_cofinite_zero.congr fun m => ?_
    rw [norm_mul, norm_pow]
  have key := sevalK_subst (F := PowerSeries.log K) (G := PowerSeries.exp K - 1)
    (x := x) (T := ‖x‖) hG0 (summable_norm_coeff_expSubOne hball)
    (norm_coeff_expSubOne_mul_le p hx.le) hFlog
  rw [LocalFieldBasics.log_subst_exp_sub_one] at key
  have hX : sevalK (X : K⟦X⟧) x = x := by
    rw [sevalK, tsum_eq_single 1 (fun n hn => by
      rw [PowerSeries.coeff_X, if_neg hn]
      simp)]
    rw [PowerSeries.coeff_X, if_pos rfl, one_mul, pow_one]
  rw [hX] at key
  have hone : Summable fun n => coeff n (1 : K⟦X⟧) * x ^ n :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [PowerSeries.coeff_one, hn0])
  have hsub : sevalK (PowerSeries.exp K - 1) x = NormedSpace.exp x - 1 := by
    rw [sevalK]
    calc ∑' n, coeff n (PowerSeries.exp K - 1) * x ^ n
        = ∑' n, (coeff n (PowerSeries.exp K) * x ^ n - coeff n (1 : K⟦X⟧) * x ^ n) := by
          refine tsum_congr fun n => ?_
          rw [map_sub, sub_mul]
      _ = (∑' n, coeff n (PowerSeries.exp K) * x ^ n)
            - ∑' n, coeff n (1 : K⟦X⟧) * x ^ n := by
          refine Summable.tsum_sub ?_ hone
          have hdiff := (summable_norm_coeff_expSubOne hball).of_norm
          refine (hdiff.add hone).congr fun n => ?_
          rw [map_sub, sub_mul, sub_add_cancel]
      _ = NormedSpace.exp x - 1 := by
          rw [← sevalK_powerSeriesExp x]
          congr 1
          rw [tsum_eq_single 0 (fun n hn => by simp [PowerSeries.coeff_one, hn])]
          simp
  rw [hsub, sevalK_powerSeriesLog, add_sub_cancel] at key
  exact key.symm

private theorem exp_kLog_aux {z : K} (hz : ‖z - 1‖ ^ (p - 1) * p < 1) :
    NormedSpace.exp (kLog z) = z := by
  have hball := mem_eball_expSeries_radius_of_ultra p hz
  have hz1 : ‖z - 1‖ < 1 := lt_one_of_cond p (norm_nonneg _) hz.le
  have hFexp : Tendsto (fun m => ‖coeff m (PowerSeries.exp K)‖ * ‖z - 1‖ ^ m)
      cofinite (𝓝 0) := by
    refine (NormedSpace.norm_expSeries_summable_of_mem_ball' (z - 1)
      hball).tendsto_cofinite_zero.congr fun m => ?_
    rw [smul_eq_mul, norm_mul, norm_pow, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  have key := sevalK_subst (F := PowerSeries.exp K) (G := PowerSeries.log K)
    (x := z - 1) (T := ‖z - 1‖) constantCoeff_log
    (summable_norm_coeff_log p hz1) (norm_coeff_log_mul_le p hz.le) hFexp
  rw [LocalFieldBasics.exp_subst_log] at key
  have h1X : sevalK ((1 : K⟦X⟧) + X) (z - 1) = z := by
    rw [sevalK, tsum_eq_sum (s := {0, 1}) (fun n hn => by
      have h0 : n ≠ 0 := fun h => hn (by simp [h])
      have h1 : n ≠ 1 := fun h => hn (by simp [h])
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg h0, if_neg h1]
      simp)]
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_one, PowerSeries.coeff_X]
    norm_num
  rw [h1X] at key
  rw [sevalK_powerSeriesLog, sevalK_powerSeriesExp, add_sub_cancel] at key
  exact key.symm

end Strong
end WithCharZero

/-! ### 相互逆・準同型性・縮小性（public・p explicit） -/

section Strong
variable [hp : Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

/-- **log∘exp = id**（K 版・strict 整数冪条件・`kExp` 語彙）。 -/
theorem kLog_kExp {x : K} (hx : ‖x‖ ^ (p - 1) * p < 1) :
    kLog (kExp x) = x := by
  haveI := charZero_K p (K := K)
  rw [kExp_eq_exp]
  exact kLog_exp_aux p hx

/-- **exp∘log = id**（K 版・strict 整数冪条件・`kExp` 語彙）。 -/
theorem kExp_kLog {z : K} (hz : ‖z - 1‖ ^ (p - 1) * p < 1) :
    kExp (kLog z) = z := by
  haveI := charZero_K p (K := K)
  rw [kExp_eq_exp]
  exact exp_kLog_aux p hz

/-- **log の縮小性**（K 版・closed 整数冪条件）: `‖kLog z‖ ≤ ‖z − 1‖`。 -/
theorem norm_kLog_le {z : K} (hz : ‖z - 1‖ ^ (p - 1) * p ≤ 1) :
    ‖kLog z‖ ≤ ‖z - 1‖ := by
  have hz1 : ‖z - 1‖ < 1 := lt_one_of_cond p (norm_nonneg _) hz
  have hs := (kLog_hasSum p hz1).tendsto_sum_nat
  refine le_of_tendsto' hs.norm fun N => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact norm_log_term_le_K p (norm_nonneg _) hz hn

set_option maxHeartbeats 400000 in
/-- **exp の縮小性**（K 版・strict 整数冪条件）: `‖exp x − 1‖ ≤ ‖x‖`。
「3 度目問題」の恒久解（generic 版・public）。
（注: 本宣言のみ maxHeartbeats 400000。単体部品は全て既定内で elaborate することを
scratch で確認済み＝発散でなく組み立ての重さ。） -/
theorem norm_kExp_sub_one_le {x : K} (hx : ‖x‖ ^ (p - 1) * p < 1) :
    ‖kExp x - 1‖ ≤ ‖x‖ := by
  haveI := charZero_K p (K := K)
  rw [kExp_eq_exp]
  have hball := mem_eball_expSeries_radius_of_ultra p hx
  have hsum : Summable fun n : ℕ => ((n ! : K))⁻¹ * x ^ n := by
    refine (NormedSpace.norm_expSeries_summable_of_mem_ball' x hball).of_norm.congr fun n => ?_
    rw [smul_eq_mul]
  have hexp : NormedSpace.exp x = ∑' n : ℕ, ((n ! : K))⁻¹ * x ^ n := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := K)]
    exact tsum_congr fun n => by rw [smul_eq_mul]
  have hzero : NormedSpace.exp x - 1 = ∑' n : ℕ, (((n + 1)! : K))⁻¹ * x ^ (n + 1) := by
    rw [hexp, hsum.tsum_eq_zero_add,
      show ((0! : K))⁻¹ * x ^ 0 = 1 by rw [Nat.factorial_zero, pow_zero]; norm_num,
      add_sub_cancel_left]
  rw [hzero]
  have hshift : Summable fun n : ℕ => (((n + 1)! : K))⁻¹ * x ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  refine le_of_tendsto' hshift.hasSum.tendsto_sum_nat.norm fun N => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ => ?_
  rw [norm_mul, norm_pow, norm_inv]
  exact norm_exp_term_le_K p (norm_nonneg x) hx.le (Nat.succ_le_succ (Nat.zero_le n))

end Strong

section CompletePadic
variable [hp : Fact p.Prime] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- **exp の加法性**（K 版・strict 整数冪条件・Mathlib `exp_add_of_mem_ball` の転送）。 -/
theorem kExp_add {x y : K} (hx : ‖x‖ ^ (p - 1) * p < 1) (hy : ‖y‖ ^ (p - 1) * p < 1) :
    kExp (x + y) = kExp x * kExp y := by
  haveI := charZero_K p (K := K)
  rw [kExp_eq_exp, kExp_eq_exp, kExp_eq_exp]
  exact NormedSpace.exp_add_of_mem_ball (mem_eball_expSeries_radius_of_ultra p hx)
    (mem_eball_expSeries_radius_of_ultra p hy)

end CompletePadic

section Ultrametric
variable [IsUltrametricDist K]

/-- ultrametric の積評価: `‖zw − 1‖ ≤ max ‖z−1‖ ‖w−1‖`（w−1 側 ≤ 1 のとき）。 -/
theorem norm_mul_sub_one_le_max {z w : K} (hw : ‖w - 1‖ ≤ 1) :
    ‖z * w - 1‖ ≤ max ‖z - 1‖ ‖w - 1‖ := by
  have hkey : z * w - 1 = (z - 1) * (w - 1) + ((z - 1) + (w - 1)) := by ring
  rw [hkey]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖z - 1‖ * ‖w - 1‖ ≤ ‖z - 1‖ * 1 :=
          mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = ‖z - 1‖ := mul_one _
      _ ≤ max ‖z - 1‖ ‖w - 1‖ := le_max_left _ _
  · exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le_max le_rfl le_rfl)

end Ultrametric

/-- 整数冪条件の単調性（strict 版・consumer 向け public）。 -/
theorem cond_strict_mono {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ^ (p - 1) * p < 1) : a ^ (p - 1) * p < 1 :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hab _) (by positivity)) hb

section StrongHom
variable [hp : Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- **log の準同型性**（K 版・strict 整数冪条件）。相互逆＋加法性からの導出。 -/
theorem kLog_mul {z w : K} (hz : ‖z - 1‖ ^ (p - 1) * p < 1)
    (hw : ‖w - 1‖ ^ (p - 1) * p < 1) :
    kLog (z * w) = kLog z + kLog w := by
  have ha : ‖kLog z‖ ^ (p - 1) * p < 1 :=
    cond_strict_mono p (norm_nonneg _) (norm_kLog_le p hz.le) hz
  have hb : ‖kLog w‖ ^ (p - 1) * p < 1 :=
    cond_strict_mono p (norm_nonneg _) (norm_kLog_le p hw.le) hw
  have hab : ‖kLog z + kLog w‖ ^ (p - 1) * p < 1 := by
    rcases le_total ‖kLog z‖ ‖kLog w‖ with h | h
    · exact cond_strict_mono p (norm_nonneg _)
        (le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h le_rfl)) hb
    · exact cond_strict_mono p (norm_nonneg _)
        (le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le le_rfl h)) ha
  calc kLog (z * w)
      = kLog (kExp (kLog z) * kExp (kLog w)) := by
        rw [kExp_kLog p hz, kExp_kLog p hw]
    _ = kLog (kExp (kLog z + kLog w)) := by
        rw [kExp_add p ha hb]
    _ = kLog z + kLog w := kLog_kExp p hab

end StrongHom

end MutualInverse

end

end LocalFieldBasics
