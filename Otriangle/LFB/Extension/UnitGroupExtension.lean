import Otriangle.LFB.Extension.SpectralExpLog
import Otriangle.LFB.LocalField.Units

/-!
# norm-ball 単数群と加法 ball の同型（WP3-3 CP3-4b）

有限拡大 k/ℚ_p の norm-ball 単数部分群 `U_c = {u : 𝒪[k]ˣ | spectralNorm(u−1) ≤ c}` と
加法 ball `B_c = {x : k | spectralNorm(x) ≤ c}`（`𝒪[ℚ_p]`-submodule）の群同型を、
`SpectralExpLog` の exp/log kit で構成する（★ロック承認の CP3-4b）。

## 設計

- statement は全て **unbundled な `spectralNorm ℚ_[p] k`** で表現（letI 装着なしで消費可能・
  ambient 付値位相と非接触）。証明・構成の内部でのみ WP4-1/CP3-4a の装着 def を letI する。
- `B_c` は最初から `Submodule 𝒪[ℚ_[p]] k`（CP3-4c の lattice 論法・rank 計算の器）。
- `deepUnits_ball_numeric` は極大イデアル冪と素元半径の ball を同定し、
  同じ半径の収束条件を絶対分岐指数の整数不等式に書き直す。
- membership 橋 `mem_principalUnits_iff_spectralNorm_lt` は WP3-2 の 6 行 rw 連鎖
  ＋ WP4-1 spectral Compatible 橋の k 版（recon probe 済み）。
- 主同型 `normBallUnitsEquivBall : U_c ≃* Multiplicative B_c`（strict 整数冪条件
  `c^(p-1)·p < 1`）。WP3-2 builder の改変（スケール除算なし・target 加法 ball）。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing NormedSpace
open scoped NNReal Topology Nat

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

section Spectral

variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-! ## 加法 ball `B_c`（𝒪[ℚ_p]-submodule） -/

/-- spectral norm ball `{x : k | spectralNorm(x) ≤ c}` の `𝒪[ℚ_p]`-submodule 構造。 -/
def normBallSubmodule (c : ℝ) (hc0 : 0 ≤ c) : Submodule 𝒪[ℚ_[p]] k where
  carrier := {x : k | spectralNorm ℚ_[p] k x ≤ c}
  add_mem' := fun {a b} ha hb => by
    refine le_trans (isNonarchimedean_spectralNorm a b) (max_le ha hb)
  zero_mem' := by
    rw [Set.mem_setOf_eq, spectralNorm_zero]
    exact hc0
  smul_mem' := fun r x hx => by
    rw [Set.mem_setOf_eq, ← algebraMap_smul ℚ_[p] r x, algebraMap_integer_padic_apply,
      Algebra.smul_def]
    letI := spectralNormedField p k
    have hmul : spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k (r : ℚ_[p]) * x)
        = spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k (r : ℚ_[p])) * spectralNorm ℚ_[p] k x := by
      show ‖algebraMap ℚ_[p] k (r : ℚ_[p]) * x‖ = ‖algebraMap ℚ_[p] k (r : ℚ_[p])‖ * ‖x‖
      exact norm_mul _ _
    rw [hmul, spectralNorm_extends]
    calc ‖(r : ℚ_[p])‖ * spectralNorm ℚ_[p] k x ≤ 1 * spectralNorm ℚ_[p] k x :=
          mul_le_mul_of_nonneg_right (mem_integer_padic_iff_norm_le_one.mp r.2)
            (spectralNorm_nonneg x)
      _ = spectralNorm ℚ_[p] k x := one_mul _
      _ ≤ c := hx

/-- `normBallSubmodule` の membership は spectral norm が半径以下であることそのものである。 -/
@[simp]
theorem mem_normBallSubmodule_iff {c : ℝ} {hc0 : 0 ≤ c} (x : k) :
    x ∈ normBallSubmodule p k c hc0 ↔ spectralNorm ℚ_[p] k x ≤ c := Iff.rfl

/-- A power of the maximal ideal is the spectral-norm ball whose radius is the
corresponding power of the norm of a uniformizer.  For the same radius, the analytic
convergence inequality is equivalent to the integer inequality
`n * (p - 1) > absRamificationIdx k`.

Proved by combining:
- the description of a principal ideal in a valuation ring as a valuation interval;
- `valuation_le_valuation_iff_spectralNorm_le`;
- `uniformizer_spectralNorm_numeric_iff`. -/
theorem deepUnits_ball_numeric [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [ValuativeExtension ℚ_[p] k]
    {π : 𝒪[k]} (hπ : Irreducible π) (n : ℕ) :
    (∀ x : 𝒪[k], x ∈ (maximalIdeal 𝒪[k]) ^ n ↔
      (x : k) ∈ normBallSubmodule p k (spectralNorm ℚ_[p] k (π : k) ^ n)
        (pow_nonneg (spectralNorm_nonneg _) _)) ∧
    ((spectralNorm ℚ_[p] k (π : k) ^ n) ^ (p - 1) * p < 1 ↔
      n * (p - 1) > absRamificationIdx (p := p) k) := by
  constructor
  · intro x
    rw [mem_normBallSubmodule_iff]
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hspan := Valuation.Integers.coe_span_singleton_eq_setOf_le_v_algebraMap
      (Valuation.integer.integers (valuation k)) (π ^ n)
    have hx : x ∈ Ideal.span {π ^ n} ↔
        valuation k (x : k) ≤ valuation k ((π ^ n : 𝒪[k]) : k) := by
      change x ∈ (Ideal.span {π ^ n} : Set 𝒪[k]) ↔ _
      rw [hspan]
      rfl
    rw [hx, valuation_le_valuation_iff_spectralNorm_le p k]
    change spectralNorm ℚ_[p] k (x : k) ≤ spectralNorm ℚ_[p] k ((π : k) ^ n) ↔ _
    have hpow : spectralNorm ℚ_[p] k ((π : k) ^ n) =
        spectralNorm ℚ_[p] k (π : k) ^ n := by
      letI := spectralNormedField p k
      exact norm_pow (π : k) n
    rw [hpow]
  · exact uniformizer_spectralNorm_numeric_iff p k hπ n
end Spectral

section Canonical

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

/-! ## norm-ball 単数部分群 `U_c` -/

private lemma norm_coe_unit_eq_one (u : 𝒪[k]ˣ) :
    spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k) = 1 := by
  have hu1 : spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k) ≤ 1 :=
    (mem_integer_iff_spectralNorm_le_one p k _).mp (u : 𝒪[k]).2
  have hv1 : spectralNorm ℚ_[p] k (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) ≤ 1 :=
    (mem_integer_iff_spectralNorm_le_one p k _).mp ((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]).2
  have hcast : ((u : 𝒪[k]) : k) * (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) = 1 := by
    have h := u.mul_inv
    exact_mod_cast congrArg (fun z : 𝒪[k] => (z : k)) h
  have hprod : spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k)
      * spectralNorm ℚ_[p] k (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) = 1 := by
    letI := spectralNormedField p k
    show ‖((u : 𝒪[k]) : k)‖ * ‖(((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k)‖ = 1
    rw [← norm_mul, hcast, norm_one]
  have hge : 1 ≤ spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k) := by
    by_contra hlt
    push Not at hlt
    have hlt1 : spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k)
        * spectralNorm ℚ_[p] k (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) < 1 := by
      calc spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k)
          * spectralNorm ℚ_[p] k (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k)
          ≤ spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k) * 1 :=
            mul_le_mul_of_nonneg_left hv1 (spectralNorm_nonneg _)
        _ = spectralNorm ℚ_[p] k ((u : 𝒪[k]) : k) := mul_one _
        _ < 1 := hlt
    exact absurd hprod hlt1.ne
  exact le_antisymm hu1 hge

/-- norm-ball 単数部分群 `U_c = {u : 𝒪[k]ˣ | spectralNorm(u−1) ≤ c}`（c < 1）。 -/
def normBallUnits (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) : Subgroup 𝒪[k]ˣ where
  carrier := {u : 𝒪[k]ˣ | spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1) ≤ c}
  one_mem' := by
    rw [Set.mem_setOf_eq]
    rw [show ((((1 : 𝒪[k]ˣ) : 𝒪[k]) : k)) - 1 = 0 by push_cast; ring, spectralNorm_zero]
    exact hc0
  mul_mem' := fun {u v} hu hv => by
    rw [Set.mem_setOf_eq] at hu hv ⊢
    have hkey : ((((u * v : 𝒪[k]ˣ) : 𝒪[k]) : k)) - 1
        = (((u : 𝒪[k]) : k) - 1) * (((v : 𝒪[k]) : k) - 1)
          + ((((u : 𝒪[k]) : k) - 1) + (((v : 𝒪[k]) : k) - 1)) := by push_cast; ring
    rw [hkey]
    have hmul : spectralNorm ℚ_[p] k ((((u : 𝒪[k]) : k) - 1) * (((v : 𝒪[k]) : k) - 1))
        = spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1)
          * spectralNorm ℚ_[p] k (((v : 𝒪[k]) : k) - 1) := by
      letI := spectralNormedField p k
      show ‖(((u : 𝒪[k]) : k) - 1) * (((v : 𝒪[k]) : k) - 1)‖
          = ‖((u : 𝒪[k]) : k) - 1‖ * ‖((v : 𝒪[k]) : k) - 1‖
      exact norm_mul _ _
    refine le_trans (isNonarchimedean_spectralNorm _ _) (max_le ?_ ?_)
    · rw [hmul]
      calc spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1)
          * spectralNorm ℚ_[p] k (((v : 𝒪[k]) : k) - 1)
          ≤ c * 1 := mul_le_mul hu (le_trans hv hc1.le) (spectralNorm_nonneg _) hc0
        _ = c := mul_one c
    · exact le_trans (isNonarchimedean_spectralNorm _ _) (max_le hu hv)
  inv_mem' := fun {u} hu => by
    rw [Set.mem_setOf_eq] at hu ⊢
    letI := spectralNormedField p k
    have hmul : (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) * ((u : 𝒪[k]) : k) = 1 := by
      have h := u.inv_mul
      exact_mod_cast congrArg (fun z : 𝒪[k] => (z : k)) h
    have hkey : (((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) - 1
        = -((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k)) * (((u : 𝒪[k]) : k) - 1) := by
      linear_combination hmul
    calc spectralNorm ℚ_[p] k ((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k) - 1)
        = spectralNorm ℚ_[p] k (-((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k))
            * (((u : 𝒪[k]) : k) - 1)) := by rw [hkey]
      _ = spectralNorm ℚ_[p] k ((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k))
            * spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1) := by
          rw [show spectralNorm ℚ_[p] k (-((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k))
              * (((u : 𝒪[k]) : k) - 1)) = ‖(-((((u⁻¹ : 𝒪[k]ˣ) : 𝒪[k]) : k))
              * (((u : 𝒪[k]) : k) - 1))‖ from rfl, norm_mul, norm_neg]
          rfl
      _ = 1 * spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1) := by
          rw [norm_coe_unit_eq_one p k]
      _ ≤ c := by rw [one_mul]; exact hu

/-- `normBallUnits` の membership は `u - 1` の spectral norm によって特徴付けられる。 -/
@[simp]
theorem mem_normBallUnits_iff {c : ℝ} {hc0 : 0 ≤ c} {hc1 : c < 1} (u : 𝒪[k]ˣ) :
    u ∈ normBallUnits p k c hc0 hc1
      ↔ spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1) ≤ c := Iff.rfl

/-! ## membership 橋（WP1 語彙 `principalUnits` ↔ spectral norm 条件） -/

/-- **membership 橋 k 版**: `u ∈ principalUnits k ↔ spectralNorm(u−1) < 1`。
WP3-2 の rw 連鎖＋WP4-1 spectral Compatible 橋。 -/
theorem mem_principalUnits_iff_spectralNorm_lt (u : 𝒪[k]ˣ) :
    u ∈ principalUnits k ↔ spectralNorm ℚ_[p] k (((u : 𝒪[k]) : k) - 1) < 1 := by
  rw [principalUnits, Subgroup.mem_map_equiv, Subgroup.mem_comap,
    ValuationSubring.mem_principalUnitGroup_iff]
  rw [show (((valuationSubringOf k).unitGroup.subtype
      ((integerUnitsEquivUnitGroup k).symm.symm u) : kˣ) : k)
      = ((u : 𝒪[k]) : k) from rfl]
  rw [show ((valuationSubringOf k).valuation (((u : 𝒪[k]) : k) - 1) < 1)
      ↔ (valuation k (((u : 𝒪[k]) : k) - 1) < 1) from
    (Valuation.isEquiv_iff_val_lt_one.mp
      (Valuation.isEquiv_valuation_valuationSubring (valuation k))).symm]
  rw [← map_one (valuation k), valuation_lt_valuation_iff_spectralNorm_lt p k,
    spectralNorm_one]

/-! ## 主同型 `U_c ≃* Multiplicative B_c` -/

/-- **norm-ball 同型**（CP3-4b 主定理）: strict 整数冪条件 `c^(p-1)·p < 1` の下で、
norm-ball 単数部分群 `U_c` は加法 ball `B_c` の乗法化と群同型。
写像は `u ↦ kLog u`・逆は `x ↦ exp x`（`SpectralExpLog` kit）。 -/
def normBallUnitsEquivBall (c : ℝ) (hc0 : 0 ≤ c) (hcp : c ^ (p - 1) * p < 1) :
    ↥(normBallUnits p k c hc0 (lt_one_of_cond p hc0 hcp.le))
      ≃* Multiplicative ↥(normBallSubmodule p k c hc0) :=
  letI := spectralNormedField p k
  letI := spectralNontriviallyNormedField p k
  haveI := spectralIsUltrametricDist p k
  letI := spectralNormedAlgebra p k
  haveI := spectralCompleteSpace p k
  -- 各点 strict 条件（c 単調性で伝播）
  have hcond : ∀ t : ℝ, 0 ≤ t → t ≤ c → t ^ (p - 1) * p < 1 := fun t h0 hle =>
    cond_strict_mono p h0 hle hcp
  have hunit_norm : ∀ u : ↥(normBallUnits p k c hc0 (lt_one_of_cond p hc0 hcp.le)),
      ‖(((u : 𝒪[k]ˣ) : 𝒪[k]) : k) - 1‖ ≤ c := fun u => u.2
  have hball_norm : ∀ a : ↥(normBallSubmodule p k c hc0), ‖(a : k)‖ ≤ c := fun a => a.2
  -- exp 値の単数化部品
  have hexp_int : ∀ x : k, ‖x‖ ≤ c → kExp x ∈ 𝒪[k] := fun x hx => by
    refine (mem_integer_iff_spectralNorm_le_one p k _).mpr ?_
    show ‖kExp x‖ ≤ 1
    have h1 : ‖kExp x - 1‖ ≤ ‖x‖ :=
      norm_kExp_sub_one_le p (hcond _ (norm_nonneg x) hx)
    calc ‖kExp x‖ = ‖(kExp x - 1) + 1‖ := by ring_nf
      _ ≤ max ‖kExp x - 1‖ ‖(1 : k)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (le_trans (h1.trans hx)
          (lt_one_of_cond p hc0 hcp.le).le) (by rw [norm_one])
  have hexp_mul_neg : ∀ x : k, ‖x‖ ≤ c →
      kExp x * kExp (-x) = 1 := fun x hx => by
    have h1 : ‖x‖ ^ (p - 1) * (p : ℝ) < 1 := hcond _ (norm_nonneg x) hx
    have h2 : ‖-x‖ ^ (p - 1) * (p : ℝ) < 1 := by rwa [norm_neg]
    rw [← kExp_add p h1 h2, add_neg_cancel, kExp_zero]
  { toFun := fun u => Multiplicative.ofAdd
      (⟨kLog (((u : 𝒪[k]ˣ) : 𝒪[k]) : k), by
        rw [mem_normBallSubmodule_iff]
        show ‖kLog (((u : 𝒪[k]ˣ) : 𝒪[k]) : k)‖ ≤ c
        exact le_trans (norm_kLog_le p (hcond _ (norm_nonneg _) (hunit_norm u)).le)
          (hunit_norm u)⟩ : ↥(normBallSubmodule p k c hc0))
    invFun := fun a =>
      let x : k := ((Multiplicative.toAdd a : ↥(normBallSubmodule p k c hc0)) : k)
      have hx : ‖x‖ ≤ c := hball_norm _
      have hxneg : ‖-x‖ ≤ c := by rwa [norm_neg]
      ⟨{ val := ⟨kExp x, hexp_int x hx⟩
         inv := ⟨kExp (-x), hexp_int (-x) hxneg⟩
         val_inv := Subtype.ext (hexp_mul_neg x hx)
         inv_val := Subtype.ext (by
           rw [mul_comm] at *
           exact hexp_mul_neg x hx) },
       by
        rw [mem_normBallUnits_iff]
        show ‖kExp x - 1‖ ≤ c
        exact le_trans (norm_kExp_sub_one_le p (hcond _ (norm_nonneg x) hx)) hx⟩
    left_inv := fun u => by
      refine Subtype.ext (Units.ext (Subtype.ext ?_))
      show kExp (kLog (((u : 𝒪[k]ˣ) : 𝒪[k]) : k)) = (((u : 𝒪[k]ˣ) : 𝒪[k]) : k)
      exact kExp_kLog p (hcond _ (norm_nonneg _) (hunit_norm u))
    right_inv := fun a => by
      refine Multiplicative.toAdd.injective (Subtype.ext ?_)
      show kLog (kExp _) = _
      exact kLog_kExp p (hcond _ (norm_nonneg _) (hball_norm (Multiplicative.toAdd a)))
    map_mul' := fun u v => by
      refine Multiplicative.toAdd.injective (Subtype.ext ?_)
      show kLog ((((u * v : ↥(normBallUnits p k c hc0 _)) : 𝒪[k]ˣ) : 𝒪[k]) : k)
          = kLog (((u : 𝒪[k]ˣ) : 𝒪[k]) : k) + kLog (((v : 𝒪[k]ˣ) : 𝒪[k]) : k)
      rw [show ((((u * v : ↥(normBallUnits p k c hc0 _)) : 𝒪[k]ˣ) : 𝒪[k]) : k)
          = (((u : 𝒪[k]ˣ) : 𝒪[k]) : k) * (((v : 𝒪[k]ˣ) : 𝒪[k]) : k) by push_cast; ring]
      exact kLog_mul p (hcond _ (norm_nonneg _) (hunit_norm u))
        (hcond _ (norm_nonneg _) (hunit_norm v)) }

end Canonical

/-! ## lattice 論法（CP3-4c）: B_c は free 𝒪[ℚ_p]-module of rank d -/

/-- 座標環の同型 `𝒪[ℚ_p] ≃+* ℤ_p`（両方向 rfl・recon P4）。 -/
def integerEquivPadicInt : 𝒪[ℚ_[p]] ≃+* ℤ_[p] where
  toFun x := ⟨(x : ℚ_[p]), mem_integer_padic_iff_norm_le_one.mp x.2⟩
  invFun y := ⟨(y : ℚ_[p]), mem_integer_padic_iff_norm_le_one.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section Algebraic

variable (k : Type*) [Field k] [Algebra ℚ_[p] k]

/-- k への 𝒪[ℚ_p] 作用の torsion-free 性（recon 7 行）。 -/
private lemma noZeroSMulDivisors_integer_k : NoZeroSMulDivisors 𝒪[ℚ_[p]] k := by
  refine ⟨fun {r x} h => ?_⟩
  rw [← algebraMap_smul ℚ_[p] r x, algebraMap_integer_padic_apply, smul_eq_zero] at h
  rcases h with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr h

end Algebraic

section Valuative

variable (k : Type*) [Field k] [ValuativeRel k] [Algebra ℚ_[p] k]
  [ValuativeExtension ℚ_[p] k]

/-- `𝒪[k]` を `𝒪[ℚ_p]`-submodule of k として（WP2 の O 論法の public 化）。 -/
private def integerSubmodule : Submodule 𝒪[ℚ_[p]] k where
  carrier := (𝒪[k] : Set k)
  add_mem' := fun {a b} ha hb => add_mem ha hb
  zero_mem' := zero_mem 𝒪[k]
  smul_mem' := fun r x hx => by
    show (r • x : k) ∈ 𝒪[k]
    rw [← algebraMap_smul ℚ_[p] r x, algebraMap_integer_padic_apply, Algebra.smul_def]
    exact mul_mem ((Valuation.HasExtension.val_map_le_one_iff
      (valuation ℚ_[p]) (valuation k) _).mpr r.2) hx

private lemma mem_integerSubmodule_iff (x : k) :
    x ∈ integerSubmodule p k ↔ x ∈ 𝒪[k] := Iff.rfl

end Valuative

section Canonical

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

private lemma integerSubmodule_fg : (integerSubmodule p k).FG := by
  have hequiv : (integerSubmodule p k) ≃ₗ[𝒪[ℚ_[p]]] 𝒪[k] :=
    { toFun := fun x => ⟨x.1, (mem_integerSubmodule_iff p k _).mp x.2⟩
      invFun := fun x => ⟨x.1, (mem_integerSubmodule_iff p k _).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext <| by
        set y : 𝒪[k] := ⟨x.1, (mem_integerSubmodule_iff p k _).mp x.2⟩ with hy
        calc ((r • x : integerSubmodule p k) : k) = r • (x : k) := rfl
          _ = algebraMap 𝒪[ℚ_[p]] ℚ_[p] r • (x : k) := (algebraMap_smul ℚ_[p] r _).symm
          _ = (r : ℚ_[p]) • (y : k) := rfl
          _ = ((r • y : 𝒪[k]) : k) := (Valuation.HasExtension.val_smul r y).symm }
  haveI : Module.Finite 𝒪[ℚ_[p]] ↥(integerSubmodule p k) :=
    Module.Finite.equiv hequiv.symm
  exact Module.Finite.iff_fg.mp inferInstance

private lemma normBallSubmodule_le_integer {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    normBallSubmodule p k c hc0 ≤ integerSubmodule p k := fun x hx =>
  (mem_integerSubmodule_iff p k x).mpr
    ((mem_integer_iff_spectralNorm_le_one p k x).mpr (le_trans hx hc1))

private lemma normBallSubmodule_fg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (normBallSubmodule p k c hc0).FG := by
  haveI : Module.Finite 𝒪[ℚ_[p]] ↥(integerSubmodule p k) :=
    Module.Finite.iff_fg.mpr (integerSubmodule_fg p k)
  haveI : IsNoetherian 𝒪[ℚ_[p]] ↥(integerSubmodule p k) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have h1 : ((normBallSubmodule p k c hc0).comap
      (integerSubmodule p k).subtype).FG := IsNoetherian.noetherian _
  have h2 : Submodule.map (integerSubmodule p k).subtype
      ((normBallSubmodule p k c hc0).comap (integerSubmodule p k).subtype)
      = normBallSubmodule p k c hc0 := by
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.mpr (normBallSubmodule_le_integer p k hc0 hc1)
  rw [← h2]
  exact h1.map _

/-! ### rank 計算: `finrank 𝒪[ℚ_p] B_c = finrank ℚ_p k` -/

end Canonical

section Spectral

variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

private lemma exists_pow_smul_mem_normBall {c : ℝ} (hc0 : 0 < c) (x : k) :
    ∃ N : ℕ, ((p : ℚ_[p]) ^ N) • x ∈ normBallSubmodule p k c hc0.le := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (spectralNorm ℚ_[p] k x / c) hp1
  refine ⟨N, ?_⟩
  rw [mem_normBallSubmodule_iff, Algebra.smul_def]
  letI := spectralNormedField p k
  have hmul : spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k ((p : ℚ_[p]) ^ N) * x)
      = spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k ((p : ℚ_[p]) ^ N)) * spectralNorm ℚ_[p] k x := by
    show ‖algebraMap ℚ_[p] k ((p : ℚ_[p]) ^ N) * x‖
        = ‖algebraMap ℚ_[p] k ((p : ℚ_[p]) ^ N)‖ * ‖x‖
    exact norm_mul _ _
  rw [hmul, spectralNorm_extends, norm_pow, Padic.norm_p]
  rw [div_lt_iff₀ hc0] at hN
  calc ((p : ℝ))⁻¹ ^ N * spectralNorm ℚ_[p] k x
      = spectralNorm ℚ_[p] k x / (p : ℝ) ^ N := by
        rw [inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ c := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ N)]
        linarith [hN]

end Spectral

section Canonical

variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

private theorem finrank_normBallSubmodule {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Module.finrank 𝒪[ℚ_[p]] ↥(normBallSubmodule p k c hc0.le)
      = Module.finrank ℚ_[p] k := by
  classical
  haveI := noZeroSMulDivisors_integer_k p k
  haveI : Module.Finite 𝒪[ℚ_[p]] ↥(normBallSubmodule p k c hc0.le) :=
    Module.Finite.iff_fg.mpr (normBallSubmodule_fg p k hc0.le hc1)
  set M := normBallSubmodule p k c hc0.le with hM
  let ι := Module.Free.ChooseBasisIndex 𝒪[ℚ_[p]] ↥M
  let B : Module.Basis ι 𝒪[ℚ_[p]] ↥M := Module.Free.chooseBasis _ _
  let v : ι → k := fun i => ((B i : ↥M) : k)
  have hli : LinearIndependent 𝒪[ℚ_[p]] v := by
    have h2 := B.linearIndependent.map' M.subtype (Submodule.ker_subtype _)
    exact h2
  have hliQ : LinearIndependent ℚ_[p] v :=
    hli.localization (Rₛ := ℚ_[p]) (S := nonZeroDivisors 𝒪[ℚ_[p]])
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    intro x _
    obtain ⟨N, hN⟩ := exists_pow_smul_mem_normBall p k hc0 x
    have hpN : ((p : ℚ_[p]) ^ N) ≠ 0 :=
      pow_ne_zero N (by exact_mod_cast hp.out.ne_zero)
    have hmem : (((p : ℚ_[p]) ^ N) • x) ∈ Submodule.span ℚ_[p] (Set.range v) := by
      have hrepr := B.sum_repr ⟨((p : ℚ_[p]) ^ N) • x, hN⟩
      have hcoe := congrArg (fun z : ↥M => (z : k)) hrepr
      simp only at hcoe
      have hcoe2 : ((p : ℚ_[p]) ^ N) • x
          = Finset.univ.sum fun i =>
              ((B.repr ⟨((p : ℚ_[p]) ^ N) • x, hN⟩ i : ℚ_[p])) • v i := by
        refine hcoe.symm.trans ?_
        push_cast [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← algebraMap_smul ℚ_[p] (B.repr ⟨((p : ℚ_[p]) ^ N) • x, hN⟩ i) (v i),
          algebraMap_integer_padic_apply]
      rw [hcoe2]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hx : x = (((p : ℚ_[p]) ^ N)⁻¹ : ℚ_[p]) • (((p : ℚ_[p]) ^ N) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hpN, one_smul]
    rw [hx]
    exact Submodule.smul_mem _ _ hmem
  let Bk : Module.Basis ι ℚ_[p] k := Module.Basis.mk hliQ hspan
  rw [Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis Bk]

/-! ## 主定理: `U_c ≃* Multiplicative (Fin d → ℤ_p)`（柱1核・有限拡大版） -/

/-- **柱1核・有限拡大版（CP3-4 主定理）**: strict 整数冪条件 `c^(p-1)·p < 1`（付値語彙で
`n > e/(p−1)` と対応）の下で、norm-ball 単数部分群 `U_c` は `ℤ_p^d`
（d = `[k : ℚ_p]`）の乗法化と群同型。 -/
def normBallUnitsEquivPi {c : ℝ} (hc0 : 0 < c) (hcp : c ^ (p - 1) * p < 1) :
    ↥(normBallUnits p k c hc0.le (lt_one_of_cond p hc0.le hcp.le))
      ≃* Multiplicative (Fin (Module.finrank ℚ_[p] k) → ℤ_[p]) :=
  haveI := noZeroSMulDivisors_integer_k p k
  haveI : Module.Finite 𝒪[ℚ_[p]] ↥(normBallSubmodule p k c hc0.le) :=
    Module.Finite.iff_fg.mpr
      (normBallSubmodule_fg p k hc0.le (lt_one_of_cond p hc0.le hcp.le).le)
  let Bfin := Module.finBasis 𝒪[ℚ_[p]] ↥(normBallSubmodule p k c hc0.le)
  let equivL : ↥(normBallSubmodule p k c hc0.le)
      ≃ₗ[𝒪[ℚ_[p]]] (Fin (Module.finrank ℚ_[p] k) → 𝒪[ℚ_[p]]) :=
    (Bfin.reindex (finCongr
      (finrank_normBallSubmodule p k hc0 (lt_one_of_cond p hc0.le hcp.le).le))).equivFun
  let equivAdd : ↥(normBallSubmodule p k c hc0.le)
      ≃+ (Fin (Module.finrank ℚ_[p] k) → ℤ_[p]) :=
    equivL.toAddEquiv.trans
      (AddEquiv.piCongrRight fun _ => (integerEquivPadicInt p).toAddEquiv)
  (normBallUnitsEquivBall p k c hc0.le hcp).trans equivAdd.toMultiplicative

/-! ## 系: e < p−1 型 hypothesis の下での `principalUnits k` -/

/-- 離散性による一様 bound: `spectralNorm < 1` の値は uniformizer の norm 以下
（`𝓂[k] = (π)` 経由・norm 値集合の離散性の実装形）。 -/
private lemma exists_uniform_bound :
    ∃ π : k, 0 < spectralNorm ℚ_[p] k π ∧ spectralNorm ℚ_[p] k π < 1 ∧
      ∀ z : k, spectralNorm ℚ_[p] k z < 1 →
        spectralNorm ℚ_[p] k z ≤ spectralNorm ℚ_[p] k π := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[k]
  have hπ_mem : π ∈ 𝓂[k] := hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π
  have hπ_lt : spectralNorm ℚ_[p] k (π : k) < 1 :=
    (mem_maximalIdeal_iff_spectralNorm_lt_one p k π).mp hπ_mem
  have hπ_pos : 0 < spectralNorm ℚ_[p] k (π : k) := by
    letI := spectralNormedField p k
    have hne : ((π : 𝒪[k]) : k) ≠ 0 := by
      exact_mod_cast fun h => hπ.ne_zero (Subtype.ext h)
    show (0 : ℝ) < ‖((π : 𝒪[k]) : k)‖
    exact norm_pos_iff.mpr hne
  refine ⟨(π : k), hπ_pos, hπ_lt, fun z hz => ?_⟩
  have hz1 : z ∈ 𝒪[k] := (mem_integer_iff_spectralNorm_le_one p k z).mpr hz.le
  have hz_mem : (⟨z, hz1⟩ : 𝒪[k]) ∈ 𝓂[k] :=
    (mem_maximalIdeal_iff_spectralNorm_lt_one p k ⟨z, hz1⟩).mpr hz
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hz_mem
  obtain ⟨w, hw⟩ := hz_mem
  have hwk : z = (π : k) * (w : k) := by
    have := congrArg (fun t : 𝒪[k] => (t : k)) hw
    simpa using this
  letI := spectralNormedField p k
  have hmul : spectralNorm ℚ_[p] k z = spectralNorm ℚ_[p] k (π : k) * spectralNorm ℚ_[p] k (w : k) := by
    rw [hwk]
    show ‖(π : k) * (w : k)‖ = ‖(π : k)‖ * ‖(w : k)‖
    exact norm_mul _ _
  rw [hmul]
  calc spectralNorm ℚ_[p] k (π : k) * spectralNorm ℚ_[p] k (w : k)
      ≤ spectralNorm ℚ_[p] k (π : k) * 1 :=
        mul_le_mul_of_nonneg_left
          ((mem_integer_iff_spectralNorm_le_one p k _).mp w.2) (spectralNorm_nonneg _)
    _ = spectralNorm ℚ_[p] k (π : k) := mul_one _

/-- **`principalUnits k` の同一視**（一様 bound がある場合）: `U⁽¹⁾ = U_c`。 -/
private lemma principalUnits_eq_normBallUnits {π : k}
    (h0 : 0 < spectralNorm ℚ_[p] k π) (h1 : spectralNorm ℚ_[p] k π < 1)
    (hb : ∀ z : k, spectralNorm ℚ_[p] k z < 1 →
      spectralNorm ℚ_[p] k z ≤ spectralNorm ℚ_[p] k π) :
    principalUnits k = normBallUnits p k (spectralNorm ℚ_[p] k π) h0.le h1 := by
  ext u
  rw [mem_principalUnits_iff_spectralNorm_lt p k, mem_normBallUnits_iff]
  exact ⟨fun h => hb _ h, fun h => lt_of_le_of_lt h h1⟩

/-- **系（柱1核・U⁽¹⁾ 版）**: hypothesis
`∀ z, spectralNorm z < 1 → spectralNorm z ^ (p−1) · p < 1`（⟺ e < p−1・不分岐 p 奇を含む）の
下で `U⁽¹⁾(𝒪_k) ≃* ℤ_p^d`。 -/
noncomputable def principalUnitsEquivPi
    (h : ∀ z : k, spectralNorm ℚ_[p] k z < 1 →
      spectralNorm ℚ_[p] k z ^ (p - 1) * p < 1) :
    ↥(principalUnits k) ≃* Multiplicative (Fin (Module.finrank ℚ_[p] k) → ℤ_[p]) :=
  let spec := (exists_uniform_bound p k).choose_spec
  let π := (exists_uniform_bound p k).choose
  (MulEquiv.subgroupCongr
    (principalUnits_eq_normBallUnits p k spec.1 spec.2.1 spec.2.2)).trans
    (normBallUnitsEquivPi p k spec.1 (h π spec.2.1))

/-- **IsMulTorsionFree（WP1 hypothesis の k 版 discharge）**: 同 hypothesis の下で
`U⁽¹⁾(𝒪_k)` は torsion-free。 -/
theorem isMulTorsionFree_principalUnits_of_cond
    (h : ∀ z : k, spectralNorm ℚ_[p] k z < 1 →
      spectralNorm ℚ_[p] k z ^ (p - 1) * p < 1) :
    IsMulTorsionFree ↥(principalUnits k) :=
  Function.Injective.isMulTorsionFree (principalUnitsEquivPi p k h).toMonoidHom
    (principalUnitsEquivPi p k h).injective

end Canonical

end

end LocalFieldBasics
