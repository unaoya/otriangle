import Otriangle.LFB.GaloisAction.FrobeniusLift
import Otriangle.LFB.Extension.AlgClosureValuation

/-!
# frob_tame（WP4-3・CP-C・柱2核ギャップ④の完成）

CP-B＋CP-A（`FrobeniusLift.lean`・2026-07 整理済み）の上で tame 計算を実行し、
出口雛形 `frob_tame` の現行語彙 **`frobTame : frobTameStatement p k (wildInertia p k)`** を
実証明する。これで柱2核 `LocalValExtension` の全 6 フィールド（Avs・extends_k・decomp_top・
wildInertiaK・wildInertiaK_normal・frob_tame）が標準 3 公理のみの実証明で供給可能になる。

## 証明設計（★ロック済み・E1–E5）

Avs 自体の環論である E1 と剰余標数の補題は
`Extension/AlgClosureValuation.lean` に置き、ここでは Galois 作用を用いる E2–E5 の計算を行う。

q := ♯𝓀[k]。radical y（y^m = a ∈ k・m は q と素・y ≠ 0）に対し乗数 ζ := g y / y ∈ μ_m を追跡する:

- **E1** (`mem_avs_of_pow_eq_one`): μ_m ⊂ Avs（spectralNorm の冪乗法性 `isPowMul_spectralNorm`）。
- **E2** (`eq_one_of_pow_eq_one_of_sub_mem`): μ_m ∩ (1 + 𝔪_Avs) = 1（等比和 ≡ m ≢ 0 mod 𝔪。
  m ≢ 0 は `natCast_notMem_maximalIdeal`＝剰余標数と m の互いに素性）。
- **E3** (`inertia_fixes_rootOfUnity`): 惰性群は μ_m を各点固定（惰性群の定義＝剰余体自明作用を
  E2 に接続）。
- **E4**: radical は Galois 移送で radical（`AlgEquiv.commutes`・inline）。
- **E5** (`arithFrob_apply_rootOfUnity`): σ₀(ζ) = ζ^q（mathlib
  `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`＋`card_quot_under_eq`）。

合成（`frobTame`）: c := σ₀ x σ₀⁻¹ x^{−q} に対し
c y = σ₀(X(σ₀⁻¹((X⁻¹)^q y)))。乗数 ζu := X⁻¹y/y・ζ₂ := σ₀⁻¹y/y で追跡すると
c y = ζu^q · σ₀(ζ₂) · σ₀(X y)、E5（σ₀ζu = ζu^q）と ζu·(X y) = y から = σ₀(ζ₂)·σ₀(y) = y。
μ_m の逆元は一切使わない（除算は field の `div` のみ・分母 y ≠ 0）。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-! ## E2: 剰余写像は μ_m 上単射 -/

/-- **E2**: 1 の m 乗根（m は q と素）が 1 + 𝔪_Avs に入れば 1 に等しい
（等比和 ≡ m ≢ 0 mod 𝔪 の初等論法）。 -/
theorem eq_one_of_pow_eq_one_of_sub_mem {m : ℕ} (hm : m.Coprime (Nat.card 𝓀[k]))
    {z : ↥(algClosureValuationSubring p k)} (hz : z ^ m = 1)
    (hred : z - 1 ∈ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) :
    z = 1 := by
  by_contra hne
  -- 等比和 = 0（domain・z ≠ 1）
  have hsum0 : (∑ i ∈ Finset.range m, z ^ i) = 0 := by
    have h := geom_sum_mul z m
    rw [hz, sub_self] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' (sub_ne_zero.mpr hne)
  -- mk z = 1 → mk (等比和) = m
  apply natCast_notMem_maximalIdeal p k hm
  have hmk : Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) z = 1 := by
    rw [show (1 : ↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))
      = Ideal.Quotient.mk _ 1 from (map_one _).symm, Ideal.Quotient.eq]
    exact hred
  have h := congrArg (Ideal.Quotient.mk
    (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) hsum0
  rw [map_sum, map_zero] at h
  simp only [map_pow, hmk, one_pow] at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact h

/-! ## E3: 惰性群は μ_m を各点固定する -/

end Canonical
/-- 惰性群の元は剰余体に自明に作用する（惰性群の定義の抽出形・toGal 語彙）。
`residue_smul`・`toRingAut` の apply が全て rfl であることを利用し、smul の
instance 経路の曖昧さ（decomp 経由 vs Gal 全体経由）を statement から排除する。 -/
theorem inertia_toGal_sub_mem
    (x : ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)))
    (z : ↥(algClosureValuationSubring p k)) :
    (⟨toGal p k x (z : AlgebraicClosure k),
        algEquiv_mem_algClosureValuationSubring p k (toGal p k x) z.2⟩
      : ↥(algClosureValuationSubring p k)) - z
      ∈ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k) := by
  have hx : MulSemiringAction.toRingAut
      ↥(ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k))
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k))
      (x : ↥(ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k)))
      = 1 :=
    MonoidHom.mem_ker.mp x.2
  have h : IsLocalRing.residue ↥(algClosureValuationSubring p k)
        (⟨toGal p k x (z : AlgebraicClosure k),
          algEquiv_mem_algClosureValuationSubring p k (toGal p k x) z.2⟩
        : ↥(algClosureValuationSubring p k))
      = IsLocalRing.residue ↥(algClosureValuationSubring p k) z :=
    congrArg
      (fun F : RingAut (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) =>
        F (IsLocalRing.residue ↥(algClosureValuationSubring p k) z)) hx
  exact Ideal.Quotient.eq.mp h

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- **E3**: 惰性群の元は 1 の m 乗根（m は q と素）を各点固定する。 -/
theorem inertia_fixes_rootOfUnity
    (x : ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)))
    {ζ : AlgebraicClosure k} {m : ℕ} (hm : m.Coprime (Nat.card 𝓀[k]))
    (hζ : ζ ^ m = 1) : toGal p k x ζ = ζ := by
  have hm0 : 0 < m := pos_of_coprime_card (k := k) hm
  have hζ0 : ζ ≠ 0 := by
    intro h
    exact one_ne_zero (by rw [← hζ, h, zero_pow hm0.ne'])
  have hmem : ζ ∈ algClosureValuationSubring p k := mem_avs_of_pow_eq_one p k hm0 hζ
  have hζ' : (toGal p k x ζ) ^ m = 1 := by rw [← map_pow, hζ, map_one]
  have hmem' : toGal p k x ζ ∈ algClosureValuationSubring p k :=
    algEquiv_mem_algClosureValuationSubring p k (toGal p k x) hmem
  -- z * z^(m-1) = 1（μ_m の逆元を z^(m-1) で実現）
  have hζm1 : (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k))
      * (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k)) ^ (m - 1) = 1 := by
    apply Subtype.ext
    show ζ * ζ ^ (m - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hm0]
    exact hζ
  -- w := (x ζ) * ζ^(m-1) は μ_m ∩ (1 + 𝔪)
  set w : ↥(algClosureValuationSubring p k) :=
    ⟨toGal p k x ζ, hmem'⟩ * (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k)) ^ (m - 1)
    with hw_def
  have hwpow : w ^ m = 1 := by
    apply Subtype.ext
    show (toGal p k x ζ * ζ ^ (m - 1)) ^ m = 1
    rw [mul_pow, ← pow_mul, mul_comm (m - 1) m, pow_mul, hζ, one_pow, mul_one, hζ']
  have hwred : w - 1 ∈ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k) := by
    have hsub := inertia_toGal_sub_mem p k x ⟨ζ, hmem⟩
    have heq : w - 1
        = ((⟨toGal p k x ((⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k))
                : AlgebraicClosure k),
              algEquiv_mem_algClosureValuationSubring p k (toGal p k x)
                (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k)).2⟩
            : ↥(algClosureValuationSubring p k))
          - ⟨ζ, hmem⟩) * (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k)) ^ (m - 1) := by
      rw [sub_mul, hζm1, hw_def]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hsub
  have hw1 : w = 1 := eq_one_of_pow_eq_one_of_sub_mem p k hm hwpow hwred
  -- キャンセル: x ζ * ζ^(m-1) = 1 = ζ * ζ^(m-1)
  have h1 : toGal p k x ζ * ζ ^ (m - 1) = ζ * ζ ^ (m - 1) := by
    have hl := congrArg Subtype.val hw1
    have hr := congrArg Subtype.val hζm1
    exact hl.trans hr.symm
  exact mul_right_cancel₀ (pow_ne_zero _ hζ0) h1

/-! ## E5: Frobenius lift は μ_m 上で q 乗 -/

/-- **E5**: `IsArithFrobAt` な σ₀ は 1 の m 乗根（m は q と素）を q 乗する
（mathlib `AlgHom.IsArithFrobAt.apply_of_pow_eq_one` の field 語彙化）。 -/
theorem arithFrob_apply_rootOfUnity
    {σ₀ : (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)}
    (hfrob : IsArithFrobAt ↥𝒪[k] σ₀
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)))
    {ζ : AlgebraicClosure k} {m : ℕ} (hm : m.Coprime (Nat.card 𝓀[k]))
    (hζ : ζ ^ m = 1) : σ₀ ζ = ζ ^ (Nat.card 𝓀[k]) := by
  have hm0 : 0 < m := pos_of_coprime_card (k := k) hm
  have hmem : ζ ∈ algClosureValuationSubring p k := mem_avs_of_pow_eq_one p k hm0 hζ
  have hzpow : (⟨ζ, hmem⟩ : ↥(algClosureValuationSubring p k)) ^ m = 1 :=
    Subtype.ext (by show ζ ^ m = 1; exact hζ)
  have h := hfrob.apply_of_pow_eq_one hzpow (natCast_notMem_maximalIdeal p k hm)
  have hcoe := congrArg Subtype.val h
  simp only [MulSemiringAction.toAlgHom_apply, coe_galClosureSMul, SubmonoidClass.coe_pow] at hcoe
  rwa [card_quot_under_eq p k] at hcoe

/-! ## 乗数の反復補題 -/

end Canonical
/-- μ_m を固定する g が radical y を乗数 ζu で動かすとき、g^n は ζu^n で動かす。 -/
theorem pow_apply_of_multiplier {m : ℕ}
    (g : (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
    (hfix : ∀ ζ : AlgebraicClosure k, ζ ^ m = 1 → g ζ = ζ)
    {ζu y : AlgebraicClosure k} (hζu : ζu ^ m = 1) (hgy : g y = ζu * y) (n : ℕ) :
    (g ^ n) y = ζu ^ n * y := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    have hfixn : g (ζu ^ n) = ζu ^ n :=
      hfix (ζu ^ n) (by rw [← pow_mul, mul_comm, pow_mul, hζu, one_pow])
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hfixn, hgy, pow_succ']
    ring

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-! ## 主定理: frob_tame -/

/-- **frob_tame（出口雛形・柱2核ギャップ④の完成）**: Frobenius lift σ₀ の惰性群への共役作用は
tame 商（暴惰性群 `wildInertia` による剰余）で `x ↦ x^♯𝓀[k]` に一致する。 -/
theorem frobTame : frobTameStatement p k (wildInertia p k) := by
  obtain ⟨σ₀, hfrob⟩ := exists_isArithFrobAt p k
  have hσ₀mem : σ₀ ∈ ValuationSubring.decompositionSubgroup k
      (algClosureValuationSubring p k) := by
    rw [algClosure_decompositionSubgroup_eq_top p k]
    exact Subgroup.mem_top σ₀
  refine ⟨⟨σ₀, hσ₀mem⟩, fun x => ?_⟩
  intro m hm a y hy
  -- 自明ケース: y = 0
  by_cases hy0 : y = 0
  · rw [hy0]
    exact map_zero _
  -- 準備: radical・乗数・固定性
  have ha0 : algebraMap k (AlgebraicClosure k) a ≠ 0 := by
    rw [← hy]
    exact pow_ne_zero m hy0
  have hXfix : ∀ ζ : AlgebraicClosure k, ζ ^ m = 1 → toGal p k x ζ = ζ :=
    fun ζ hζ => inertia_fixes_rootOfUnity p k x hm hζ
  have hgfix : ∀ ζ : AlgebraicClosure k, ζ ^ m = 1 → (toGal p k x)⁻¹ ζ = ζ := by
    intro ζ hζ
    have h := inertia_fixes_rootOfUnity p k x⁻¹ hm hζ
    rwa [map_inv] at h
  -- 乗数 ζu（X⁻¹ の y での乗数）・ζ₂（σ₀⁻¹ の y での乗数）
  set ζu : AlgebraicClosure k := (toGal p k x)⁻¹ y / y with hζu_def
  have hgy : (toGal p k x)⁻¹ y = ζu * y := (div_mul_cancel₀ _ hy0).symm
  have hζu : ζu ^ m = 1 := by
    rw [hζu_def, div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self ha0]
  set ζ₂ : AlgebraicClosure k := σ₀⁻¹ y / y with hζ₂_def
  have hσy : σ₀⁻¹ y = ζ₂ * y := (div_mul_cancel₀ _ hy0).symm
  have hζ₂ : ζ₂ ^ m = 1 := by
    rw [hζ₂_def, div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self ha0]
  -- ζu * X y = y（X := toGal x）
  have hXy : ζu * toGal p k x y = y := by
    calc ζu * toGal p k x y
        = toGal p k x ζu * toGal p k x y := by rw [hXfix ζu hζu]
      _ = toGal p k x (ζu * y) := (map_mul _ ζu y).symm
      _ = toGal p k x ((toGal p k x)⁻¹ y) := by rw [← hgy]
      _ = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  -- E5 と σ₀ 側の等式
  have hσζu : σ₀ ζu = ζu ^ (Nat.card 𝓀[k]) :=
    arithFrob_apply_rootOfUnity p k hfrob hm hζu
  have hσXy : ζu ^ (Nat.card 𝓀[k]) * σ₀ (toGal p k x y) = σ₀ y := by
    calc ζu ^ (Nat.card 𝓀[k]) * σ₀ (toGal p k x y)
        = σ₀ ζu * σ₀ (toGal p k x y) := by rw [hσζu]
      _ = σ₀ (ζu * toGal p k x y) := (map_mul σ₀ _ _).symm
      _ = σ₀ y := by rw [hXy]
  have hσζ₂y : σ₀ ζ₂ * σ₀ y = y := by
    calc σ₀ ζ₂ * σ₀ y = σ₀ (ζ₂ * y) := (map_mul σ₀ _ _).symm
      _ = σ₀ (σ₀⁻¹ y) := by rw [← hσy]
      _ = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  -- σ₀⁻¹(ζu^q) も μ_m
  have hσinv : (σ₀⁻¹ (ζu ^ (Nat.card 𝓀[k]))) ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζu, one_pow, map_one]
  -- c の application を展開して合成
  have hconj : toGal p k (MulAut.conjNormal
        (⟨σ₀, hσ₀mem⟩ : ↥(ValuationSubring.decompositionSubgroup k
          (algClosureValuationSubring p k))) x)
      = σ₀ * toGal p k x * σ₀⁻¹ := by
    show ((((MulAut.conjNormal (⟨σ₀, hσ₀mem⟩ : ↥(ValuationSubring.decompositionSubgroup k
        (algClosureValuationSubring p k))) x) :
      ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k))) :
      ↥(ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k))) :
      (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) = _
    rw [MulAut.conjNormal_apply]
    rfl
  rw [map_mul, hconj, map_inv, map_pow, AlgEquiv.mul_apply, ← inv_pow,
    pow_apply_of_multiplier k (toGal p k x)⁻¹ hgfix hζu hgy (Nat.card 𝓀[k]),
    AlgEquiv.mul_apply, AlgEquiv.mul_apply, map_mul σ₀⁻¹, hσy, map_mul (toGal p k x),
    map_mul (toGal p k x), hXfix _ hσinv, hXfix ζ₂ hζ₂, map_mul σ₀, map_mul σ₀,
    show σ₀ (σ₀⁻¹ (ζu ^ (Nat.card 𝓀[k]))) = ζu ^ (Nat.card 𝓀[k]) by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl,
    mul_left_comm, hσXy, hσζ₂y]

end Canonical

end

end LocalFieldBasics
