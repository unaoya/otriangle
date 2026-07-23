import Otriangle.LFB.GaloisAction.DecompositionGroup
import Otriangle.LFB.Extension.AlgClosureValuation
import Otriangle.LFB.LocalField.Units
import Otriangle.LFB.Auxiliary.ValuationAux
import Otriangle.LFB.Auxiliary.GroupTheoryAux
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

/-!
# 暴惰性群と Frobenius lift（WP4-3・CP-B＋CP-A）

柱2核・最終段（ギャップ④ frob_tame）の基盤。WP4-2 着地の `DecompositionGroup.lean`
（`algClosureValuationSubring` = 出口雛形 Avs・extends_k）と `DecompositionGroup.lean` の
Galois 作用を消費する。

## CP-B: wildInertia（radical-fixing 定義・★ロック済み）

高次分岐 lower numbering を**使わない**。k の元の prime-to-q 冪根（q = ♯𝓀[k]）を全て固定する
惰性群の元として暴惰性群 `wildInertia` を定義する（教科書の P = Gal(k̄/k^tame) ∩ I・
k^tame = k^ur(prime-to-q radicals) に対応。tame 指標の核の全共通部分と一致する choice-free 形）。
`wildInertia_normal` で正規性（惰性群内）。coprime 条件は `m.Coprime (Nat.card 𝓀[k])`
（intrinsic・剰余標数 c との coprime と同値、q = c^f）。

## CP-A: Frobenius lift（profinite 経路・★ロック済み）

mathlib の arithmetic Frobenius クラスタ（`RingTheory/Frobenius.lean`・
`RingTheory/Invariant/Profinite.lean`）へ配線する:

- `galClosureMulSemiringAction`: `Gal(k̄/k)` の `↥Avs` への環作用（decomp_top の実体化。
  spectral norm の Gal 不変性 `spectralNorm_algEquiv` による）。
- `Algebra ↥𝒪[k] ↥Avs`＋`SMulCommClass`＋`Algebra.IsInvariant`（無限 Galois 理論
  `InfiniteGalois.mem_range_algebraMap_iff_fixed`＋extends_k）。
- `Extension/AlgClosureValuation.lean` の LiesOver・剰余環の環論を利用する。
- **`exists_isArithFrobAt` / `exists_frobeniusLift`**: σ₀ ∈ Gal(k̄/k) で
  `σ₀ • b ≡ b ^ ♯𝓀[k] (mod 𝔪_Avs)`（∀ b ∈ Avs）となるものの存在。
  `Ideal.Quotient.stabilizerHom_surjective_of_profinite` に剰余体の q-Frobenius
  （`iterateFrobeniusEquiv`・剰余体は代数閉体の付値の剰余体ゆえ perfect）を食わせて持ち上げる。

CP-C（`FrobeniusTame.lean`・別セッション）はここから tame 計算
（μ_m の固定・radical の移送・`AlgHom.IsArithFrobAt.apply_of_pow_eq_one`）で
`frobTameStatement p k (wildInertia p k)` を閉じる。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing
open scoped Pointwise NNReal

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-! ## CP-B: 暴惰性群（radical-fixing 定義） -/

/-- 惰性群の元を `Gal(k̄/k)` へ落とす MonoidHom（分解群・惰性群の二重 subtype の畳み込み）。 -/
def toGal :
    ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)) →*
      ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) :=
  (ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k)).subtype.comp
    (ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)).subtype

section Residue

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- **暴惰性群 P_k（radical-fixing 定義・出口雛形 wildInertiaK）**: k の元の
prime-to-♯𝓀[k] 冪根を全て固定する惰性群の元のなす部分群。教科書定義
P = Gal(k̄/k^tame) ∩ I_k（k^tame = k^ur(prime-to-p radicals)）の choice-free 形
（各 tame 指標 t_m の核の共通部分と一致）。高次分岐 numbering・一様化元の選択は不要。 -/
def wildInertia :
    Subgroup ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)) where
  carrier := {x | ∀ (m : ℕ), m.Coprime (Nat.card 𝓀[k]) → ∀ (a : k) (y : AlgebraicClosure k),
      y ^ m = algebraMap k (AlgebraicClosure k) a → toGal p k x y = y}
  one_mem' := by
    intro m hm a y hy
    rw [map_one]
    rfl
  mul_mem' := by
    intro x z hx hz m hm a y hy
    rw [map_mul, AlgEquiv.mul_apply, hz m hm a y hy, hx m hm a y hy]
  inv_mem' := by
    intro x hx m hm a y hy
    rw [map_inv]
    refine (toGal p k x).injective ?_
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, hx m hm a y hy]
    rfl

/-- 暴惰性群は惰性群の正規部分群（出口雛形 wildInertiaK_normal）:
g⁻¹ は radical を（同じ a・m の）radical に移すため。 -/
instance wildInertia_normal : (wildInertia p k).Normal := by
  refine ⟨fun x hx g => ?_⟩
  intro m hm a y hy
  have hy' : ((toGal p k g)⁻¹ y) ^ m = algebraMap k (AlgebraicClosure k) a := by
    rw [← map_pow, hy]
    exact AlgEquiv.commutes _ a
  rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    hx m hm a _ hy', ← AlgEquiv.mul_apply, mul_inv_cancel]
  rfl

/-- **frob_tame の結論型（stmt4 骨格・WP4-2 転記）**: 分解群の元 σ₀ で、惰性群への共役作用が
tame 商（W による剰余）で `x ↦ x^♯𝓀[k]` になるものの存在。出口雛形 `frob_tame` フィールドの
現行語彙。CP-C が `W := wildInertia p k` で実証明する。 -/
def frobTameStatement
    (W : Subgroup ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k))) :
    Prop :=
  ∃ σ₀ : ↥(ValuationSubring.decompositionSubgroup k (algClosureValuationSubring p k)),
    ∀ x : ↥(ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k)),
      (MulAut.conjNormal σ₀ x) * (x ^ (Nat.card 𝓀[k]))⁻¹ ∈ W

end Residue

/-! ## CP-A step 1: Gal(k̄/k) の Avs への環作用（decomp_top の実体化） -/

/-- Galois 作用は `Avs` を保つ（spectral norm の Gal 不変性・WP4-2 S3）。 -/
theorem algEquiv_mem_algClosureValuationSubring
    (σ : (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) {a : AlgebraicClosure k}
    (ha : a ∈ algClosureValuationSubring p k) : σ a ∈ algClosureValuationSubring p k := by
  rw [mem_algClosureValuationSubring_iff] at ha ⊢
  rwa [spectralNorm_algEquiv p σ a]

/-- `Gal(k̄/k)` 全体の `↥Avs` への環作用。mathlib の
`decompositionSubgroupMulSemiringAction`（分解群 subtype 用）の decomp_top による全体化
（head が異なるため diamond なし）。
（CP5-HYGIENE: `mulSemiringActionOfStable` による一般構成を適用している。） -/
instance galClosureMulSemiringAction :
    MulSemiringAction ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
      ↥(algClosureValuationSubring p k) :=
  mulSemiringActionOfStable (algClosureValuationSubring p k)
    (fun σ _ hx ↦ algEquiv_mem_algClosureValuationSubring p k σ hx)

/-- 代数閉包の付値環上の Galois 作用を coercion すると自己同型の適用に一致する。 -/
@[simp]
theorem coe_galClosureSMul (σ : (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
    (a : ↥(algClosureValuationSubring p k)) :
    ((σ • a : ↥(algClosureValuationSubring p k)) : AlgebraicClosure k) = σ (a : AlgebraicClosure k) :=
  rfl

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- Galois 作用と 𝒪[k] スカラーは可換（σ は k を固定するため）。 -/
instance smulCommClass_gal_integer :
    SMulCommClass ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) ↥𝒪[k]
    ↥(algClosureValuationSubring p k) :=
  smulCommClassOfStable (algClosureValuationSubring p k)
    (fun r : ↥𝒪[k] ↦ (r : k))
    (fun r a ↦ by rw [Algebra.smul_def]; rfl)
    (fun σ _ hx ↦ algEquiv_mem_algClosureValuationSubring p k σ hx)

/-! ## CP-A step 3: 固定点 = 𝒪[k]（IsInvariant） -/

/-- **IsInvariant**: `Gal(k̄/k)` の `Avs` 上の固定点は `𝒪[k]` の像
（無限 Galois 理論の固定体定理＋extends_k）。 -/
instance isInvariant_integer_avs :
    Algebra.IsInvariant ↥𝒪[k] ↥(algClosureValuationSubring p k)
    ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) := by
  constructor
  intro b hb
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  haveI : IsGalois k (AlgebraicClosure k) := ⟨⟩
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (b : AlgebraicClosure k)).mpr (fun σ => congrArg Subtype.val (hb σ))
  refine ⟨⟨r, ?_⟩, Subtype.ext hr⟩
  rw [mem_integer_iff_spectralNorm_le_one p k r,
    spectralNorm.eq_of_tower (K := ℚ_[p]) (L := AlgebraicClosure k) r, hr]
  exact (mem_algClosureValuationSubring_iff p k (b : AlgebraicClosure k)).mp b.2

end Canonical

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-! ## CP-A step 5: Frobenius lift の存在 -/

/-- **Frobenius lift の存在（IsArithFrobAt 形）**: `σ₀ ∈ Gal(k̄/k)` で全ての `x ∈ Avs` に対し
`σ₀ • x ≡ x^q (mod 𝔪_Avs)`（q = ♯(𝒪[k]/under) = ♯𝓀[k]）となるものが存在する。
mathlib の profinite 版剰余体持ち上げ `Ideal.Quotient.stabilizerHom_surjective_of_profinite` に
剰余体の q-Frobenius（`iterateFrobeniusEquiv`）を食わせる。 -/
theorem exists_isArithFrobAt :
    ∃ σ₀ : (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k),
      IsArithFrobAt ↥𝒪[k] σ₀
        (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) := by
  classical
  -- 位相前提（profinite Galois 群・離散加群）
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  haveI : IsGalois k (AlgebraicClosure k) := ⟨⟩
  letI : TopologicalSpace ↥(algClosureValuationSubring p k) := ⊥
  haveI : DiscreteTopology ↥(algClosureValuationSubring p k) := ⟨rfl⟩
  haveI : ContinuousSMul ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
      ↥(algClosureValuationSubring p k) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have hst : (MulAction.stabilizer ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)) b
          : Set ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k)))
        = (MulAction.stabilizer ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
            (b : AlgebraicClosure k)
          : Set ((AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))) := by
      ext σ
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [hst]
    exact stabilizer_isOpen_of_isIntegral (b : AlgebraicClosure k)
  -- 剰余体データ: q = ♯𝓀[k] = c ^ f（c = 剰余標数）
  cases nonempty_fintype 𝓀[k]
  haveI hchark : CharP 𝓀[k] (ringChar 𝓀[k]) := ringChar.charP _
  obtain ⟨f, hcp, hcard⟩ := FiniteField.card 𝓀[k] (ringChar 𝓀[k])
  set c := ringChar 𝓀[k] with hc_def
  -- 底の剰余環 ≃ 𝓀[k]
  have e : (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]) ≃+* 𝓀[k] :=
    Ideal.quotEquivOfEq (maximalIdeal_under_eq p k)
  have hpow : ∀ r : (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]), r ^ (c ^ (f : ℕ)) = r := by
    intro r
    apply e.injective
    rw [map_pow, ← hcard, FiniteField.pow_card]
  -- 上の剰余環（Avs の剰余体）: char c・perfect
  haveI : CharP (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]) c :=
    charP_of_injective_ringHom
      (show Function.Injective ⇑e.symm.toRingHom from e.symm.injective) c
  haveI : CharP (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) c :=
    charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective
      (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k])
      (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) c
  haveI : ExpChar (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) c := .prime hcp
  -- Frobenius は全射（k̄ は代数閉ゆえ c 乗根が Avs 内に取れる）→ perfect
  have hfrob : Function.Surjective (frobenius (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) c) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (b : AlgebraicClosure k) hcp.pos
    have hymem : y ∈ algClosureValuationSubring p k := by
      rw [mem_algClosureValuationSubring_iff]
      have h1 : spectralNorm ℚ_[p] (AlgebraicClosure k) (b : AlgebraicClosure k) ≤ 1 :=
        (mem_algClosureValuationSubring_iff p k (b : AlgebraicClosure k)).mp b.2
      have h2 : spectralNorm ℚ_[p] (AlgebraicClosure k) (y ^ c)
          = spectralNorm ℚ_[p] (AlgebraicClosure k) y ^ c :=
        isPowMul_spectralNorm y hcp.one_lt.le
      rw [hy] at h2
      exact (pow_le_one_iff_of_nonneg (spectralNorm_nonneg y) hcp.ne_zero).mp (h2 ▸ h1)
    refine ⟨Ideal.Quotient.mk _ ⟨y, hymem⟩, ?_⟩
    rw [frobenius_def, ← map_pow]
    exact congrArg _ (Subtype.ext hy)
  haveI : PerfectRing (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) c :=
    PerfectRing.ofSurjective _ c hfrob
  -- 剰余体の q-Frobenius（底 𝒪[k]/under 固定）
  let l : (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))
      ≃ₐ[↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]]
      (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) :=
    { __ := iterateFrobeniusEquiv (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) c (f : ℕ)
      commutes' := fun r => by
        dsimp [iterateFrobenius_def]
        rw [← map_pow, hpow r] }
  -- profinite 持ち上げ
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := (AlgebraicClosure k) ≃ₐ[k] (AlgebraicClosure k))
    ((IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)).under ↥𝒪[k])
    (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) l
  -- 結論（IsArithFrobAt 形）
  have hexp : Nat.card (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]) = c ^ (f : ℕ) := by
    rw [card_quot_under_eq p k, Nat.card_eq_fintype_card, hcard]
  refine ⟨τ.1, fun x => ?_⟩
  rw [MulSemiringAction.toAlgHom_apply, hexp, ← Ideal.Quotient.eq]
  exact DFunLike.congr_fun hτ (Ideal.Quotient.mk _ x)

end Canonical

end

end LocalFieldBasics
