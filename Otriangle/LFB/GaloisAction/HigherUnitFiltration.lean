import Otriangle.LFB.GaloisAction.GaloisLocalExtension
import Otriangle.LFB.GaloisAction.IntegralNormalBasis
import Otriangle.LFB.GaloisAction.ResidueRep
import Otriangle.LFB.GaloisAction.UnramifiedUniformizer
import Otriangle.LFB.LocalField.HigherUnits
import Otriangle.LFB.Cohomology.ResidueCohomology

/-!
# 不分岐局所拡大の高次単数フィルトレーション

`LocalField.HigherUnits` の `U⁽ⁱ⁾ = {u : 𝒪[L]ˣ | u - 1 ∈ 𝓂[L]^i}` に対し、
本ファイルでは `Gal(L/k)` 作用、
次数付き同型

`U⁽ⁱ⁾ / U⁽ⁱ⁺¹⁾ ≅ 𝓀[L]⁺`

および付随する短完全列を `Rep ℤ (L ≃ₐ[k] L)` 内で構成する。素元には
`exists_map_uniformizer_span_eq` が与える基礎体の素元の像を採用するため、すべての
`k`-自己同型で固定される。

## 検証タグ

* `[検証済]` 依存型と二つの要所は、本番モジュール作成前に import tree 外の scratch
  ファイルで確認した。
* `[手計算]` 積の交差項は `π^(2*i)ab` である。`1 ≤ i` ならその係数は
  `π^i ∈ 𝓂[L]` を含むため、剰余体で消える。
* `[検証済]` 同変性には `σ (algebraMap k L π) = algebraMap k L π` と、剰余類上の
  `residueGalHom` の定義計算則を用いる。
-/

open ValuativeRel IsLocalRing CategoryTheory
open CategoryTheory.Limits
open scoped Pointwise

noncomputable section

namespace LocalFieldBasics

universe u
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Galois 作用は極大イデアルの各冪を保つ。 -/
theorem gal_smul_mem_maximalIdeal_pow (σ : L ≃ₐ[k] L) {i : ℕ} {x : 𝒪[L]}
    (hx : x ∈ (maximalIdeal 𝒪[L]) ^ i) :
    σ • x ∈ (maximalIdeal 𝒪[L]) ^ i := by
  have hm : σ • x ∈ σ • ((maximalIdeal 𝒪[L]) ^ i) := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.mem_map_of_mem (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ) hx
  simpa [smul_pow, algEquiv_smul_maximalIdeal] using hm

/-- `Gal(L/k)` の作用を極大イデアルの第 `i` 冪へ制限する。 -/
instance maximalIdealPowSMul (i : ℕ) :
    SMul (L ≃ₐ[k] L) ↥((maximalIdeal 𝒪[L]) ^ i) where
  smul σ x := ⟨σ • (x : 𝒪[L]), gal_smul_mem_maximalIdeal_pow σ x.2⟩

/-- 極大イデアル冪上の Galois 作用を `𝒪[L]` へ coercion すると通常の作用に一致する。 -/
@[simp] theorem coe_maximalIdealPowSMul (i : ℕ) (σ : L ≃ₐ[k] L)
    (x : ↥((maximalIdeal 𝒪[L]) ^ i)) :
    ((σ • x : ↥((maximalIdeal 𝒪[L]) ^ i)) : 𝒪[L]) = σ • (x : 𝒪[L]) := rfl

/-- 極大イデアル冪上の Galois スカラー作用は群作用をなす。 -/
instance maximalIdealPowMulAction (i : ℕ) :
    MulAction (L ≃ₐ[k] L) ↥((maximalIdeal 𝒪[L]) ^ i) where
  one_smul x := Subtype.ext (by simp)
  mul_smul σ τ x := Subtype.ext (by simp [mul_smul])

/-- 極大イデアル冪上の Galois 作用は加法を保つ。 -/
instance maximalIdealPowDistribMulAction (i : ℕ) :
    DistribMulAction (L ≃ₐ[k] L) ↥((maximalIdeal 𝒪[L]) ^ i) where
  smul_zero σ := Subtype.ext (by simp)
  smul_add σ x y := Subtype.ext (by simp [smul_add])

/-- 極大イデアル冪上では Galois 作用と `𝒪[k]` のスカラー作用が可換する。 -/
instance maximalIdealPowSMulCommClass (i : ℕ) :
    SMulCommClass (L ≃ₐ[k] L) 𝒪[k] ↥((maximalIdeal 𝒪[L]) ^ i) where
  smul_comm σ a x := by
    apply Subtype.ext
    change σ • (a • (x : 𝒪[L])) = a • (σ • (x : 𝒪[L]))
    exact smul_comm σ a (x : 𝒪[L])

/-- 極大イデアルの第 `i` 冪を台とする `𝒪[k]` 上の Galois 表現。 -/
abbrev maximalIdealPowRep (i : ℕ) : Rep 𝒪[k] (L ≃ₐ[k] L) :=
  Rep.ofDistribMulAction 𝒪[k] (L ≃ₐ[k] L) ↥((maximalIdeal 𝒪[L]) ^ i)

/-- `Gal(L/k)` の作用を第 `i` 高次単数群へ制限する。 -/
instance higherUnitSMul (i : ℕ) : SMul (L ≃ₐ[k] L) ↥(higherUnitGroup L i) where
  smul σ a := ⟨σ • (a : 𝒪[L]ˣ), by
    change (↑(σ • (a : 𝒪[L]ˣ)) : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i
    have := gal_smul_mem_maximalIdeal_pow σ a.2
    change σ • ((a : 𝒪[L]ˣ) : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i
    simpa only [smul_sub, smul_one] using this⟩

/-- 高次単数群上の Galois 作用を単数群へ coercion すると通常の作用に一致する。 -/
@[simp] theorem coe_higherUnitSMul (i : ℕ) (σ : L ≃ₐ[k] L)
    (a : ↥(higherUnitGroup L i)) :
    ((σ • a : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ) = σ • (a : 𝒪[L]ˣ) := rfl

/-- 高次単数群上の Galois スカラー作用は群作用をなす。 -/
instance (i : ℕ) : MulAction (L ≃ₐ[k] L) ↥(higherUnitGroup L i) where
  one_smul a := Subtype.ext (by simp)
  mul_smul σ τ a := Subtype.ext (by simp [mul_smul])

/-- 高次単数群上の Galois 作用は乗法を保つ。 -/
instance (i : ℕ) : MulDistribMulAction (L ≃ₐ[k] L) ↥(higherUnitGroup L i) where
  smul_one σ := Subtype.ext (by simp)
  smul_mul σ a b := Subtype.ext (by simp [smul_mul'])

/-- `L` へ写した主イデアルが `𝓂[L]` を生成する、基礎体 `k` の素元を選ぶ。 -/
def baseUniformizer (h : IsUnramifiedLocalExt k L) : 𝒪[k] :=
  Classical.choose (exists_map_uniformizer_span_eq h)

/-- 選択した `baseUniformizer` は既約である。 -/
theorem baseUniformizer_irreducible (h : IsUnramifiedLocalExt k L) :
    Irreducible (baseUniformizer h) :=
  (Classical.choose_spec (exists_map_uniformizer_span_eq h)).1

/-- `baseUniformizer` を整数環の代数写像で `𝒪[L]` に持ち上げた素元。 -/
def uniformizerUp (h : IsUnramifiedLocalExt k L) : 𝒪[L] :=
  algebraMap 𝒪[k] 𝒪[L] (baseUniformizer h)

/-- `𝓂[L]^i` は `uniformizerUp h` の `i` 乗で生成される。 -/
theorem maximalIdeal_pow_eq_span_uniformizerUp_pow (h : IsUnramifiedLocalExt k L) (i : ℕ) :
    (maximalIdeal 𝒪[L]) ^ i = Ideal.span {(uniformizerUp h) ^ i} :=
  maximalIdeal_pow_eq_span_map_uniformizer_pow h (baseUniformizer_irreducible h) i

/-- `𝓂[L]` は `uniformizerUp h` で生成される。 -/
theorem maximalIdeal_eq_span_uniformizerUp (h : IsUnramifiedLocalExt k L) :
    maximalIdeal 𝒪[L] = Ideal.span {uniformizerUp h} := by
  simpa only [pow_one] using maximalIdeal_pow_eq_span_uniformizerUp_pow h 1

/-- 持ち上げた素元 `uniformizerUp h` はゼロでない。 -/
theorem uniformizerUp_ne_zero (h : IsUnramifiedLocalExt k L) : uniformizerUp h ≠ 0 := by
  intro hz
  unfold uniformizerUp at hz
  exact (baseUniformizer_irreducible h).ne_zero
    (FaithfulSMul.algebraMap_injective 𝒪[k] 𝒪[L] (by simpa using hz))

/-- `uniformizerUp h` はすべての `k`-自己同型で固定される。 -/
theorem uniformizerUp_fixed (h : IsUnramifiedLocalExt k L) (σ : L ≃ₐ[k] L) :
    σ • uniformizerUp h = uniformizerUp h := by
  apply Subtype.ext
  change σ (algebraMap k L ((baseUniformizer h : 𝒪[k]) : k)) =
    algebraMap k L ((baseUniformizer h : 𝒪[k]) : k)
  exact σ.commutes _

/-- `uniformizerUp h ^ i` 倍による、極大イデアル冪と整数環の Galois 表現同型。

持ち上げた素元は Galois 群で固定され、非零であるため、写像
`x ↦ uniformizerUp h ^ i * x` は単射かつ Galois 同変である。また
`𝑂[L]^i = (uniformizerUp h ^ i)` により全射である。 -/
def maximalIdealPow_repIso_intAdd (h : IsUnramifiedLocalExt k L) (i : ℕ) :
    maximalIdealPowRep (k := k) (L := L) i ≅
      IntegralNormalBasis.intAddRep k L := by
  let f : 𝒪[L] →ₗ[𝒪[k]] ↥((maximalIdeal 𝒪[L]) ^ i) :=
    { toFun := fun x ↦ ⟨(uniformizerUp h) ^ i * x, by
          rw [maximalIdeal_pow_eq_span_uniformizerUp_pow h i]
          exact (Ideal.span {(uniformizerUp h) ^ i}).mul_mem_right x
            (Ideal.subset_span (Set.mem_singleton _))⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (mul_smul_comm _ _ _) }
  have hf : Function.Bijective f := ⟨by
    intro x y hxy
    apply mul_left_cancel₀ (pow_ne_zero i (uniformizerUp_ne_zero h))
    exact congrArg Subtype.val hxy, by
    intro y
    have hy : (y : 𝒪[L]) ∈ Ideal.span {(uniformizerUp h) ^ i} := by
      rw [← maximalIdeal_pow_eq_span_uniformizerUp_pow h i]
      exact y.2
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨x, Subtype.ext hx.symm⟩⟩
  let e : 𝒪[L] ≃ₗ[𝒪[k]] ↥((maximalIdeal 𝒪[L]) ^ i) :=
    LinearEquiv.ofBijective f hf
  exact (Rep.mkIso <| Representation.Equiv.mk e <| by
    intro σ
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (uniformizerUp h) ^ i * (σ • x) = σ • ((uniformizerUp h) ^ i * x)
    rw [smul_mul', show σ • (uniformizerUp h) ^ i = (uniformizerUp h) ^ i by
      change (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ)
        ((uniformizerUp h) ^ i) = (uniformizerUp h) ^ i
      rw [map_pow, show (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ)
        (uniformizerUp h) = uniformizerUp h from uniformizerUp_fixed h σ]]).symm

/-- `a - 1 = uniformizerUp h ^ i * x` を満たす係数 `x` を選ぶ。 -/
def unitCoeff (h : IsUnramifiedLocalExt k L) (i : ℕ) (a : ↥(higherUnitGroup L i)) : 𝒪[L] :=
  Classical.choose <| (Ideal.mem_span_singleton.mp <| by
    have ha : (a : 𝒪[L]ˣ).1 - 1 ∈ (maximalIdeal 𝒪[L]) ^ i := a.2
    rwa [maximalIdeal_pow_eq_span_uniformizerUp_pow h i] at ha)

/-- `unitCoeff` は `uniformizerUp h ^ i * unitCoeff h i a = a - 1` を満たす。 -/
theorem unitCoeff_spec (h : IsUnramifiedLocalExt k L) (i : ℕ)
    (a : ↥(higherUnitGroup L i)) :
    (uniformizerUp h) ^ i * unitCoeff h i a = (a : 𝒪[L]ˣ).1 - 1 := by
  exact (Classical.choose_spec <| (Ideal.mem_span_singleton.mp <| by
    have ha : (a : 𝒪[L]ˣ).1 - 1 ∈ (maximalIdeal 𝒪[L]) ^ i := a.2
    rwa [maximalIdeal_pow_eq_span_uniformizerUp_pow h i] at ha)).symm

/-- `unitCoeff` の定義方程式を満たす係数は一意である。 -/
theorem unitCoeff_eq_of_spec (h : IsUnramifiedLocalExt k L) (i : ℕ)
    (a : ↥(higherUnitGroup L i)) (x : 𝒪[L])
    (hx : (uniformizerUp h) ^ i * x = (a : 𝒪[L]ˣ).1 - 1) :
    unitCoeff h i a = x := by
  exact mul_left_cancel₀ (pow_ne_zero i (uniformizerUp_ne_zero h))
    ((unitCoeff_spec h i a).trans hx.symm)

/-- 積の係数は二つの係数の和と高次の交差項に分解される。 -/
theorem unitCoeff_mul (h : IsUnramifiedLocalExt k L) (i : ℕ)
    (a b : ↥(higherUnitGroup L i)) :
    unitCoeff h i (a * b) = unitCoeff h i a + unitCoeff h i b +
      (uniformizerUp h) ^ i * unitCoeff h i a * unitCoeff h i b := by
  apply unitCoeff_eq_of_spec h i
  calc
    (uniformizerUp h) ^ i *
        (unitCoeff h i a + unitCoeff h i b +
          (uniformizerUp h) ^ i * unitCoeff h i a * unitCoeff h i b) =
        (uniformizerUp h) ^ i * unitCoeff h i a +
          (uniformizerUp h) ^ i * unitCoeff h i b +
          ((uniformizerUp h) ^ i * unitCoeff h i a) *
            ((uniformizerUp h) ^ i * unitCoeff h i b) := by ring
    _ = ((a : 𝒪[L]ˣ).1 - 1) + ((b : 𝒪[L]ˣ).1 - 1) +
          ((a : 𝒪[L]ˣ).1 - 1) * ((b : 𝒪[L]ˣ).1 - 1) := by
      rw [unitCoeff_spec, unitCoeff_spec]
    _ = ((a * b : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ).1 - 1 := by
      change ((a : 𝒪[L]ˣ).1 - 1) + ((b : 𝒪[L]ˣ).1 - 1) +
        ((a : 𝒪[L]ˣ).1 - 1) * ((b : 𝒪[L]ˣ).1 - 1) =
        (a : 𝒪[L]ˣ).1 * (b : 𝒪[L]ˣ).1 - 1
      ring

/-- `i ≥ 1` なら持ち上げた素元の `i` 乗は `𝓂[L]` に属する。 -/
theorem uniformizerUp_pow_mem_maximalIdeal (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) : (uniformizerUp h) ^ i ∈ maximalIdeal 𝒪[L] := by
  apply (show (maximalIdeal 𝒪[L]) ^ i ≤ maximalIdeal 𝒪[L] from by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (I := maximalIdeal 𝒪[L]) hi))
  rw [maximalIdeal_pow_eq_span_uniformizerUp_pow h i]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- 高次単数の係数を `𝓂[L]` で割り、剰余体の乗法表示へ送る写像。 -/
def gradedMap (h : IsUnramifiedLocalExt k L) (i : ℕ) :
    ↥(higherUnitGroup L i) → Multiplicative 𝓀[L] :=
  fun a => Multiplicative.ofAdd (Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i a))

/-- `i ≥ 1` では `gradedMap` が積を保つ。交差項は剰余体で消える。 -/
theorem gradedMap_mul (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i)
    (a b : ↥(higherUnitGroup L i)) :
    gradedMap h i (a * b) = gradedMap h i a * gradedMap h i b := by
  apply Multiplicative.toAdd.injective
  change Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i (a * b)) =
    Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i a) +
      Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i b)
  rw [unitCoeff_mul, map_add, map_add]
  have hcross : Ideal.Quotient.mk (maximalIdeal 𝒪[L])
      ((uniformizerUp h) ^ i * unitCoeff h i a * unitCoeff h i b) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (maximalIdeal 𝒪[L]).mul_mem_right _
      ((maximalIdeal 𝒪[L]).mul_mem_right _ (uniformizerUp_pow_mem_maximalIdeal h hi))
  rw [hcross, add_zero]

/-- `unitCoeff` は Galois 作用と可換する。 -/
theorem unitCoeff_gal (h : IsUnramifiedLocalExt k L) (i : ℕ) (σ : L ≃ₐ[k] L)
    (a : ↥(higherUnitGroup L i)) :
    unitCoeff h i (σ • a) = σ • unitCoeff h i a := by
  apply unitCoeff_eq_of_spec h i
  calc
    (uniformizerUp h) ^ i * (σ • unitCoeff h i a) =
        σ • ((uniformizerUp h) ^ i * unitCoeff h i a) := by
      rw [smul_mul', show σ • (uniformizerUp h) ^ i = (uniformizerUp h) ^ i by
        change (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ)
          ((uniformizerUp h) ^ i) = (uniformizerUp h) ^ i
        rw [map_pow, show (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ)
          (uniformizerUp h) = uniformizerUp h from uniformizerUp_fixed h σ]]
    _ = σ • ((a : 𝒪[L]ˣ).1 - 1) := by rw [unitCoeff_spec]
    _ = ((σ • (a : 𝒪[L]ˣ) : 𝒪[L]ˣ) : 𝒪[L]) - 1 := by
      simp only [smul_sub, smul_one]
      rfl

/-- `gradedMap` は剰余体上の Galois 作用に関して同変である。 -/
theorem gradedMap_gal (h : IsUnramifiedLocalExt k L) (i : ℕ) (σ : L ≃ₐ[k] L)
    (a : ↥(higherUnitGroup L i)) :
    gradedMap h i (σ • a) = Multiplicative.ofAdd
      (residueGalHom k L σ (Multiplicative.toAdd (gradedMap h i a))) := by
  apply Multiplicative.toAdd.injective
  change Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i (σ • a)) =
    residueGalHom k L σ
      (Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i a))
  rw [unitCoeff_gal]
  rfl

/-- `i ≥ 1` なら `1 + uniformizerUp h ^ i * x` は整数環の単数である。 -/
theorem isUnit_one_add_uniformizerUp_pow_mul (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) (x : 𝒪[L]) :
    IsUnit (1 + (uniformizerUp h) ^ i * x) := by
  have hx : -((uniformizerUp h) ^ i * x) ∈ maximalIdeal 𝒪[L] :=
    (maximalIdeal 𝒪[L]).neg_mem <|
      (maximalIdeal 𝒪[L]).mul_mem_right x (uniformizerUp_pow_mem_maximalIdeal h hi)
  have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    (-((uniformizerUp h) ^ i * x)) ((IsLocalRing.mem_maximalIdeal _).mp hx)
  simpa using hu

/-- `1 + uniformizerUp h ^ i * x` を値に持つ整数環の単数。 -/
def oneAddUniformizerUnit (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i)
    (x : 𝒪[L]) : 𝒪[L]ˣ :=
  Classical.choose (isUnit_one_add_uniformizerUp_pow_mul h hi x)

/-- `oneAddUniformizerUnit` の整数環への coercion はその定義式に一致する。 -/
@[simp] theorem coe_oneAddUniformizerUnit (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) (x : 𝒪[L]) :
    (oneAddUniformizerUnit h hi x : 𝒪[L]) = 1 + (uniformizerUp h) ^ i * x :=
  Classical.choose_spec (isUnit_one_add_uniformizerUp_pow_mul h hi x)

/-- `1 + uniformizerUp h ^ i * x` を第 `i` 高次単数群の元として束ねる。 -/
def oneAddHigherUnit (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i)
    (x : 𝒪[L]) : ↥(higherUnitGroup L i) :=
  ⟨oneAddUniformizerUnit h hi x, by
    change (oneAddUniformizerUnit h hi x : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ i
    rw [coe_oneAddUniformizerUnit, add_sub_cancel_left]
    rw [maximalIdeal_pow_eq_span_uniformizerUp_pow h i, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _⟩

/-- `oneAddHigherUnit` の係数は元の `x` に戻る。 -/
@[simp] theorem unitCoeff_oneAddHigherUnit (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) (x : 𝒪[L]) :
    unitCoeff h i (oneAddHigherUnit h hi x) = x := by
  apply unitCoeff_eq_of_spec h i
  rw [show ((oneAddHigherUnit h hi x : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ).1 =
    1 + (uniformizerUp h) ^ i * x from coe_oneAddUniformizerUnit h hi x]
  ring

/-- `i ≥ 1` では `gradedMap` は剰余体へ全射である。 -/
theorem gradedMap_surjective (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i) :
    Function.Surjective (gradedMap h i) := by
  intro z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd z)
  refine ⟨oneAddHigherUnit h hi x, ?_⟩
  apply Multiplicative.toAdd.injective
  change Ideal.Quotient.mk (maximalIdeal 𝒪[L])
      (unitCoeff h i (oneAddHigherUnit h hi x)) =
    Multiplicative.toAdd z
  rw [unitCoeff_oneAddHigherUnit, hx]
  rfl

/-- 係数が `𝓂[L]` に属することは、単数が次の filtration 段に属することと同値である。 -/
theorem unitCoeff_mem_maximalIdeal_iff (h : IsUnramifiedLocalExt k L) (i : ℕ)
    (a : ↥(higherUnitGroup L i)) :
    unitCoeff h i a ∈ maximalIdeal 𝒪[L] ↔
      (a : 𝒪[L]ˣ).1 - 1 ∈ (maximalIdeal 𝒪[L]) ^ (i + 1) := by
  constructor
  · intro ha
    rw [maximalIdeal_eq_span_uniformizerUp h,
      Ideal.mem_span_singleton] at ha
    obtain ⟨x, hx⟩ := ha
    rw [maximalIdeal_pow_eq_span_uniformizerUp_pow h (i + 1),
      Ideal.mem_span_singleton]
    refine ⟨x, ?_⟩
    rw [← unitCoeff_spec h i a, hx]
    ring
  · intro ha
    rw [maximalIdeal_pow_eq_span_uniformizerUp_pow h (i + 1),
      Ideal.mem_span_singleton] at ha
    obtain ⟨x, hx⟩ := ha
    have hcancel : unitCoeff h i a = uniformizerUp h * x := by
      apply mul_left_cancel₀ (pow_ne_zero i (uniformizerUp_ne_zero h))
      rw [unitCoeff_spec, hx]
      ring
    rw [maximalIdeal_eq_span_uniformizerUp h,
      Ideal.mem_span_singleton]
    exact ⟨x, hcancel⟩

/-- `gradedMap` の核は第 `i + 1` 高次単数群である。 -/
theorem gradedMap_eq_one_iff (h : IsUnramifiedLocalExt k L) (i : ℕ)
    (a : ↥(higherUnitGroup L i)) :
    gradedMap h i a = 1 ↔
      (a : 𝒪[L]ˣ).1 - 1 ∈ (maximalIdeal 𝒪[L]) ^ (i + 1) := by
  rw [← unitCoeff_mem_maximalIdeal_iff h i a]
  constructor
  · intro ha
    have hz := congrArg Multiplicative.toAdd ha
    change Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i a) = 0 at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  · intro ha
    apply Multiplicative.toAdd.injective
    change Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

/-- 単位元の `unitCoeff` はゼロである。 -/
theorem unitCoeff_one (h : IsUnramifiedLocalExt k L) (i : ℕ) :
    unitCoeff h i (1 : ↥(higherUnitGroup L i)) = 0 := by
  apply unitCoeff_eq_of_spec h i
  simp

/-- `gradedMap` を乗法準同型として束ねる。 -/
def gradedMonoidHom (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i) :
    ↥(higherUnitGroup L i) →* Multiplicative 𝓀[L] where
  toFun := gradedMap h i
  map_one' := by
    apply Multiplicative.toAdd.injective
    change Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (unitCoeff h i 1) = 0
    rw [unitCoeff_one, map_zero]
  map_mul' := gradedMap_mul h hi

/-- `gradedMonoidHom` を加法化した準同型。 -/
def gradedAddHom (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i) :
    Additive ↥(higherUnitGroup L i) →+ 𝓀[L] :=
  (gradedMonoidHom h hi).toAdditive

/-- `gradedAddHom` を `ℤ`-線形写像として束ねる。 -/
def gradedLinearMap (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i) :
    Additive ↥(higherUnitGroup L i) →ₗ[ℤ] 𝓀[L] :=
  (gradedAddHom h hi).toIntLinearMap

/-- The additive `ℤ`-representation associated to the multiplicative group `U⁽ⁱ⁾`. -/
abbrev higherUnitRep (k L : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [ValuativeExtension k L] (i : ℕ) : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.ofMulDistribMulAction (L ≃ₐ[k] L) ↥(higherUnitGroup L i)

/-- The additive residue-field representation, pulled back along `residueGalHom`. -/
abbrev galResidueAddRep (k L : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [ValuativeExtension k L] : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.res (residueGalHom k L) (Rep.ofAlgebraAut 𝓀[k] 𝓀[L])

/-- The multiplicative residue-field representation, pulled back along `residueGalHom`. -/
abbrev galResidueUnitsRep (k L : Type u) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] :
    Rep ℤ (L ≃ₐ[k] L) :=
  Rep.res (residueGalHom k L) (Rep.ofAlgebraAutOnUnits 𝓀[k] 𝓀[L])

/-- On universe-zero local fields, `galResidueAddRep` is the `ℤ`-linear restriction of
`ResidueCohomology.residueAddRep`, with the group action pulled back along `residueGalHom`. -/
theorem galResidueAddRep_rho_apply_eq_residueAddRep
    {k₀ L₀ : Type}
    [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀]
    [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀]
    [Algebra k₀ L₀] [FiniteDimensional k₀ L₀] [IsGalois k₀ L₀]
    [ValuativeExtension k₀ L₀] (σ : L₀ ≃ₐ[k₀] L₀) (x : 𝓀[L₀]) :
    (galResidueAddRep k₀ L₀).ρ σ x =
      (ResidueCohomology.residueAddRep (F := 𝓀[k₀]) (F' := 𝓀[L₀])).ρ
        (residueGalHom k₀ L₀ σ) x :=
  rfl

/-- On universe-zero local fields, `galResidueUnitsRep` is the pullback of
`ResidueCohomology.residueUnitsRep` along `residueGalHom`. -/
theorem galResidueUnitsRep_rho_apply_eq_residueUnitsRep
    {k₀ L₀ : Type}
    [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀]
    [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀]
    [Algebra k₀ L₀] [FiniteDimensional k₀ L₀] [IsGalois k₀ L₀]
    [ValuativeExtension k₀ L₀] (σ : L₀ ≃ₐ[k₀] L₀) (x : Additive 𝓀[L₀]ˣ) :
    (galResidueUnitsRep k₀ L₀).ρ σ x =
      (ResidueCohomology.residueUnitsRep (F := 𝓀[k₀]) (F' := 𝓀[L₀])).ρ
        (residueGalHom k₀ L₀ σ) x :=
  rfl

/-- 次数付き線形写像を高次単数表現から剰余加法表現への射として束ねる。 -/
def gradedRepHom (h : IsUnramifiedLocalExt k L) {i : ℕ} (hi : 1 ≤ i) :
    higherUnitRep k L i ⟶ galResidueAddRep k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRep k L i).ρ (galResidueAddRep k L).ρ (gradedLinearMap h hi) (by
      intro σ a
      exact congrArg Multiplicative.toAdd (gradedMap_gal h i σ (Additive.toMul a)))

/-- 高次単数群の包含を Galois 表現の射として束ねる。 -/
def higherUnitInclRepHom (k L : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    [ValuativeExtension k L] (i : ℕ) : higherUnitRep k L (i + 1) ⟶ higherUnitRep k L i :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRep k L (i + 1)).ρ (higherUnitRep k L i).ρ
    (higherUnitInclLinearMap L i) (by intro σ a; rfl)

/-- `gradedLinearMap` がゼロとなることは、元が次の filtration 段に属することと同値である。 -/
theorem gradedLinearMap_eq_zero_iff (h : IsUnramifiedLocalExt k L) {i : ℕ}
    (hi : 1 ≤ i) (a : Additive ↥(higherUnitGroup L i)) :
    gradedLinearMap h hi a = 0 ↔
      ((Additive.toMul a : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ).1 - 1 ∈
        (maximalIdeal 𝒪[L]) ^ (i + 1) := by
  rw [← gradedMap_eq_one_iff h i (Additive.toMul a)]
  constructor
  · intro ha
    apply Multiplicative.toAdd.injective
    exact ha
  · intro ha
    exact congrArg Multiplicative.toAdd ha

/-- `gradedLinearMap` の核は次段からの包含写像の像に等しい。 -/
theorem gradedLinearMap_ker_eq_range_incl (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) :
    LinearMap.ker (gradedLinearMap h hi) = LinearMap.range (higherUnitInclLinearMap L i) := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro ha
    have hnext := (gradedLinearMap_eq_zero_iff h hi a).mp ha
    let b : Additive ↥(higherUnitGroup L (i + 1)) :=
      Additive.ofMul ⟨((Additive.toMul a : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ), hnext⟩
    refine ⟨b, ?_⟩
    apply Additive.toMul.injective
    rfl
  · rintro ⟨b, rfl⟩
    apply (gradedLinearMap_eq_zero_iff h hi _).mpr
    exact (Additive.toMul b).2

/-- 次段の像 `higherUnitNextSubmodule` は Galois 作用で安定である。 -/
theorem higherUnitNextSubmodule_stable (k L : Type u) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] (i : ℕ) :
    ∀ σ, higherUnitNextSubmodule L i ≤
      (higherUnitNextSubmodule L i).comap ((higherUnitRep k L i).ρ σ) := by
  intro σ a ha
  obtain ⟨b, rfl⟩ := ha
  refine ⟨(higherUnitRep k L (i + 1)).ρ σ b, ?_⟩
  rfl

/-- The quotient representation `U⁽ⁱ⁾/U⁽ⁱ⁺¹⁾`; the denominator is the range of inclusion. -/
abbrev higherUnitQuotientRep (k L : Type u) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] (i : ℕ) :
    Rep ℤ (L ≃ₐ[k] L) :=
  Rep.quotient (higherUnitRep k L i) (higherUnitNextSubmodule L i)
    (higherUnitNextSubmodule_stable k L i)

/-- `U⁽ⁱ⁾/U⁽ⁱ⁺¹⁾` と剰余体加法群の `ℤ`-線形同値。 -/
def higherUnitGradedLinearEquiv (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) :
    (Additive ↥(higherUnitGroup L i) ⧸ higherUnitNextSubmodule L i) ≃ₗ[ℤ] 𝓀[L] :=
  (Submodule.quotEquivOfEq (higherUnitNextSubmodule L i)
      (LinearMap.ker (gradedLinearMap h hi))
      (gradedLinearMap_ker_eq_range_incl h hi).symm).trans
    ((gradedLinearMap h hi).quotKerEquivOfSurjective <| by
      intro z
      obtain ⟨a, ha⟩ := gradedMap_surjective h hi (Multiplicative.ofAdd z)
      exact ⟨Additive.ofMul a, congrArg Multiplicative.toAdd ha⟩)

/-- `higherUnitGradedLinearEquiv` を Galois 作用と可換する表現同値として束ねる。 -/
def higherUnitGradedRepEquiv (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) :
    Representation.Equiv (higherUnitQuotientRep k L i).ρ (galResidueAddRep k L).ρ :=
  Representation.Equiv.mk (higherUnitGradedLinearEquiv h hi) (by
    intro σ
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      change higherUnitGradedLinearEquiv h hi
          (Submodule.Quotient.mk ((higherUnitRep k L i).ρ σ a)) =
        (galResidueAddRep k L).ρ σ
          (higherUnitGradedLinearEquiv h hi (Submodule.Quotient.mk a))
      simp only [higherUnitGradedLinearEquiv]
      exact DFunLike.congr_fun ((gradedRepHom h hi).hom.2 σ) a)

/-- The Gal-equivariant graded isomorphism `U⁽ⁱ⁾/U⁽ⁱ⁺¹⁾ ≅ 𝓀[L]⁺`. -/
def higherUnitGradedRepIso (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) :
    higherUnitQuotientRep k L i ≅ galResidueAddRep k L :=
  Rep.mkIso (higherUnitGradedRepEquiv h hi)

/-- The representation short complex `0 → U⁽ⁱ⁺¹⁾ → U⁽ⁱ⁾ → 𝓀[L]⁺ → 0`. -/
def higherUnitShortComplex (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) : ShortComplex (Rep ℤ (L ≃ₐ[k] L)) :=
  ShortComplex.mk (higherUnitInclRepHom k L i) (gradedRepHom h hi) (by
    ext a
    apply (gradedLinearMap_eq_zero_iff h hi _).mpr
    exact (Additive.toMul a).2)

/-- 次数付き写像の核の元は次段の高次単数から持ち上がる。 -/
theorem higherUnitShortComplex_exact_hyp (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) :
    ∀ a : Additive ↥(higherUnitGroup L i), gradedRepHom h hi a = 0 →
      ∃ b : Additive ↥(higherUnitGroup L (i + 1)), higherUnitInclRepHom k L i b = a := by
  intro a ha
  have hnext := (gradedLinearMap_eq_zero_iff h hi a).mp ha
  refine ⟨Additive.ofMul ⟨((Additive.toMul a : ↥(higherUnitGroup L i)) : 𝒪[L]ˣ), hnext⟩, ?_⟩
  apply Additive.toMul.injective
  rfl

/-- The higher-unit short complex is short exact for every `i ≥ 1`. -/
theorem higherUnitShortComplex_shortExact (h : IsUnramifiedLocalExt k L)
    {i : ℕ} (hi : 1 ≤ i) : (higherUnitShortComplex h hi).ShortExact where
  exact := rep_shortComplex_exact (higherUnitShortComplex h hi)
    (higherUnitShortComplex_exact_hyp h hi)
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    change higherUnitInclLinearMap L i a = higherUnitInclLinearMap L i b at hab
    have hab' : Additive.toMul (higherUnitInclLinearMap L i a) =
        Additive.toMul (higherUnitInclLinearMap L i b) :=
      congrArg (fun x : Additive ↥(higherUnitGroup L i) => Additive.toMul x) hab
    have hv : ((Additive.toMul (higherUnitInclLinearMap L i a) :
        ↥(higherUnitGroup L i)) : 𝒪[L]ˣ) =
        ((Additive.toMul (higherUnitInclLinearMap L i b) :
          ↥(higherUnitGroup L i)) : 𝒪[L]ˣ) := congrArg Subtype.val hab'
    apply Additive.toMul.injective
    apply Subtype.ext
    change (((Additive.toMul a : ↥(higherUnitGroup L (i + 1))) : 𝒪[L]ˣ)) =
      ((Additive.toMul b : ↥(higherUnitGroup L (i + 1))) : 𝒪[L]ˣ)
    exact hv
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro z
    obtain ⟨a, ha⟩ := gradedMap_surjective h hi (Multiplicative.ofAdd z)
    exact ⟨Additive.ofMul a, congrArg Multiplicative.toAdd ha⟩

/-! ## The unit-filtration short exact sequence -/

/-- The principal-unit subgroup agrees with the first higher-unit subgroup. -/
theorem principalUnits_eq_higherUnitGroup_one :
    principalUnits L = higherUnitGroup L 1 := by
  ext u
  rw [principalUnits, Subgroup.mem_map_equiv, Subgroup.mem_comap,
    ValuationSubring.mem_principalUnitGroup_iff]
  change (valuationSubringOf L).valuation (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1) < 1 ↔
    (u : 𝒪[L]) - 1 ∈ (maximalIdeal 𝒪[L]) ^ 1
  rw [pow_one]
  rw [show ((valuationSubringOf L).valuation (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1) < 1) ↔
      (valuation L ((((u : 𝒪[L]ˣ) : 𝒪[L]) - 1 : 𝒪[L]) : L) < 1) from
    (Valuation.isEquiv_iff_val_lt_one.mp
      (Valuation.isEquiv_valuation_valuationSubring (valuation L))).symm]
  exact (Valuation.mem_maximalIdeal_iff (v := valuation L)).symm

/-- Reduction modulo the maximal ideal on integer units, constructed from
`residueUnitsEquiv`. -/
def integerUnitsResidueMonoidHom : 𝒪[L]ˣ →* 𝓀[L]ˣ :=
  (residueUnitsEquiv L).toMonoidHom.comp (QuotientGroup.mk' (principalUnits L))

/-- Reduction modulo the maximal ideal is surjective on integer units. -/
theorem integerUnitsResidueMonoidHom_surjective :
    Function.Surjective (integerUnitsResidueMonoidHom (L := L)) :=
  (residueUnitsEquiv L).surjective.comp (QuotientGroup.mk'_surjective (principalUnits L))

/-- The kernel of reduction on integer units is the first higher-unit subgroup. -/
theorem integerUnitsResidueMonoidHom_ker :
    (integerUnitsResidueMonoidHom (L := L)).ker = higherUnitGroup L 1 := by
  rw [← principalUnits_eq_higherUnitGroup_one (L := L)]
  ext u
  simp [integerUnitsResidueMonoidHom]

/-- The quotient-based reduction map is the canonical residue map on underlying values. -/
theorem integerUnitsResidueMonoidHom_apply (u : 𝒪[L]ˣ) :
    ((integerUnitsResidueMonoidHom u : 𝓀[L]ˣ) : 𝓀[L]) =
      IsLocalRing.residue 𝒪[L] (u : 𝒪[L]) := by
  rfl

/-- Reduction on integer units, regarded as an additive homomorphism. -/
def integerUnitsResidueAddHom : Additive 𝒪[L]ˣ →+ Additive 𝓀[L]ˣ :=
  (integerUnitsResidueMonoidHom (L := L)).toAdditive

/-- Reduction on integer units, regarded as a `ℤ`-linear map. -/
def integerUnitsResidueLinearMap : Additive 𝒪[L]ˣ →ₗ[ℤ] Additive 𝓀[L]ˣ :=
  (integerUnitsResidueAddHom (L := L)).toIntLinearMap

/-- The Gal-equivariant reduction morphism from integer units to residue-field units. -/
def integerUnitsResidueRepHom : galIntegerUnits k L ⟶ galResidueUnitsRep k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galIntegerUnits k L).ρ (galResidueUnitsRep k L).ρ
    (integerUnitsResidueLinearMap (L := L)) (by
      intro σ a
      apply Additive.toMul.injective
      apply Units.ext
      rfl)

/-- Inclusion of the first higher-unit subgroup into all integer units. -/
def higherUnitOneInclMonoidHom : ↑(higherUnitGroup L 1) →* 𝒪[L]ˣ :=
  (higherUnitGroup L 1).subtype

/-- The first higher-unit inclusion, regarded as a `ℤ`-linear map. -/
def higherUnitOneInclLinearMap : Additive ↑(higherUnitGroup L 1) →ₗ[ℤ] Additive 𝒪[L]ˣ :=
  (higherUnitOneInclMonoidHom (L := L)).toAdditive.toIntLinearMap

/-- The Gal-equivariant inclusion of first higher units into integer units. -/
def higherUnitOneInclRepHom : higherUnitRep k L 1 ⟶ galIntegerUnits k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRep k L 1).ρ (galIntegerUnits k L).ρ
    (higherUnitOneInclLinearMap (L := L)) (by intro σ a; rfl)

/-- The representation short complex
`0 → U⁽¹⁾ → 𝒪[L]ˣ → 𝓀[L]ˣ → 0`. -/
def integerUnitsResidueShortComplex : ShortComplex (Rep ℤ (L ≃ₐ[k] L)) :=
  ShortComplex.mk (higherUnitOneInclRepHom (k := k) (L := L))
    (integerUnitsResidueRepHom (k := k) (L := L)) (by
      ext a
      change integerUnitsResidueLinearMap (L := L)
        (higherUnitOneInclLinearMap (L := L) a) = 0
      apply Additive.toMul.injective
      change integerUnitsResidueMonoidHom
        ((Additive.toMul a : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) = 1
      exact MonoidHom.mem_ker.mp (by
        rw [integerUnitsResidueMonoidHom_ker]
        exact (Additive.toMul a).2))

/-- Every integer unit in the kernel of reduction lifts from the first higher-unit group. -/
theorem integerUnitsResidueShortComplex_exact_hyp :
    ∀ a : Additive 𝒪[L]ˣ, integerUnitsResidueRepHom (k := k) (L := L) a = 0 →
      ∃ b : Additive ↑(higherUnitGroup L 1),
        higherUnitOneInclRepHom (k := k) (L := L) b = a := by
  intro a ha
  change integerUnitsResidueLinearMap (L := L) a = 0 at ha
  have hker : Additive.toMul a ∈ (integerUnitsResidueMonoidHom (L := L)).ker := by
    rw [MonoidHom.mem_ker]
    exact congrArg Additive.toMul ha
  have hU : Additive.toMul a ∈ higherUnitGroup L 1 := by
    rw [← integerUnitsResidueMonoidHom_ker (L := L)]
    exact hker
  refine ⟨Additive.ofMul ⟨Additive.toMul a, hU⟩, ?_⟩
  apply Additive.toMul.injective
  rfl

/-- The unit-filtration short complex is short exact. -/
theorem integerUnitsResidueShortComplex_shortExact :
    (integerUnitsResidueShortComplex (k := k) (L := L)).ShortExact where
  exact := rep_shortComplex_exact (integerUnitsResidueShortComplex (k := k) (L := L))
    (integerUnitsResidueShortComplex_exact_hyp (k := k) (L := L))
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul hab
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro z
    obtain ⟨u, hu⟩ := integerUnitsResidueMonoidHom_surjective (L := L) (Additive.toMul z)
    exact ⟨Additive.ofMul u, Additive.toMul.injective hu⟩

/-! ## Vanishing for residue-field units over `Gal(L/k)` -/

/-- For an unramified extension, positive-degree Tate cohomology of residue-field units
vanishes after transport from `Gal(𝓀[L]/𝓀[k])` to `Gal(L/k)`. -/
theorem isZero_tate_galResidueUnits
    {k₀ L₀ : Type}
    [Field k₀] [ValuativeRel k₀] [TopologicalSpace k₀] [IsNonarchimedeanLocalField k₀]
    [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀]
    [Algebra k₀ L₀] [FiniteDimensional k₀ L₀] [IsGalois k₀ L₀]
    [ValuativeExtension k₀ L₀]
    (h : IsUnramifiedLocalExt k₀ L₀) (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (galResidueUnitsRep k₀ L₀) n) := by
  let A : Rep ℤ (𝓀[L₀] ≃ₐ[𝓀[k₀]] 𝓀[L₀]) :=
    ResidueCohomology.residueUnitsRep (F := 𝓀[k₀]) (F' := 𝓀[L₀])
  let M : Rep ℤ (L₀ ≃ₐ[k₀] L₀) := Rep.res (residueGalHom k₀ L₀) A
  have hA : IsZero (tateCohomology A n) :=
    ResidueCohomology.isZero_tate_residueUnits n
  have hAGC : IsZero (groupCohomology A n) :=
    hA.of_iso ((TateCohomology.isoGroupCohomology
      (R := ℤ) (G := 𝓀[L₀] ≃ₐ[𝓀[k₀]] 𝓀[L₀]) n).app A).symm
  have hMGC : IsZero (groupCohomology M n) :=
    hAGC.of_iso (groupCohomology.mapIso
      (A := A) (B := M) (residueGalEquiv k₀ L₀ h)
      (LinearEquiv.refl ℤ (Additive 𝓀[L₀]ˣ)) (by intro σ; rfl) n)
  have hM : IsZero (tateCohomology M n) :=
    hMGC.of_iso ((TateCohomology.isoGroupCohomology
      (R := ℤ) (G := L₀ ≃ₐ[k₀] L₀) n).app M)
  exact hM

end LocalFieldBasics
