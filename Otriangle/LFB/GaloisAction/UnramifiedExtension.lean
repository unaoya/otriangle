import Otriangle.LFB.Auxiliary.AbelianGaloisAux
import Otriangle.LFB.GaloisAction.GaloisLocalExtension
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# WP5 不分岐拡大の語彙（CP5-2）

有限 Galois 局所拡大 `L/k`（`k`, `L` はともに非アルキメデス局所体）に対する**不分岐**の語彙。

## 主結果

- **不変環 glue（native・diamond 回避）**: `isInvariant_gal`（`Algebra.IsInvariant 𝒪[k] 𝒪[L] Gal(L/k)`）・
  `smulCommClass_gal`。mathlib の `Algebra.isInvariant_of_isGalois` は
  `IsIntegralClosure.MulSemiringAction` で不変性を返し、器の `galMulSemiringAction` と
  **構造・元レベル両方で非 defeq**（＋CommSemiring subring diamond）。これを避け、`L^Gal = k`
  （`IsGalois.mem_bot_iff_fixed`）＋付値両立から **native に** 供給することで、以降 mathlib の
  ideal-theoretic 機械（`Ideal.Quotient.stabilizerHom` 系・作用 polymorphic）を器の付値作用で駆動する
  （技法バンク #19）。

- **剰余体 Galois 準同型**: `residueGalHom : Gal(L/k) →* Gal(𝓀[L]/𝓀[k])`（分解群 = 全体・
  `stabilizerHom` 経由）・`residueGalHom_surjective`（**不分岐不要**）・
  `residueGalHom_tower`（有限 Galois 塔で restriction と可換）。

- **不分岐語彙**: `IsUnramifiedLocalExt k L := finrank 𝓀[k] 𝓀[L] = finrank k L`。
  不分岐 ⇒ `residueGalHom` 単射（濃度比較）⇒ `residueGalEquiv : Gal(L/k) ≃* Gal(𝓀[L]/𝓀[k])`。

- **巡回性・Frobenius**: `isCyclic_of_unramified`（有限体剰余 Gal の巡回性を equiv で引き戻し）・
  `arithFrobenius`（剰余 Frobenius `x ↦ x^q` の引き戻し・生成元）・`orderOf_arithFrobenius`。

- **v1 不分岐 reciprocity**: `recipUnramified`（`x ↦ Frob ^ ordHom(x)` の代数的
  `MonoidHom`；連続性は v1 のスコープ外）。

## CP5-4/5-5 がどう import するか

`import Otriangle.LFB.UnramifiedExtension`（＋`open scoped Pointwise`・**同一 universe**）:

- **CP5-4（不分岐コホ消滅）**: `isCyclic_of_unramified h`（＝`IsCyclic Gal(L/k)`）を
  `Homological/FiniteCyclic` の Tate 周期性へ。`residueGalEquiv k L h` で剰余体コホを Gal(L/k) 側へ引き戻す。
  `Module.Finite 𝓀[k] 𝓀[L]`・`IsGalois 𝓀[k] 𝓀[L]` は mathlib free。
- **CP5-5（inv_K）**: `arithFrobenius k L h`（生成元）で ℤ/n 正規化。
  `residueGalEquiv_arithFrobenius`（剰余側像 = `x ↦ x^q`）が正規化の土台。
  `ordHom` 符号 π↦−1（器）→ CP5-5 で古典 ord（π↦+1）へ符号合成。
-/

open ValuativeRel CategoryTheory
open scoped ValuativeRel Pointwise

noncomputable section

namespace LocalFieldBasics

universe u
variable {k L : Type u}
  [Field k] [ValuativeRel k]
  [Field L] [ValuativeRel L]
  [Algebra k L] [ValuativeExtension k L]

/-! ## native glue: SMulCommClass・Algebra.IsInvariant（diamond 回避・技法バンク #19） -/

variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional k L] [IsGalois k L]

/-- `Gal(L/k)` は `𝒪[k]`-作用と可換（`σ` は `k`-代数自己同型）。 -/
instance smulCommClass_gal : SMulCommClass (L ≃ₐ[k] L) 𝒪[k] 𝒪[L] :=
  smulCommClassOfStable 𝒪[L] (fun a : 𝒪[k] ↦ (a : k))
    (fun a b ↦ by rw [Algebra.smul_def]; rfl)
    (fun σ _ hx ↦ algEquiv_mem_integer σ hx)

/-- **`𝒪[k]` は `Gal(L/k)` 不変環**（`L^Gal = k`＋付値）。**`isInvariant_of_isGalois` を使わず**
native に供給し、器の `galMulSemiringAction` と mathlib の `IsIntegralClosure.MulSemiringAction` の
diamond を回避する（技法バンク #19）。 -/
instance isInvariant_gal : Algebra.IsInvariant 𝒪[k] 𝒪[L] (L ≃ₐ[k] L) where
  isInvariant b hb := by
    have hfix : ∀ φ : L ≃ₐ[k] L, φ (b : L) = (b : L) := fun φ => congrArg Subtype.val (hb φ)
    have hmem : (b : L) ∈ (⊥ : IntermediateField k L) :=
      (IsGalois.mem_bot_iff_fixed (b : L)).mpr hfix
    rw [IntermediateField.mem_bot] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hb1 : valuation L (algebraMap k L x) ≤ 1 := by
      rw [hx]; exact (Valuation.mem_integer_iff _ _).mp b.2
    exact ⟨⟨x, (Valuation.mem_integer_iff _ _).mpr (valuation_le_one_of_algebraMap hb1)⟩,
      Subtype.ext hx⟩

/-! ## 惰性群・剰余体 Galois 準同型 -/

/-- `σ ∈ Gal(L/k)` は `𝒪[L]` の極大 ideal を保存（局所環の極大 ideal は一意）。 -/
theorem algEquiv_smul_maximalIdeal (σ : L ≃ₐ[k] L) :
    σ • (IsLocalRing.maximalIdeal 𝒪[L]) = IsLocalRing.maximalIdeal 𝒪[L] := by
  rw [Ideal.pointwise_smul_def]
  have hbij : Function.Bijective (MulSemiringAction.toRingHom (L ≃ₐ[k] L) 𝒪[L] σ) :=
    (MulSemiringAction.toRingAut (L ≃ₐ[k] L) 𝒪[L] σ).bijective
  exact IsLocalRing.eq_maximalIdeal
    ((Ideal.isMaximal_map_iff_of_bijective _ hbij).mpr (IsLocalRing.maximalIdeal.isMaximal _))

/-- **分解群 = 全体**（付値・極大 ideal 保存ゆえ全 `σ` が `𝓂[L]` を安定化）。 -/
theorem stabilizer_maximalIdeal_eq_top :
    MulAction.stabilizer (L ≃ₐ[k] L) (IsLocalRing.maximalIdeal 𝒪[L]) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  rw [MulAction.mem_stabilizer_iff]
  exact algEquiv_smul_maximalIdeal σ

/-- `Gal(L/k) ≃* stabilizer`（分解群 = 全体）。 -/
def galEquivStabilizer :
    (L ≃ₐ[k] L) ≃* MulAction.stabilizer (L ≃ₐ[k] L) (IsLocalRing.maximalIdeal 𝒪[L]) :=
  ((MulEquiv.subgroupCongr stabilizer_maximalIdeal_eq_top).trans Subgroup.topEquiv).symm

variable (k L) in
/-- **剰余体 Galois 準同型** `Gal(L/k) →* Gal(𝓀[L]/𝓀[k])`。
mathlib の ideal-theoretic `stabilizerHom`（器の付値作用 polymorphic に消費）＋分解群 = 全体。 -/
def residueGalHom : (L ≃ₐ[k] L) →* (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
  (Ideal.Quotient.stabilizerHom (IsLocalRing.maximalIdeal 𝒪[L])
    (IsLocalRing.maximalIdeal 𝒪[k]) (L ≃ₐ[k] L)).comp galEquivStabilizer.toMonoidHom

/-- **剰余体 Galois 準同型は全射**（不分岐不要・`stabilizerHom_surjective`）。 -/
theorem residueGalHom_surjective : Function.Surjective (residueGalHom k L) :=
  (Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[k] L)
    (IsLocalRing.maximalIdeal 𝒪[k]) (IsLocalRing.maximalIdeal 𝒪[L])).comp
    galEquivStabilizer.surjective

section ResidueTower

variable {M : Type u}
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
  [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]

/-- In a finite Galois tower `k ⊆ L ⊆ M`, passing an automorphism to the residue field commutes
with restriction from `M` to `L`.  The assumptions over `k` determine the compatible valuation on
`L ⊆ M`; the proof constructs that compatibility from the integral-closure descriptions of the
integer rings. -/
theorem residueGalHom_tower :
    ∃ restriction : (M ≃ₐ[k] M) →* (L ≃ₐ[k] L),
      ∃ residueRestriction : (𝓀[M] ≃ₐ[𝓀[k]] 𝓀[M]) →* (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]),
        residueRestriction.comp (residueGalHom k M) =
          (residueGalHom k L).comp restriction := by
  have isIntegral_map_iff (x : L) :
      IsIntegral 𝒪[k] (algebraMap L M x) ↔ IsIntegral 𝒪[k] x := by
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      apply (algebraMap L M).injective
      rw [map_zero, Polynomial.hom_eval₂]
      simpa only [IsScalarTower.algebraMap_eq 𝒪[k] L M] using hpx
    · intro hx
      exact hx.map (IsScalarTower.toAlgHom k L M)
  have algebraMap_mem_integer_iff (x : L) :
      algebraMap L M x ∈ 𝒪[M] ↔ x ∈ 𝒪[L] := by
    rw [← integralClosure_eq_integer k M, ← integralClosure_eq_integer k L]
    exact isIntegral_map_iff x
  letI : ValuativeExtension L M :=
    ⟨fun a b ↦ by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [← ValuativeRel.div_vle_one_iff ((map_ne_zero (algebraMap L M)).mpr hb),
          ← ValuativeRel.div_vle_one_iff hb, ← map_div₀]
        rw [Valuation.Compatible.vle_iff_le (v := valuation M),
          Valuation.Compatible.vle_iff_le (v := valuation L)]
        simp only [map_one]
        have hmemM : ∀ y : M, y ∈ 𝒪[M] ↔ valuation M y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        have hmemL : ∀ y : L, y ∈ 𝒪[L] ↔ valuation L y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        rw [← hmemM, ← hmemL]
        exact algebraMap_mem_integer_iff (a / b)⟩
  letI : IsScalarTower 𝓀[k] 𝓀[L] 𝓀[M] :=
    IsScalarTower.of_algebraMap_eq' <| by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply congrArg (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]))
      apply Subtype.ext
      exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq k L M) x.1
  refine ⟨AlgEquiv.restrictNormalHom L, AlgEquiv.restrictNormalHom 𝓀[L], ?_⟩
  ext σ x
  simp only [MonoidHom.comp_apply]
  apply (algebraMap 𝓀[L] 𝓀[M]).injective
  change algebraMap 𝓀[L] 𝓀[M]
      ((residueGalHom k M σ).restrictNormal 𝓀[L] x) = _
  rw [AlgEquiv.restrictNormal_commutes]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hresM (tau : M ≃ₐ[k] M) (y : 𝒪[M]) :
      residueGalHom k M tau (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) (tau • y) := rfl
  have hresL (tau : L ≃ₐ[k] L) (y : 𝒪[L]) :
      residueGalHom k L tau (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[L]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[L]) (tau • y) := rfl
  have halg (y : 𝒪[L]) :
      algebraMap 𝓀[L] 𝓀[M]
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[L]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M])
          (algebraMap 𝒪[L] 𝒪[M] y) := rfl
  rw [halg, hresM, hresL, halg]
  apply congrArg (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]))
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ L (x : L)).symm

end ResidueTower

/-! ## 不分岐語彙 -/

variable (k L) in
/-- **不分岐**: 剰余体拡大次数 = 拡大次数。 -/
def IsUnramifiedLocalExt : Prop := Module.finrank 𝓀[k] 𝓀[L] = Module.finrank k L

/-- 不分岐 ⇒ `residueGalHom` は単射（濃度比較で核自明）。 -/
theorem residueGalHom_injective_of_unramified (h : IsUnramifiedLocalExt k L) :
    Function.Injective (residueGalHom k L) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hcard : Nat.card (L ≃ₐ[k] L) =
      Nat.card (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) * Nat.card (residueGalHom k L).ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (residueGalHom k L).ker]
    congr 1
    exact Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ residueGalHom_surjective).toEquiv
  have hG : Nat.card (L ≃ₐ[k] L) = Module.finrank k L := IsGalois.card_aut_eq_finrank k L
  have hres : Nat.card (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) = Module.finrank 𝓀[k] 𝓀[L] :=
    IsGalois.card_aut_eq_finrank 𝓀[k] 𝓀[L]
  have hpos : 0 < Nat.card (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) := Nat.card_pos
  have hker : Nat.card (residueGalHom k L).ker = 1 := by
    have heq : Nat.card (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) * Nat.card (residueGalHom k L).ker
        = Nat.card (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) * 1 := by
      rw [mul_one, ← hcard, hG, ← h, ← hres]
    exact Nat.eq_of_mul_eq_mul_left hpos heq
  exact Subgroup.eq_bot_of_card_eq _ hker

variable (k L) in
/-- **不分岐 ⇒ `Gal(L/k) ≃* Gal(𝓀[L]/𝓀[k])`**（全単射）。 -/
def residueGalEquiv (h : IsUnramifiedLocalExt k L) :
    (L ≃ₐ[k] L) ≃* (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
  MulEquiv.ofBijective (residueGalHom k L)
    ⟨residueGalHom_injective_of_unramified h, residueGalHom_surjective⟩

/-! ## IsCyclic・Frobenius 生成元 -/

/-- **不分岐 ⇒ `Gal(L/k)` は巡回**（有限体剰余 Gal の巡回性を equiv で引き戻し）。 -/
theorem isCyclic_of_unramified (h : IsUnramifiedLocalExt k L) : IsCyclic (L ≃ₐ[k] L) :=
  isCyclic_of_surjective (residueGalEquiv k L h).symm.toMonoidHom
    (residueGalEquiv k L h).symm.surjective

variable (k L) in
/-- **arithmetic Frobenius 生成元**（剰余 Frobenius `x ↦ x^q` を equiv で引き戻し）。 -/
def arithFrobenius (h : IsUnramifiedLocalExt k L) : (L ≃ₐ[k] L) :=
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  (residueGalEquiv k L h).symm (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[L])

/-- Frobenius の剰余体側像 = 剰余 Frobenius（`x ↦ x^q`）。CP5-5 の inv 正規化の土台。 -/
theorem residueGalEquiv_arithFrobenius (h : IsUnramifiedLocalExt k L) :
    letI : Fintype 𝓀[k] := Fintype.ofFinite _
    residueGalEquiv k L h (arithFrobenius k L h) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[L] :=
  (residueGalEquiv k L h).apply_symm_apply _

/-- Frobenius 生成元の位数 = 剰余体拡大次数（＝ `[L:k]`・不分岐）。 -/
theorem orderOf_arithFrobenius (h : IsUnramifiedLocalExt k L) :
    orderOf (arithFrobenius k L h) = Module.finrank 𝓀[k] 𝓀[L] := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  have key : arithFrobenius k L h =
      (residueGalEquiv k L h).symm (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[L]) := rfl
  have htransfer : orderOf ((residueGalEquiv k L h).symm
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[L]))
      = orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[L]) :=
    orderOf_injective (residueGalEquiv k L h).symm.toMonoidHom
      (residueGalEquiv k L h).symm.injective _
  rw [key, htransfer, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

variable (k) in
/-- **L4-v1 unramified reciprocity**: `x ↦ Frob ^ ordHom(x)`.

The arithmetic Frobenius of the finite residue field acts on its algebraic closure. Composing its
integer powers with the landed valuation homomorphism `ordHom` gives the algebraic unramified
reciprocity map. The sign is exactly the frozen convention of `ordHom` (a uniformizer maps to a
negative exponent); continuity is outside the v1 scope.

Multiplicativity follows from `MonoidHom.map_mul`, `Multiplicative.toAdd_mul`, and `zpow_add`. -/
noncomputable def recipUnramified [Fintype 𝓀[k]] :
    MonoidHom kˣ (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) where
  toFun x :=
    (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] (AlgebraicClosure 𝓀[k])) ^
      (Multiplicative.toAdd (ordHom k x))
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

end LocalFieldBasics

end
