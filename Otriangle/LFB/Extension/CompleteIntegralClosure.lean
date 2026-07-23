import Otriangle.LFB.Auxiliary.CommRingAux
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral

/-!
# 完備局所体の整閉包定理（WP5・CP5-1c/CP5-1c-d）

完備（Henselian）局所体 `k` の有限分離拡大 `L` において、`𝒪[k]` の `L` における整閉包
`integralClosure 𝒪[k] L` が **局所環**であること（`IsLocalRing`）、ひいては整数環
`𝒪[L]` と一致し `IsIntegralClosure 𝒪[L] 𝒪[k] L` が成り立つこと（付値延長一意性・Neukirch II.4.8）
を実証明する。

## 主結果

* `LocalFieldBasics.isLocalRing_integralClosure`（★核）: `IsLocalRing (integralClosure 𝒪[k] L)`。

## 設計

`IsAdicComplete` / `HenselianRing` / `IsLocalRing` は純代数の `Prop`（型に位相を含まない）ゆえ、
完備性到達に用いる `UniformSpace` の `letI` 装着は証明内部の合成足場に過ぎず、成果物 instance に
leak しない（no-leak 設計）。使用する generic 補題は `Auxiliary/CommRingAux` に切り出し、
深い subtype `↥(integralClosure …)` 上の instance 探索迷路を避ける。
-/

noncomputable section

/-! ## IC 固有の展開 -/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing

universe u v

/-- 付値の延長（`ValuativeExtension` から）。`Algebra 𝒪[k] 𝒪[L]` 等の instance 供給に必要。 -/
instance hasExt {k : Type u} {L : Type v} [Field k] [ValuativeRel k]
    [Field L] [ValuativeRel L] [Algebra k L] [ValuativeExtension k L] :
    (valuation k).HasExtension (valuation L) where
  val_isEquiv_comap x y := by
    rw [Valuation.comap_apply, Valuation.comap_apply, ← Valuation.Compatible.vle_iff_le,
      ← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- `algebraMap k L x ∈ 𝒪[L]` なら `x ∈ 𝒪[k]`（`ValuativeExtension` の付値両立）。 -/
theorem valuation_le_one_of_algebraMap {k : Type u} {L : Type v}
    [Field k] [ValuativeRel k] [Field L] [ValuativeRel L]
    [Algebra k L] [ValuativeExtension k L] {x : k}
    (hx : valuation L (algebraMap k L x) ≤ 1) : valuation k x ≤ 1 := by
  rw [← (valuation k).vle_one_iff]
  rw [← (valuation L).vle_one_iff] at hx
  rw [← map_one (algebraMap k L), ValuativeExtension.vle_iff_vle] at hx
  exact hx

section Scaffold

variable (k : Type u) (L : Type v)
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]

/-- scaffold b: `𝒪[k]` 上の整閉包は module-finite（engine `IsIntegralClosure.finite`・norm-free）。 -/
instance moduleFinite_integralClosure : Module.Finite 𝒪[k] (integralClosure 𝒪[k] L) :=
  IsIntegralClosure.finite 𝒪[k] k L (integralClosure 𝒪[k] L)

/-- scaffold c: 整閉包は Dedekind 整域。 -/
instance isDedekindDomain_integralClosure : IsDedekindDomain (integralClosure 𝒪[k] L) :=
  integralClosure.isDedekindDomain 𝒪[k] k L

/-- scaffold d1: 整閉包 IC は `𝒪[k]`-加群として `𝓂[k]`-進完備（generic 補題 1 ＋ `𝒪[k]` 完備）。 -/
theorem isAdicComplete_integralClosure_module :
    IsAdicComplete (maximalIdeal 𝒪[k]) (integralClosure 𝒪[k] L) := by
  letI := IsTopologicalAddGroup.rightUniformSpace k
  haveI := isUniformAddGroup_of_addCommGroup (G := k)
  haveI : IsAdicComplete (maximalIdeal 𝒪[k]) 𝒪[k] := inferInstance
  exact AdicCompletion.isAdicComplete_of_finite 𝒪[k] (integralClosure 𝒪[k] L)
    (maximalIdeal 𝒪[k])

/-- scaffold d2: IC は環として `𝓂[k]·IC`-進完備（`IsAdicComplete.map_algebraMap_iff` で加群 → 環）。 -/
theorem isAdicComplete_integralClosure_ring :
    IsAdicComplete (Ideal.map (algebraMap 𝒪[k] (integralClosure 𝒪[k] L)) (maximalIdeal 𝒪[k]))
      (integralClosure 𝒪[k] L) := by
  haveI := isAdicComplete_integralClosure_module k L
  exact (IsAdicComplete.map_algebraMap_iff (R := 𝒪[k]) (S := integralClosure 𝒪[k] L)
    (M := integralClosure 𝒪[k] L) (I := maximalIdeal 𝒪[k])).mpr this

/-- scaffold d3: IC は `𝓂[k]·IC` で Henselian（`IsAdicComplete.henselianRing`）。 -/
theorem henselianRing_integralClosure :
    HenselianRing (integralClosure 𝒪[k] L)
      (Ideal.map (algebraMap 𝒪[k] (integralClosure 𝒪[k] L)) (maximalIdeal 𝒪[k])) := by
  haveI := isAdicComplete_integralClosure_ring k L
  exact inferInstance

/-- 核 d★: **`IsLocalRing (integralClosure 𝒪[k] L)`**。
完備局所体 `k` の有限拡大 `L` において、`𝒪[k]` の整閉包 IC は局所環。
IC は `𝓂[k]·IC` で Henselian（d3）かつ整域ゆえ、`IC ⧸ 𝓂[k]·IC`（Artinian）は自明な冪等元しか持たず
（generic 補題 2 で持ち上げ・整域で自明）、局所（generic 補題 3）。`𝓂[k]·IC ≤ jacobson` ゆえ IC も局所。 -/
theorem isLocalRing_integralClosure : IsLocalRing (integralClosure 𝒪[k] L) := by
  set IC := integralClosure 𝒪[k] L with hIC
  set J : Ideal IC := Ideal.map (algebraMap 𝒪[k] IC) (maximalIdeal 𝒪[k]) with hJ
  haveI hHR : HenselianRing IC J := henselianRing_integralClosure k L
  -- 任意の極大 ideal は J を含む（J ≤ jacobson ⊥ = Ring.jacobson・Henselian/adic 完備由来）
  have hJjac : J ≤ (⊥ : Ideal IC).jacobson := hHR.jac
  have hjacle : ∀ {M : Ideal IC}, M.IsMaximal → J ≤ M := by
    intro M hM
    exact hJjac.trans (by rw [Ideal.jacobson_bot]; exact Ring.jacobson_le_of_isMaximal M)
  -- J ≠ ⊤
  obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal IC
  have hJne : J ≠ ⊤ := fun htop => hM₁.ne_top (top_le_iff.mp (htop ▸ hjacle hM₁))
  -- IC ⧸ J は残余体 κ 上 module-finite ⇒ Artinian
  letI : Algebra (ResidueField 𝒪[k]) (IC ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (p := maximalIdeal 𝒪[k]) (P := J)
      (by rw [hJ]; exact Ideal.le_comap_map)
  haveI : IsScalarTower 𝒪[k] (ResidueField 𝒪[k]) (IC ⧸ J) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite (ResidueField 𝒪[k]) (IC ⧸ J) :=
    Module.Finite.of_restrictScalars_finite 𝒪[k] (ResidueField 𝒪[k]) (IC ⧸ J)
  haveI : IsArtinianRing (IC ⧸ J) := IsArtinianRing.of_finite (ResidueField 𝒪[k]) (IC ⧸ J)
  haveI : Nontrivial (IC ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
  -- IC ⧸ J は自明 idempotent のみ（generic②で持ち上げ・IC 整域）
  have htriv : ∀ e : IC ⧸ J, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hmem : a₀ ^ 2 - a₀ ∈ J := by
      rw [sq, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero]; exact he
    obtain ⟨a, haidem, hasub⟩ := HenselianRing.exists_isIdempotentElem_lift J a₀ hmem
    rcases (IsIdempotentElem.iff_eq_zero_or_one).mp haidem with rfl | rfl
    · left
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : a₀ ∈ J := by have h := J.neg_mem hasub; simpa using h
      exact this
    · right
      rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      have h := J.neg_mem hasub; simpa [neg_sub] using h
  -- IC ⧸ J は局所（generic③）
  haveI hlocQ : IsLocalRing (IC ⧸ J) :=
    IsArtinianRing.isLocalRing_of_isIdempotentElem (A := IC ⧸ J) htriv
  -- IC も局所（極大 ideal の一意性を quotient 対応で移す）
  set M₀ : Ideal IC := (maximalIdeal (IC ⧸ J)).comap (Ideal.Quotient.mk J) with hM₀
  have hM₀max : M₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀max, ?_⟩
  intro M hM
  have hJM : J ≤ M := hjacle hM
  -- map (mk J) M は proper（M ⊔ J = M ≠ ⊤）⇒ ≤ maximalIdeal ⇒ M ≤ M₀
  have hmapne : M.map (Ideal.Quotient.mk J) ≠ ⊤ := by
    intro htop
    have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective M
    rw [htop, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_of_le_left hJM] at hcm
    exact hM.ne_top hcm.symm
  have hle : M ≤ M₀ :=
    Ideal.map_le_iff_le_comap.mp (IsLocalRing.le_maximalIdeal hmapne)
  exact hM.eq_of_le hM₀max.ne_top hle

/-! ## 主定理 e/f/g: `IsIntegralClosure 𝒪[L] 𝒪[k] L`（付値環同定） -/

/-- e の前提: IC は体でない（`𝒪[k]` の uniformizer が IC で非零非単元＝`𝓂[k]·IC ⊆ maximalIdeal`）。 -/
theorem not_isField_integralClosure : ¬ IsField (integralClosure 𝒪[k] L) := by
  set IC := integralClosure 𝒪[k] L with hIC
  haveI : IsLocalRing IC := isLocalRing_integralClosure k L
  set J : Ideal IC := Ideal.map (algebraMap 𝒪[k] IC) (maximalIdeal 𝒪[k]) with hJ
  -- J ≠ ⊤（CP5-1c-d と同じく J ≤ jacobson ≤ maximal）
  haveI hHR : HenselianRing IC J := henselianRing_integralClosure k L
  obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal IC
  have hJM₁ : J ≤ M₁ :=
    hHR.jac.trans (by rw [Ideal.jacobson_bot]; exact Ring.jacobson_le_of_isMaximal M₁)
  have hJne : J ≠ ⊤ := fun htop => hM₁.ne_top (top_le_iff.mp (htop ▸ hJM₁))
  -- uniformizer π ∈ maximalIdeal 𝒪[k], π ≠ 0
  have hmk : maximalIdeal 𝒪[k] ≠ ⊥ := IsDiscreteValuationRing.not_a_field 𝒪[k]
  obtain ⟨π, hπmem, hπne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmk
  -- algebraMap 𝒪[k] IC 単射（tower 経由：algebraMap 𝒪[k] L 単射から）
  have hinj : Function.Injective (algebraMap 𝒪[k] IC) := by
    have htower : (algebraMap IC L).comp (algebraMap 𝒪[k] IC) = algebraMap 𝒪[k] L :=
      (IsScalarTower.algebraMap_eq 𝒪[k] IC L).symm
    have hc : Function.Injective ⇑((algebraMap IC L).comp (algebraMap 𝒪[k] IC)) := by
      rw [htower]; exact FaithfulSMul.algebraMap_injective 𝒪[k] L
    rw [RingHom.coe_comp] at hc
    exact hc.of_comp
  refine (IsLocalRing.isField_iff_maximalIdeal_eq).not.mpr (fun hbot => ?_)
  have hymem : algebraMap 𝒪[k] IC π ∈ maximalIdeal IC :=
    IsLocalRing.le_maximalIdeal hJne (Ideal.mem_map_of_mem _ hπmem)
  rw [hbot, Ideal.mem_bot] at hymem
  exact hinj.ne hπne (hymem.trans (map_zero _).symm)

/-- step e: IC は離散付値環（Dedekind＋local〔CP5-1c-d〕＋¬IsField）。 -/
theorem isDiscreteValuationRing_integralClosure :
    IsDiscreteValuationRing (integralClosure 𝒪[k] L) := by
  haveI : IsLocalRing (integralClosure 𝒪[k] L) := isLocalRing_integralClosure k L
  haveI hdd : IsDedekindDomain (integralClosure 𝒪[k] L) := inferInstance
  exact ((IsDiscreteValuationRing.TFAE (integralClosure 𝒪[k] L)
    (not_isField_integralClosure k L)).out 2 0).mp hdd

end Scaffold

section ValuationRingIdentification

variable (k : Type u) (L : Type v)
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L] [Algebra.IsSeparable k L]

/-- 核 f: **`IsIntegral 𝒪[k] x ↔ x ∈ 𝒪[L]`**（付値環同定）。
easy 方向は `𝒪[L]` 整閉性（`isIntegral_iff_v_le_one`）。hard 方向は IC を `ValuationSubring L` 化し
`ValuationSubring.eq_of_le_of_ne_top`（rank-1 付値環の付値 overring 一意性＝付値延長一意性）で discharge。 -/
theorem integralClosure_eq_integer (x : L) :
    IsIntegral 𝒪[k] x ↔ x ∈ 𝒪[L] := by
  set IC := integralClosure 𝒪[k] L with hIC
  haveI : IsLocalRing IC := isLocalRing_integralClosure k L
  haveI : IsDiscreteValuationRing IC := isDiscreteValuationRing_integralClosure k L
  haveI : IsFractionRing IC L := IsIntegralClosure.isFractionRing_of_finite_extension 𝒪[k] k L IC
  haveI : ValuationRing IC := inferInstance
  haveI : Ring.KrullDimLE 1 IC := inferInstance
  have hv : (ValuativeRel.valuation L).Integers 𝒪[L] := Valuation.integer.integers _
  -- easy 方向（∀ z）: IsIntegral 𝒪[k] z → z ∈ 𝒪[L]
  have easy : ∀ z : L, IsIntegral 𝒪[k] z → z ∈ 𝒪[L] := by
    intro z hz
    have hzL : IsIntegral 𝒪[L] z := hz.tower_top
    exact (Valuation.mem_integer_iff _ _).mpr (hv.isIntegral_iff_v_le_one.mp hzL)
  -- ValuationSubring A (from IC) と B (from valuation L)
  set A := (ValuationRing.valuation IC L).valuationSubring with hA
  set B := (ValuativeRel.valuation L).valuationSubring with hB
  haveI hKA : Ring.KrullDimLE 1 A := by
    have e : IC ≃+* ↥A := ValuationRing.equivInteger IC L
    rw [Ring.krullDimLE_iff] at *
    rw [← ringKrullDim_eq_of_ringEquiv e]; assumption
  -- A ≤ B（easy 方向を付値環包含に翻訳）
  have hAB : A ≤ B := by
    intro z hz
    obtain ⟨y, hy⟩ := (ValuationRing.mem_integer_iff IC L z).mp hz
    have hyi : IsIntegral 𝒪[k] z := hy ▸ y.2
    rw [hB, Valuation.mem_valuationSubring_iff]
    exact (Valuation.mem_integer_iff _ _).mp (easy z hyi)
  have hBne : B ≠ ⊤ := by
    rw [hB, Ne, Valuation.valuationSubring_eq_top_iff, not_not]; infer_instance
  have hEq : A = B := ValuationSubring.eq_of_le_of_ne_top A hAB hBne
  -- iff（IsIntegral 𝒪[k] x は x ∈ IC と defeq）
  constructor
  · intro hx; exact easy x hx
  · intro hx  -- x ∈ 𝒪[L] → IsIntegral 𝒪[k] x
    have hxB : x ∈ B := by
      rw [hB, Valuation.mem_valuationSubring_iff]; exact (Valuation.mem_integer_iff _ _).mp hx
    have hxA : x ∈ A := hEq ▸ hxB
    obtain ⟨y, hy⟩ := (ValuationRing.mem_integer_iff IC L x).mp hxA
    exact hy ▸ y.2

/-- 主定理 g: **`IsIntegralClosure 𝒪[L] 𝒪[k] L`**（＝𝒪[L]=𝒪[k] の整閉包・付値延長一意性・Neukirch II.4.8）。 -/
instance isIntegralClosure_integer : IsIntegralClosure 𝒪[L] 𝒪[k] L :=
  ⟨Subtype.coe_injective, by
    intro x
    rw [integralClosure_eq_integer k L x]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩⟩

/-- 系: `Module.Finite 𝒪[k] 𝒪[L]`（主定理 g ＋ `IsIntegralClosure.finite`）。 -/
instance moduleFinite_integer_ext : Module.Finite 𝒪[k] 𝒪[L] :=
  IsIntegralClosure.finite 𝒪[k] k L 𝒪[L]

/-- 系: `Algebra.IsIntegral 𝒪[k] 𝒪[L]`（module-finite ⇒ integral）。 -/
instance algebra_isIntegral_integer : Algebra.IsIntegral 𝒪[k] 𝒪[L] :=
  Algebra.IsIntegral.of_finite 𝒪[k] 𝒪[L]

end ValuationRingIdentification

end LocalFieldBasics

end
