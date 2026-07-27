import Otriangle.LFB.GaloisAction.UnramifiedExtension
import Otriangle.LFB.Extension.FundamentalIdentity
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# 不分岐層構成の最小多項式持ち上げ

非アルキメデス局所体 `k` の剰余体上で次数 `n` の有限体拡大を固定し、その原始元の
最小多項式を整数環へ持ち上げる。さらに、持ち上げた多項式の根を `AlgebraicClosure k`
で選び、その根が生成する中間体の `k` 上の次数が `n` であることを示す。

## Main results

- `finiteResidueExtension_exists`: 固定した有限剰余拡大の次数・位数・Galois 性。
- `residuePrimitiveMinpoly_exists`: 剰余拡大の原始元と次数 `n` の最小多項式。
- `residueMinpoly_monicLift`: 整数環上の monic lift と整数環・基礎体上の既約性。
- `liftedMinpoly_adjoin_finrank`: 代数閉包中の根が生成する次数 `n` の中間体。
- `liftedAdjoin_localFieldPackage`: 添加体への付値・位相・局所体構造の装着。
- `integerRing_henselianLocal`: 添加局所体の整数環の Henselian 性。
- `liftedAdjoin_residueEquiv`: 添加体の剖余体と標準有限剖余拡大の同定。
- `liftedAdjoin_unramified_eq`: 添加体の剖余次数と体拡大次数の一致。
- `unramifiedLayer_exists`: 任意の正次数を持つ不分岐 Galois 層の構成。
- `canonicalUnramifiedLayer_mono`: 正準的な冪根不分岐層の整除次数に沿う包含。
- `canonicalUnramifiedTowerFunctor`: 正準不分岐層を整除順序上の関手に束ねる。
-/

open ValuativeRel IsLocalRing

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## 有限剰余拡大と原始元 -/

/-- **標準有限剰余拡大**：Mathlib が与える次数 `n` の有限体拡大。 -/
abbrev finiteResidueExtension (k : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) : Type :=
  FiniteField.Extension 𝓀[k] (ringChar 𝓀[k]) n

/-- `finiteResidueExtension k n` は次数 `n`、位数 `|𝓀[k]| ^ n` の Galois 拡大である。

Proved by combining:
- `FiniteField.finrank_extension`
- `FiniteField.natCard_extension`
- the Galois instance for finite-field extensions -/
theorem finiteResidueExtension_exists {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] :
    Module.finrank 𝓀[k] (finiteResidueExtension k n) = n ∧
      Nat.card (finiteResidueExtension k n) = Nat.card 𝓀[k] ^ n ∧
      IsGalois 𝓀[k] (finiteResidueExtension k n) := by
  exact ⟨FiniteField.finrank_extension _ _ _, FiniteField.natCard_extension _ _ _, inferInstance⟩

/-- 有限剰余拡大の原始元と、その最小多項式の次数データ。 -/
structure ResiduePrimitiveMinpolyData
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) [NeZero n] where
  /-- 有限剰余拡大の原始元。 -/
  primitive : finiteResidueExtension k n
  /-- 原始元が剰余拡大全体を生成すること。 -/
  adjoin_eq_top : IntermediateField.adjoin 𝓀[k] {primitive} = ⊤
  /-- 原始元の最小多項式の次数が `n` であること。 -/
  minpoly_natDegree : (minpoly 𝓀[k] primitive).natDegree = n

/-- 有限剰余拡大の原始元を選び、その最小多項式の次数が `n` であることを記録する。

Proved by combining:
- `Field.exists_primitive_element_of_finite_top`
- `Field.primitive_element_iff_minpoly_natDegree_eq`
- `FiniteField.finrank_extension` -/
theorem residuePrimitiveMinpoly_exists {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] : Nonempty (ResiduePrimitiveMinpolyData (k := k) n) := by
  obtain ⟨primitive, hprimitive⟩ :=
    Field.exists_primitive_element_of_finite_top 𝓀[k] (finiteResidueExtension k n)
  refine ⟨⟨primitive, hprimitive, ?_⟩⟩
  rw [Field.primitive_element_iff_minpoly_natDegree_eq] at hprimitive
  exact hprimitive.trans (FiniteField.finrank_extension _ _ _)

/-! ## 最小多項式の monic lift -/

/-- 原始元の剰余最小多項式を `𝒪[k]` へ持ち上げ、次数と既約性を保持したデータ。 -/
structure ResidueMinpolyMonicLiftData
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} [NeZero n]
    (P : ResiduePrimitiveMinpolyData (k := k) n) where
  /-- 整数環係数の持ち上げ多項式。 -/
  polynomial : Polynomial 𝒪[k]
  /-- 極大イデアルで還元すると原始元の最小多項式に戻ること。 -/
  reduction_eq : polynomial.map (Ideal.Quotient.mk (maximalIdeal 𝒪[k])) =
    minpoly 𝓀[k] P.primitive
  /-- 持ち上げ多項式が monic であること。 -/
  monic : polynomial.Monic
  /-- 持ち上げで次数 `n` が保たれること。 -/
  natDegree_eq : polynomial.natDegree = n
  /-- 持ち上げ多項式が整数環上で既約であること。 -/
  irreducible_integer : Irreducible polynomial
  /-- 係数を `k` へ移した多項式が `k` 上で既約であること。 -/
  irreducible_field : Irreducible (polynomial.map (algebraMap 𝒪[k] k))

/-- 剰余最小多項式を `𝒪[k]` 上の monic 多項式へ持ち上げ、次数と既約性を保つ。

Proved by combining:
- `Polynomial.mem_lifts_of_surjective`
- `Polynomial.lifts_and_natDegree_eq_and_monic`
- `Polynomial.Monic.irreducible_of_irreducible_map`
- `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` -/
theorem residueMinpoly_monicLift {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n) :
    Nonempty (ResidueMinpolyMonicLiftData P) := by
  let f : 𝒪[k] →+* 𝓀[k] := Ideal.Quotient.mk (maximalIdeal 𝒪[k])
  have hlifts : minpoly 𝓀[k] P.primitive ∈ Polynomial.lifts f :=
    Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective _
  have hmonic : (minpoly 𝓀[k] P.primitive).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral P.primitive)
  obtain ⟨polynomial, hreduction, hdegree, hpolynomialMonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts hmonic
  have hresidueIrreducible : Irreducible (minpoly 𝓀[k] P.primitive) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral P.primitive)
  have hintegerIrreducible : Irreducible polynomial :=
    Polynomial.Monic.irreducible_of_irreducible_map f polynomial hpolynomialMonic
      (hreduction ▸ hresidueIrreducible)
  have hfieldIrreducible : Irreducible (polynomial.map (algebraMap 𝒪[k] k)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hpolynomialMonic).mp
      hintegerIrreducible
  exact ⟨⟨polynomial, hreduction, hpolynomialMonic,
    hdegree.trans P.minpoly_natDegree, hintegerIrreducible, hfieldIrreducible⟩⟩

/-! ## 代数閉包中の根と生成中間体 -/

/-- 持ち上げ多項式の代数閉包中の根と、それが生成する中間体の次数データ。 -/
structure LiftedMinpolyAdjoinData
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} [NeZero n]
    {P : ResiduePrimitiveMinpolyData (k := k) n}
    (F : ResidueMinpolyMonicLiftData P) where
  /-- 持ち上げ多項式の代数閉包中の根。 -/
  root : AlgebraicClosure k
  /-- 選んだ元が持ち上げ多項式の根であること。 -/
  isRoot : (F.polynomial.map (algebraMap 𝒪[k] (AlgebraicClosure k))).IsRoot root
  /-- 根を添加した中間体の `k` 上の次数が `n` であること。 -/
  finrank_eq : Module.finrank k
    ↥(IntermediateField.adjoin k {root}) = n

/-- 持ち上げ多項式の根を代数閉包中で選ぶと、その根が生成する中間体の次数は `n` である。

Proved by combining:
- `IsAlgClosed.exists_root`
- `minpoly.eq_of_irreducible_of_monic`
- `IntermediateField.adjoin.finrank` -/
theorem liftedMinpoly_adjoin_finrank {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) :
    Nonempty (LiftedMinpolyAdjoinData F) := by
  let q : Polynomial k := F.polynomial.map (algebraMap 𝒪[k] k)
  let qClosure : Polynomial (AlgebraicClosure k) :=
    q.map (algebraMap k (AlgebraicClosure k))
  have hqMonic : q.Monic := F.monic.map (algebraMap 𝒪[k] k)
  have hqClosureMonic : qClosure.Monic := hqMonic.map (algebraMap k (AlgebraicClosure k))
  have hqClosureNatDegree : qClosure.natDegree = n := by
    calc
      qClosure.natDegree = q.natDegree := hqMonic.natDegree_map _
      _ = F.polynomial.natDegree := F.monic.natDegree_map _
      _ = n := F.natDegree_eq
  have hqClosureDegree : qClosure.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hqClosureMonic.ne_zero, hqClosureNatDegree]
    exact_mod_cast NeZero.ne n
  obtain ⟨root, hroot⟩ := IsAlgClosed.exists_root qClosure hqClosureDegree
  have hmap : qClosure = F.polynomial.map (algebraMap 𝒪[k] (AlgebraicClosure k)) := by
    dsimp [qClosure, q]
    rw [Polynomial.map_map]
    congr 1
  have hrootAeval : Polynomial.aeval root q = 0 := by
    simpa [qClosure, Polynomial.IsRoot.def, Polynomial.aeval_def] using hroot
  have hrootIntegral : IsIntegral k root := ⟨q, hqMonic, hrootAeval⟩
  have hminpoly : q = minpoly k root :=
    minpoly.eq_of_irreducible_of_monic F.irreducible_field hrootAeval hqMonic
  refine ⟨⟨root, hmap ▸ hroot, ?_⟩⟩
  calc
    Module.finrank k ↥(IntermediateField.adjoin k {root}) =
        (minpoly k root).natDegree := IntermediateField.adjoin.finrank hrootIntegral
    _ = q.natDegree := congrArg Polynomial.natDegree hminpoly.symm
    _ = F.polynomial.natDegree := F.monic.natDegree_map _
    _ = n := F.natDegree_eq

/-! ## 添加体の局所体 packaging -/

/-- 基礎局所体の付値が定める非自明 normed-field 構造。

既存の付値位相から uniform structure を取り、rank-one 付値を norm に変換する。この構造は
package 構成中だけ局所装着し、グローバル instance にはしない。 -/
@[implicit_reducible]
private def liftedAdjoinBaseNormedField {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    NontriviallyNormedField k := by
  letI : UniformSpace k := IsTopologicalAddGroup.rightUniformSpace k
  letI : IsUniformAddGroup k := isUniformAddGroup_of_addCommGroup
  letI : Valued k (ValueGroupWithZero k) := inferInstance
  letI : Valuation.RankOne Valued.v := by
    change Valuation.RankOne (valuation k)
    infer_instance
  exact Valued.toNontriviallyNormedField k (ValueGroupWithZero k)

/-- 基礎付値から得た norm に関する spectral norm を有限添加体へ装着する。 -/
@[implicit_reducible]
private def liftedAdjoinExtensionNormedField {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] : NontriviallyNormedField U := by
  let alg : Algebra k U := inferInstance
  let fd : FiniteDimensional k U := inferInstance
  letI := liftedAdjoinBaseNormedField (k := k)
  letI : Algebra k U := alg
  letI : FiniteDimensional k U := fd
  exact spectralNorm.nontriviallyNormedField k U

/-- 添加体の spectral norm は非アルキメデス的である。 -/
private theorem liftedAdjoinExtensionIsUltrametricDist {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    IsUltrametricDist U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := k) (L := U))

/-- 添加体上の spectral valuation が定める valuative relation。 -/
@[implicit_reducible]
private def liftedAdjoinExtensionValuativeRel {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] : ValuativeRel U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
  exact ValuativeRel.ofValuation NormedField.valuation

/-- 添加体の spectral norm 位相は、その spectral valuation の付値位相である。 -/
private theorem liftedAdjoinExtensionIsValuativeTopology {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
    letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
    IsValuativeTopology U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
  letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  letI : Valued U NNReal := NormedField.toValued
  letI : (NormedField.valuation (K := U)).Compatible :=
    Valuation.Compatible.ofValuation (NormedField.valuation (K := U))
  apply IsValuativeTopology.of_zero
  intro s
  rw [Filter.hasBasis_iff.mp (Valued.hasBasis_nhds_zero U NNReal) s]
  rw [show Valued.v = NormedField.valuation (K := U) from rfl]
  simpa only [true_and, sub_zero] using
    (NormedField.valuation.exists_setOf_restrict_le_iff (0 : U) s)

/-- 有限次元 spectral-norm 拡大は局所コンパクトである。 -/
private theorem liftedAdjoinExtensionLocallyCompact {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    LocallyCompactSpace U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI : NormedAlgebra k U := spectralNorm.normedAlgebra k U
  exact LocallyCompactSpace.of_finiteDimensional_of_complete k U

/-- 添加体の spectral valuation は非自明である。 -/
private theorem liftedAdjoinExtensionIsNontrivial {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
    letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
    ValuativeRel.IsNontrivial U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
  letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  letI : (NormedField.valuation (K := U)).Compatible :=
    Valuation.Compatible.ofValuation (NormedField.valuation (K := U))
  exact (ValuativeRel.isNontrivial_iff_isNontrivial
    (NormedField.valuation (K := U))).mpr inferInstance

/-- Spectral norm の基礎体上での制限公式から付値拡大構造を得る。 -/
private theorem liftedAdjoinExtensionValuativeExtension {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
    letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
    ValuativeExtension k U := by
  letI : UniformSpace k := IsTopologicalAddGroup.rightUniformSpace k
  letI : IsUniformAddGroup k := isUniformAddGroup_of_addCommGroup
  let valuedK : Valued k (ValueGroupWithZero k) := by infer_instance
  let rankK : Valuation.RankOne valuedK.v := by
    have hv : valuedK.v = valuation k := rfl
    rw [hv]
    infer_instance
  letI := liftedAdjoinBaseNormedField (k := k)
  letI : Valued k (ValueGroupWithZero k) := valuedK
  letI : Valuation.RankOne Valued.v := rankK
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
  letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  constructor
  intro a b
  change ‖algebraMap k U a‖₊ ≤ ‖algebraMap k U b‖₊ ↔ a ≤ᵥ b
  rw [← NNReal.coe_le_coe]
  rw [Valuation.Compatible.vle_iff_le (v := Valued.v)]
  change spectralNorm k U (algebraMap k U a) ≤
      spectralNorm k U (algebraMap k U b) ↔ Valued.v a ≤ Valued.v b
  rw [spectralNorm_extends, spectralNorm_extends]
  exact Valued.toNormedField.norm_le_iff

/-- Spectral norm を装着した有限添加体は非アルキメデス局所体である。 -/
private theorem liftedAdjoinExtensionIsNonarchimedeanLocalField {k U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [Algebra k U] [FiniteDimensional k U] :
    letI := liftedAdjoinBaseNormedField (k := k)
    letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
    letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
    letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
    IsNonarchimedeanLocalField U := by
  letI := liftedAdjoinBaseNormedField (k := k)
  letI := liftedAdjoinExtensionNormedField (k := k) (U := U)
  letI := liftedAdjoinExtensionIsUltrametricDist (k := k) (U := U)
  letI := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  haveI : IsValuativeTopology U := liftedAdjoinExtensionIsValuativeTopology
  haveI : LocallyCompactSpace U := liftedAdjoinExtensionLocallyCompact
  haveI : ValuativeRel.IsNontrivial U := liftedAdjoinExtensionIsNontrivial
  constructor

/-- 持ち上げ根の添加体に付値・位相・局所体構造をまとめて保持する package。 -/
structure LiftedAdjoinLocalFieldPackage
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} [NeZero n]
    {P : ResiduePrimitiveMinpolyData (k := k) n}
    {F : ResidueMinpolyMonicLiftData P}
    (R : LiftedMinpolyAdjoinData F) where
  /-- Package された添加体。 -/
  U : Type u
  /-- 添加体の体構造。 -/
  [fieldU : Field U]
  /-- 添加体の付値関係。 -/
  [valuativeRelU : ValuativeRel U]
  /-- 添加体の付値位相。 -/
  [topologicalSpaceU : TopologicalSpace U]
  /-- 添加体が非アルキメデス局所体であること。 -/
  [localFieldU : IsNonarchimedeanLocalField U]
  /-- 基礎体から添加体への代数構造。 -/
  [algebraU : Algebra k U]
  /-- 添加体が基礎体上有限次元であること。 -/
  [finiteDimensionalU : FiniteDimensional k U]
  /-- 添加体の付値が基礎付値を延長すること。 -/
  [valuativeExtensionU : ValuativeExtension k U]
  /-- 代数閉包内の添加中間体との同定。 -/
  adjoinEquiv : ↥(IntermediateField.adjoin k {R.root}) ≃ₐ[k] U
  /-- Package 後も次数が `n` であること。 -/
  finrank_eq : Module.finrank k U = n

/-- 持ち上げ根の添加中間体に spectral valuation とその位相を装着し、次数 `n` の
非アルキメデス局所体拡大として package する。 -/
theorem liftedAdjoin_localFieldPackage {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F) :
    Nonempty (LiftedAdjoinLocalFieldPackage R) := by
  let U := ↥(IntermediateField.adjoin k {R.root})
  let fieldU : Field U := inferInstance
  let algebraU : Algebra k U := inferInstance
  letI finiteDimensionalU : FiniteDimensional k U :=
    FiniteDimensional.of_finrank_pos (by rw [R.finrank_eq]; exact NeZero.pos n)
  let extensionNormedField := liftedAdjoinExtensionNormedField (k := k) (U := U)
  let valuativeRelU := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  let localFieldU := liftedAdjoinExtensionIsNonarchimedeanLocalField (k := k) (U := U)
  let valuativeExtensionU := liftedAdjoinExtensionValuativeExtension (k := k) (U := U)
  exact ⟨{
    U := U
    fieldU := fieldU
    valuativeRelU := valuativeRelU
    topologicalSpaceU :=
      extensionNormedField.toNormedField.toMetricSpace.toUniformSpace.toTopologicalSpace
    localFieldU := localFieldU
    algebraU := algebraU
    finiteDimensionalU := finiteDimensionalU
    valuativeExtensionU := valuativeExtensionU
    adjoinEquiv := AlgEquiv.refl
    finrank_eq := R.finrank_eq }⟩

/-- 添加局所体の整数環は Henselian local ring である。付値整数環の極大イデアル進完備性から
`HenselianRing` を得て、unit である微分を剰余環へ写して root-lifting 条件を満たす。 -/
theorem integerRing_henselianLocal {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : ValuativeRel Q.U := Q.valuativeRelU
    letI : TopologicalSpace Q.U := Q.topologicalSpaceU
    letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
    HenselianLocalRing 𝒪[Q.U] := by
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : UniformSpace Q.U := IsTopologicalAddGroup.rightUniformSpace Q.U
  letI : IsUniformAddGroup Q.U := isUniformAddGroup_of_addCommGroup
  letI : IsAdicComplete 𝓂[Q.U] 𝒪[Q.U] := inferInstance
  letI : HenselianRing 𝒪[Q.U] 𝓂[Q.U] := inferInstance
  constructor
  intro f hf a₀ hroot hderiv
  exact HenselianRing.is_henselian f hf a₀ hroot (hderiv.map (Ideal.Quotient.mk 𝓂[Q.U]))

/-! ## 剖余体同定と不分岐等式 -/

/-- 持ち上げ根の整性を用いて添加体の剖余体へ標準有限剖余拡大を埋め込み、
局所体の基本等式による次数一致からこれを剖余体の同型へ昇格する。 -/
theorem liftedAdjoin_residueEquiv {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : ValuativeRel Q.U := Q.valuativeRelU
    letI : TopologicalSpace Q.U := Q.topologicalSpaceU
    letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
    letI : Algebra k Q.U := Q.algebraU
    letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
    letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
    Nonempty (𝓀[Q.U] ≃ₐ[𝓀[k]] finiteResidueExtension k n) := by
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
  let q : Polynomial k := F.polynomial.map (algebraMap 𝒪[k] k)
  let rootAdjoin : ↥(IntermediateField.adjoin k {R.root}) :=
    ⟨R.root, IntermediateField.subset_adjoin k {R.root} (Set.mem_singleton R.root)⟩
  let u : Q.U := Q.adjoinEquiv rootAdjoin
  have hqMonic : q.Monic := F.monic.map (algebraMap 𝒪[k] k)
  have hqRootClosure : Polynomial.aeval R.root q = 0 := by
    let qClosure := q.map (algebraMap k (AlgebraicClosure k))
    have hmap : qClosure =
        F.polynomial.map (algebraMap 𝒪[k] (AlgebraicClosure k)) := by
      dsimp [qClosure, q]
      rw [Polynomial.map_map]
      congr 1
    have hroot : qClosure.IsRoot R.root := by simpa only [hmap] using R.isRoot
    simpa [qClosure, Polynomial.IsRoot.def, Polynomial.aeval_def] using hroot
  have hqRoot : Polynomial.aeval u q = 0 := by
    have hrootAdjoin : Polynomial.aeval rootAdjoin q = 0 := by
      apply Subtype.ext
      have hmap := Polynomial.map_aeval_eq_aeval_map
        (φ := RingHom.id k)
        (ψ := (IntermediateField.val (IntermediateField.adjoin k {R.root})).toRingHom)
        (by
          ext x
          exact ((IntermediateField.val
            (IntermediateField.adjoin k {R.root})).commutes x).symm) q rootAdjoin
      have hmap' : ((IntermediateField.val (IntermediateField.adjoin k {R.root}))
          (Polynomial.aeval rootAdjoin q)) = Polynomial.aeval R.root q := by
        simpa [rootAdjoin] using hmap
      rw [← IntermediateField.coe_val]
      exact hmap'.trans hqRootClosure
    rw [Polynomial.aeval_algHom_apply Q.adjoinEquiv rootAdjoin q]
    simp only [hrootAdjoin, map_zero]
  let qInteger : Polynomial 𝒪[Q.U] :=
    F.polynomial.map (algebraMap 𝒪[k] 𝒪[Q.U])
  have hFRoot : Polynomial.aeval u F.polynomial = 0 := by
    rw [Polynomial.aeval_eq_aeval_map
      (IsScalarTower.algebraMap_eq 𝒪[k] k Q.U) F.polynomial u]
    exact hqRoot
  have hqIntegerRoot : Polynomial.aeval u qInteger = 0 := by
    dsimp [qInteger]
    rw [← Polynomial.aeval_eq_aeval_map
      (φ := algebraMap 𝒪[k] 𝒪[Q.U])
      (IsScalarTower.algebraMap_eq 𝒪[k] 𝒪[Q.U] Q.U) F.polynomial u]
    exact hFRoot
  have huIntegral : IsIntegral 𝒪[Q.U] u :=
    ⟨qInteger, F.monic.map (algebraMap 𝒪[k] 𝒪[Q.U]), hqIntegerRoot⟩
  have huInteger : u ∈ 𝒪[Q.U] :=
    (Valuation.integer.integers (valuation Q.U)).mem_of_integral huIntegral
  let beta : 𝒪[Q.U] := ⟨u, huInteger⟩
  have hbetaRoot : Polynomial.aeval beta F.polynomial = 0 := by
    apply Subtype.ext
    have hmap := Polynomial.map_aeval_eq_aeval_map
      (φ := RingHom.id 𝒪[k]) (ψ := Subring.subtype 𝒪[Q.U])
      (by simpa [Algebra.algebraMap_ofSubring] using
        IsScalarTower.algebraMap_eq 𝒪[k] 𝒪[Q.U] Q.U)
      F.polynomial beta
    have hmap' : (Subring.subtype 𝒪[Q.U])
        (Polynomial.aeval beta F.polynomial) = Polynomial.aeval u F.polynomial := by
      simpa [beta] using hmap
    rw [← Subring.coe_subtype]
    exact hmap'.trans hFRoot
  have hresidueRoot :
      Polynomial.aeval (residue 𝒪[Q.U] beta) (minpoly 𝓀[k] P.primitive) = 0 := by
    have hmapped := congrArg (residue 𝒪[Q.U]) hbetaRoot
    rw [map_zero] at hmapped
    rw [Polynomial.map_aeval_eq_aeval_map (ψ := residue 𝒪[Q.U])
      (φ := residue 𝒪[k]) rfl] at hmapped
    have hreduce : F.polynomial.map (residue 𝒪[k]) =
        minpoly 𝓀[k] P.primitive := F.reduction_eq
    rw [hreduce] at hmapped
    exact hmapped
  have hPAdjoin : Algebra.adjoin 𝓀[k] {P.primitive} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral P.primitive).isAlgebraic, P.adjoin_eq_top,
      IntermediateField.top_toSubalgebra]
  let hE : IsAdjoinRootMonic (finiteResidueExtension k n) (minpoly 𝓀[k] P.primitive) :=
    IsAdjoinRootMonic.mkOfAdjoinEqTop' hPAdjoin
  let residueHom : finiteResidueExtension k n →ₐ[𝓀[k]] 𝓀[Q.U] :=
    hE.liftHom (residue 𝒪[Q.U] beta) hresidueRoot
  have hresidueHomInjective : Function.Injective residueHom := residueHom.injective
  have hFDerivative : F.polynomial.derivative ≠ 0 := by
    intro hzero
    have hresidueSeparable : (minpoly 𝓀[k] P.primitive).Separable :=
      Algebra.IsSeparable.isSeparable 𝓀[k] P.primitive
    have hresidueDerivative : (minpoly 𝓀[k] P.primitive).derivative ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral P.primitive))).mp hresidueSeparable
    have hderivativeEq := congrArg Polynomial.derivative F.reduction_eq
    rw [Polynomial.derivative_map, hzero, Polynomial.map_zero] at hderivativeEq
    apply hresidueDerivative
    exact hderivativeEq.symm
  have hqDerivative : q.derivative ≠ 0 := by
    change (F.polynomial.map (algebraMap 𝒪[k] k)).derivative ≠ 0
    rw [Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective 𝒪[k] k)).mpr
      hFDerivative
  have hqSeparable : q.Separable :=
    (Polynomial.separable_iff_derivative_ne_zero F.irreducible_field).mpr hqDerivative
  have hminpoly : q = minpoly k R.root :=
    minpoly.eq_of_irreducible_of_monic F.irreducible_field hqRootClosure hqMonic
  have hrootSeparable : IsSeparable k R.root := by
    rw [IsSeparable, ← hminpoly]
    exact hqSeparable
  letI adjoinSeparable : Algebra.IsSeparable k ↥(IntermediateField.adjoin k {R.root}) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable k (AlgebraicClosure k)).mpr (by
      intro x hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hrootSeparable)
  letI qSeparable : Algebra.IsSeparable k Q.U :=
    AlgEquiv.Algebra.isSeparable Q.adjoinEquiv
  have hfundamental := finrank_eq_ramificationIdx_mul_inertiaDeg_ext k Q.U
  rw [Q.finrank_eq, Ideal.inertiaDeg'_algebraMap] at hfundamental
  have htargetLe : Module.finrank 𝓀[k] 𝓀[Q.U] ≤ n := by
    apply Nat.le_of_dvd (NeZero.pos n)
    refine ⟨Ideal.ramificationIdx' 𝓂[k] 𝓂[Q.U], ?_⟩
    rw [mul_comm]
    exact hfundamental
  have hsourceLe : n ≤ Module.finrank 𝓀[k] 𝓀[Q.U] := by
    calc
      n = Module.finrank 𝓀[k] (finiteResidueExtension k n) :=
        (FiniteField.finrank_extension 𝓀[k] (ringChar 𝓀[k]) n).symm
      _ ≤ Module.finrank 𝓀[k] 𝓀[Q.U] :=
        LinearMap.finrank_le_finrank_of_injective
          (f := residueHom.toLinearMap) hresidueHomInjective
  have hfinrank : Module.finrank 𝓀[k] (finiteResidueExtension k n) =
      Module.finrank 𝓀[k] 𝓀[Q.U] := by
    rw [FiniteField.finrank_extension]
    exact Nat.le_antisymm hsourceLe htargetLe
  have hresidueHomSurjective : Function.Surjective residueHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := residueHom.toLinearMap) hfinrank).mp hresidueHomInjective
  exact ⟨(AlgEquiv.ofBijective residueHom
    ⟨hresidueHomInjective, hresidueHomSurjective⟩).symm⟩

/-- 剖余体同型が両辺の次数を `n` と同定することから、添加体の剖余次数は
体拡大次数に等しい。 -/
theorem liftedAdjoin_unramified_eq {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : ValuativeRel Q.U := Q.valuativeRelU
    letI : TopologicalSpace Q.U := Q.topologicalSpaceU
    letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
    letI : Algebra k Q.U := Q.algebraU
    letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
    letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
    Module.finrank 𝓀[k] 𝓀[Q.U] = Module.finrank k Q.U := by
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
  obtain ⟨e⟩ := liftedAdjoin_residueEquiv n P F R Q
  calc
    Module.finrank 𝓀[k] 𝓀[Q.U] =
        Module.finrank 𝓀[k] (finiteResidueExtension k n) :=
      LinearEquiv.finrank_eq e.toLinearEquiv
    _ = n := FiniteField.finrank_extension 𝓀[k] (ringChar 𝓀[k]) n
    _ = Module.finrank k Q.U := Q.finrank_eq.symm

/-! ## 原始根の持ち上げと不分岐 Galois 層 -/

/-- 持ち上げ最小多項式の添加体は基礎体上分離的である。剰余最小多項式の分離性を
微分の非消滅として持ち上げ、添加中間体から package された体へ移送する。 -/
private theorem liftedAdjoin_isSeparable {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : Algebra k Q.U := Q.algebraU
    Algebra.IsSeparable k Q.U := by
  letI : Field Q.U := Q.fieldU
  letI : Algebra k Q.U := Q.algebraU
  let q : Polynomial k := F.polynomial.map (algebraMap 𝒪[k] k)
  have hqMonic : q.Monic := F.monic.map (algebraMap 𝒪[k] k)
  have hqRootClosure : Polynomial.aeval R.root q = 0 := by
    let qClosure := q.map (algebraMap k (AlgebraicClosure k))
    have hmap : qClosure =
        F.polynomial.map (algebraMap 𝒪[k] (AlgebraicClosure k)) := by
      dsimp [qClosure, q]
      rw [Polynomial.map_map]
      congr 1
    have hroot : qClosure.IsRoot R.root := by simpa only [hmap] using R.isRoot
    simpa [qClosure, Polynomial.IsRoot.def, Polynomial.aeval_def] using hroot
  have hFDerivative : F.polynomial.derivative ≠ 0 := by
    intro hzero
    have hresidueSeparable : (minpoly 𝓀[k] P.primitive).Separable :=
      Algebra.IsSeparable.isSeparable 𝓀[k] P.primitive
    have hresidueDerivative : (minpoly 𝓀[k] P.primitive).derivative ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral P.primitive))).mp hresidueSeparable
    have hderivativeEq := congrArg Polynomial.derivative F.reduction_eq
    rw [Polynomial.derivative_map, hzero, Polynomial.map_zero] at hderivativeEq
    apply hresidueDerivative
    exact hderivativeEq.symm
  have hqDerivative : q.derivative ≠ 0 := by
    change (F.polynomial.map (algebraMap 𝒪[k] k)).derivative ≠ 0
    rw [Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective 𝒪[k] k)).mpr
      hFDerivative
  have hqSeparable : q.Separable :=
    (Polynomial.separable_iff_derivative_ne_zero F.irreducible_field).mpr hqDerivative
  have hminpoly : q = minpoly k R.root :=
    minpoly.eq_of_irreducible_of_monic F.irreducible_field hqRootClosure hqMonic
  have hrootSeparable : IsSeparable k R.root := by
    rw [IsSeparable, ← hminpoly]
    exact hqSeparable
  letI : Algebra.IsSeparable k ↥(IntermediateField.adjoin k {R.root}) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable k (AlgebraicClosure k)).mpr (by
      intro x hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hrootSeparable)
  exact AlgEquiv.Algebra.isSeparable Q.adjoinEquiv

/-- 剰余体の乗法群生成元を `X ^ (q ^ n - 1) - 1` の単根として Hensel
持ち上げし、得られた原始根が添加体全体を生成することを示す。 -/
theorem unramifiedLayer_primitiveRoot {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : ValuativeRel Q.U := Q.valuativeRelU
    letI : TopologicalSpace Q.U := Q.topologicalSpaceU
    letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
    letI : Algebra k Q.U := Q.algebraU
    ∃ ζ : Q.U, IsPrimitiveRoot ζ (Nat.card 𝓀[k] ^ n - 1) ∧
      IntermediateField.adjoin k {ζ} = ⊤ := by
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
  letI : Algebra.IsSeparable k Q.U := liftedAdjoin_isSeparable P F R Q
  obtain ⟨e⟩ := liftedAdjoin_residueEquiv n P F R Q
  have hcardResidue : Nat.card 𝓀[Q.U] = Nat.card 𝓀[k] ^ n := by
    calc
      Nat.card 𝓀[Q.U] = Nat.card (finiteResidueExtension k n) :=
        Nat.card_congr e.toEquiv
      _ = Nat.card 𝓀[k] ^ n := FiniteField.natCard_extension _ _ _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓀[Q.U])ˣ)
  have hgOrder : orderOf g = Nat.card 𝓀[Q.U] - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hgPrimitiveResidue :
      IsPrimitiveRoot (g : 𝓀[Q.U]) (Nat.card 𝓀[Q.U] - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    exact hgOrder
  have hgPrimitive :
      IsPrimitiveRoot (g : 𝓀[Q.U]) (Nat.card 𝓀[k] ^ n - 1) := by
    simpa only [hcardResidue] using hgPrimitiveResidue
  have hgFieldAdjoin :
      IntermediateField.adjoin 𝓀[k] {(g : 𝓀[Q.U])} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    by_cases hx : x = 0
    · rw [hx]
      exact (IntermediateField.adjoin 𝓀[k]
        ({(g : 𝓀[Q.U])} : Set 𝓀[Q.U])).zero_mem
    · obtain ⟨j, hj⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
      rw [show x = (g : 𝓀[Q.U]) ^ j by norm_cast; rw [hj, Units.val_mk0]]
      exact zpow_mem
        (IntermediateField.mem_adjoin_simple_self 𝓀[k] (E := 𝓀[Q.U]) (g : 𝓀[Q.U])) j
  have hgAlgebraAdjoin : Algebra.adjoin 𝓀[k] {(g : 𝓀[Q.U])} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (R := 𝓀[k]) (g : 𝓀[Q.U])).isAlgebraic,
      hgFieldAdjoin, IntermediateField.top_toSubalgebra]
  let m := Nat.card 𝓀[k] ^ n - 1
  have hm_eq : m = Nat.card 𝓀[Q.U] - 1 := by
    exact congrArg (fun t : ℕ ↦ t - 1) hcardResidue.symm
  have hmpos : 0 < m := by
    rw [hm_eq]
    exact Nat.sub_pos_of_lt Finite.one_lt_card
  have hmne : m ≠ 0 := hmpos.ne'
  have hmCast : (m : 𝓀[Q.U]) ≠ 0 := by
    rw [hm_eq, Nat.cast_sub Finite.one_lt_card.le]
    letI : Fintype 𝓀[Q.U] := Fintype.ofFinite 𝓀[Q.U]
    have hcardZero : (Nat.card 𝓀[Q.U] : 𝓀[Q.U]) = 0 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.cast_card_eq_zero 𝓀[Q.U]
    rw [hcardZero]
    simp
  have hgPow : (g : 𝓀[Q.U]) ^ m = 1 := hgPrimitive.pow_eq_one
  let f : Polynomial 𝒪[Q.U] := Polynomial.X ^ m - 1
  have hfMonic : f.Monic := by
    simpa only [f, Polynomial.C_1] using
      (Polynomial.monic_X_pow_sub_C (1 : 𝒪[Q.U]) hmne)
  have hfResidueRoot : Polynomial.aeval (g : 𝓀[Q.U]) f = 0 := by
    simp [f, hgPow]
  have hfResidueSeparable :
      (Polynomial.X ^ m - 1 : Polynomial 𝓀[Q.U]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr hmCast
  have hfResidueDerivative :
      Polynomial.aeval (g : 𝓀[Q.U]) f.derivative ≠ 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    simpa [f, Polynomial.aeval_def] using hfResidueSeparable.aeval_derivative_ne_zero
      (x := (g : 𝓀[Q.U])) (by simp [hgPow])
  letI : HenselianLocalRing 𝒪[Q.U] := integerRing_henselianLocal n P F R Q
  have hHensel := ((HenselianLocalRing.TFAE 𝒪[Q.U]).out 0 1).mp
    (inferInstance : HenselianLocalRing 𝒪[Q.U])
  obtain ⟨ζInt, hζIntRoot, hζIntResidue⟩ :=
    hHensel f hfMonic (g : 𝓀[Q.U]) hfResidueRoot hfResidueDerivative
  let ζ : Q.U := (ζInt : Q.U)
  have hζIntPow : ζInt ^ m = 1 := by
    apply sub_eq_zero.mp
    simpa [f, Polynomial.IsRoot.def] using hζIntRoot
  have hζPow : ζ ^ m = 1 := by
    change (ζInt : Q.U) ^ m = 1
    exact congrArg (↑· : 𝒪[Q.U] → Q.U) hζIntPow
  have hζPrimitive : IsPrimitiveRoot ζ m := by
    refine ⟨hζPow, ?_⟩
    intro l hl
    apply hgPrimitive.dvd_of_pow_eq_one l
    have hlInt : ζInt ^ l = 1 := by
      apply Subtype.ext
      simpa [ζ] using hl
    have hlResidue := congrArg (residue 𝒪[Q.U]) hlInt
    simpa [map_pow, hζIntResidue] using hlResidue
  have hUnramifiedEq := liftedAdjoin_unramified_eq n P F R Q
  have hidx :
      (maximalIdeal 𝒪[k]).ramificationIdx' (maximalIdeal 𝒪[Q.U]) = 1 := by
    have hbot : maximalIdeal 𝒪[k] ≠ ⊥ := IsDiscreteValuationRing.not_a_field 𝒪[k]
    have hef := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing
      (S := 𝒪[Q.U]) (K := k) (L := Q.U) hbot
    have hf : (maximalIdeal 𝒪[k]).inertiaDeg' (maximalIdeal 𝒪[Q.U]) =
        Module.finrank 𝓀[k] 𝓀[Q.U] := by
      rw [Ideal.inertiaDeg'_algebraMap]
      apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
      ext x
      rfl
    rw [hf, hUnramifiedEq] at hef
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos (by simpa using hef)
  have hmapMaximal :
      Ideal.map (algebraMap 𝒪[k] 𝒪[Q.U]) (maximalIdeal 𝒪[k]) =
        maximalIdeal 𝒪[Q.U] := by
    let pS := Ideal.map (algebraMap 𝒪[k] 𝒪[Q.U]) (maximalIdeal 𝒪[k])
    have hpS0 : pS ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot
      (IsDiscreteValuationRing.not_a_field 𝒪[k])
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[Q.U]
    obtain ⟨j, hj⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hpS0 hϖ
    have hpow : pS = (maximalIdeal 𝒪[Q.U]) ^ j := by
      rw [hj, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hidxj :
        (maximalIdeal 𝒪[k]).ramificationIdx' (maximalIdeal 𝒪[Q.U]) = j := by
      apply Ideal.ramificationIdx'_spec
      · rw [← hpow]
      · change ¬pS ≤ (maximalIdeal 𝒪[Q.U]) ^ (j + 1)
        rw [hpow, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
          Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton,
          pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
        omega
    have hj1 : j = 1 := by
      rw [← hidxj]
      exact hidx
    rw [show Ideal.map (algebraMap 𝒪[k] 𝒪[Q.U]) (maximalIdeal 𝒪[k]) = pS from rfl,
      hpow, hj1, pow_one]
  letI : Algebra.IsSeparable 𝓀[k] 𝓀[Q.U] :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI : Algebra.FormallyUnramified 𝒪[k] 𝒪[Q.U] :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmapMaximal
  have hIntegerAdjoin : Algebra.adjoin 𝒪[k] {ζInt} = ⊤ := by
    apply (IsLocalRing.adjoin_residue_eq_top_iff_adjoin_eq_top ζInt).mp
    simpa only [hζIntResidue] using hgAlgebraAdjoin
  let Efield := IntermediateField.adjoin k {ζ}
  have hIntegerMem (x : 𝒪[Q.U]) : (x : Q.U) ∈ Efield := by
    have hx : x ∈ Algebra.adjoin 𝒪[k] {ζInt} := by
      rw [hIntegerAdjoin]
      simp
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst x
        exact IntermediateField.subset_adjoin k {ζ} (Set.mem_singleton ζ)
    | algebraMap r =>
        have hr : ((algebraMap 𝒪[k] 𝒪[Q.U]) r : Q.U) =
            algebraMap k Q.U (r : k) := by
          calc
            ((algebraMap 𝒪[k] 𝒪[Q.U]) r : Q.U) =
                algebraMap 𝒪[k] Q.U r := by
              change (Subring.subtype 𝒪[Q.U]) ((algebraMap 𝒪[k] 𝒪[Q.U]) r) = _
              exact DFunLike.congr_fun (by
                simpa [Algebra.algebraMap_ofSubring] using
                  IsScalarTower.algebraMap_eq 𝒪[k] 𝒪[Q.U] Q.U) r
            _ = algebraMap k Q.U (r : k) :=
              IsScalarTower.algebraMap_apply 𝒪[k] k Q.U r
        rw [hr]
        exact Efield.algebraMap_mem (r : k)
    | add x y _ _ hx hy =>
        exact Efield.add_mem hx hy
    | mul x y _ _ hx hy =>
        exact Efield.mul_mem hx hy
  have hFieldAdjoin : IntermediateField.adjoin k {ζ} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective 𝒪[Q.U] x
    exact Efield.div_mem (hIntegerMem a) (hIntegerMem b)
  exact ⟨ζ, hζPrimitive, hFieldAdjoin⟩

/-- 持ち上げ原始根が添加体全体を生成することから円分拡大構造を与え、有限 Galois
拡大であることを得る。 -/
theorem unramifiedLayer_isGalois {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R)
    (hζ : letI : Field Q.U := Q.fieldU
      letI : Algebra k Q.U := Q.algebraU
      ∃ ζ : Q.U, IsPrimitiveRoot ζ (Nat.card 𝓀[k] ^ n - 1) ∧
        IntermediateField.adjoin k {ζ} = ⊤) :
    letI : Field Q.U := Q.fieldU
    letI : Algebra k Q.U := Q.algebraU
    IsGalois k Q.U := by
  letI : Field Q.U := Q.fieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  obtain ⟨ζ, hζPrimitive, hζAdjoin⟩ := hζ
  let m := Nat.card 𝓀[k] ^ n - 1
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (NeZero.ne n) Finite.one_lt_card)
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hAlgebraAdjoin : Algebra.adjoin k {ζ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral ζ).isAlgebraic, hζAdjoin,
      IntermediateField.top_toSubalgebra]
  have hRootsAdjoin : Algebra.adjoin k {z : Q.U | z ^ m = 1} = ⊤ := by
    apply top_unique
    rw [← hAlgebraAdjoin]
    apply Algebra.adjoin_mono
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hζPrimitive.pow_eq_one
  letI : IsCyclotomicExtension {m} k Q.U :=
    (IsCyclotomicExtension.iff_singleton (n := m) (A := k) (B := Q.U)).mpr
      ⟨⟨ζ, hζPrimitive⟩, by
        intro z
        rw [hRootsAdjoin]
        trivial⟩
  exact IsCyclotomicExtension.isGalois {m} k Q.U

/-- 次数 `n` の不分岐 Galois 層に必要な局所体構造・拡大構造・次数証明をまとめた
依存型 package。 -/
structure UnramifiedLayerData (k : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) where
  /-- 構成された不分岐層。 -/
  U : Type u
  /-- 不分岐層の体構造。 -/
  [fieldU : Field U]
  /-- 不分岐層の付値関係。 -/
  [valuativeRelU : ValuativeRel U]
  /-- 不分岐層の付値位相。 -/
  [topologicalSpaceU : TopologicalSpace U]
  /-- 不分岐層が非アルキメデス局所体であること。 -/
  [localFieldU : IsNonarchimedeanLocalField U]
  /-- 基礎体から不分岐層への代数構造。 -/
  [algebraU : Algebra k U]
  /-- 不分岐層が基礎体上有限次元であること。 -/
  [finiteDimensionalU : FiniteDimensional k U]
  /-- 不分岐層が基礎体上 Galois 拡大であること。 -/
  [isGaloisU : IsGalois k U]
  /-- 不分岐層の付値が基礎付値を延長すること。 -/
  [valuativeExtensionU : ValuativeExtension k U]
  /-- 剰余次数が体拡大次数に一致すること。 -/
  unramified : IsUnramifiedLocalExt k U
  /-- 体拡大次数が指定された `n` に等しいこと。 -/
  finrank_eq : Module.finrank k U = n

/-- 正の自然数 `n` ごとに、基礎局所体上次数 `n` の不分岐 Galois 層が存在する。 -/
theorem unramifiedLayer_exists {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (hn : n ≠ 0) : Nonempty (UnramifiedLayerData k n) := by
  letI : NeZero n := ⟨hn⟩
  obtain ⟨P⟩ := residuePrimitiveMinpoly_exists (k := k) n
  obtain ⟨F⟩ := residueMinpoly_monicLift n P
  obtain ⟨R⟩ := liftedMinpoly_adjoin_finrank n P F
  obtain ⟨Q⟩ := liftedAdjoin_localFieldPackage n P F R
  have hζ := unramifiedLayer_primitiveRoot n P F R Q
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
  letI : IsGalois k Q.U := unramifiedLayer_isGalois n P F R Q hζ
  exact ⟨{
    U := Q.U
    fieldU := Q.fieldU
    valuativeRelU := Q.valuativeRelU
    topologicalSpaceU := Q.topologicalSpaceU
    localFieldU := Q.localFieldU
    algebraU := Q.algebraU
    finiteDimensionalU := Q.finiteDimensionalU
    isGaloisU := inferInstance
    valuativeExtensionU := Q.valuativeExtensionU
    unramified := liftedAdjoin_unramified_eq n P F R Q
    finrank_eq := Q.finrank_eq }⟩

/-! ## 同一代数閉包内の正準不分岐塔 -/

/-- 正の不分岐次数。整除関係を射とする正準不分岐塔の添字に使う。 -/
@[ext]
structure CanonicalUnramifiedDegree where
  /-- 自然数としての不分岐次数。 -/
  val : ℕ
  /-- 不分岐次数が正であること。 -/
  ne_zero : val ≠ 0

/-- 正の不分岐次数を整除関係で順序付ける。 -/
instance : PartialOrder CanonicalUnramifiedDegree where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := by
    ext
    exact Nat.dvd_antisymm hab hba

/-- 次数 `n` の正準不分岐層。固定した `AlgebraicClosure k` の中で、剰余体位数を `q` として
すべての `(q ^ n - 1)` 乗根を添加するため、次数ごとの拡大体を別々に選ばない。 -/
noncomputable def canonicalUnramifiedLayer {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) :
    IntermediateField k (AlgebraicClosure k) :=
  IntermediateField.adjoin k
    {z : AlgebraicClosure k | z ^ (Nat.card 𝓀[k] ^ n - 1) = 1}

/-- 次数が整除すると正準不分岐層が包含される。

Proved by combining:
- `Nat.pow_sub_one_dvd_pow_sub_one` for the divisibility of root orders;
- `IntermediateField.adjoin.mono` for the induced inclusion of generated fields. -/
theorem canonicalUnramifiedLayer_mono {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {m n : ℕ} (h : m ∣ n) :
    canonicalUnramifiedLayer (k := k) m ≤
      canonicalUnramifiedLayer (k := k) n := by
  apply IntermediateField.adjoin.mono
  intro z hz
  change z ^ (Nat.card 𝓀[k] ^ m - 1) = 1 at hz
  change z ^ (Nat.card 𝓀[k] ^ n - 1) = 1
  obtain ⟨d, hd⟩ := Nat.pow_sub_one_dvd_pow_sub_one (Nat.card 𝓀[k]) h
  rw [hd, pow_mul, hz, one_pow]

/-- 正の次数の整除順序から、固定した代数閉包内の正準不分岐層への関手。
各射は `canonicalUnramifiedLayer_mono` が与える実際の包含であり、対象ごとの任意選択を含まない。 -/
noncomputable def canonicalUnramifiedTowerFunctor {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    {F : CategoryTheory.Functor CanonicalUnramifiedDegree
        (IntermediateField k (AlgebraicClosure k)) //
      ∀ n, F.obj n = canonicalUnramifiedLayer (k := k) n.val} := by
  let F : CategoryTheory.Functor CanonicalUnramifiedDegree
      (IntermediateField k (AlgebraicClosure k)) :=
    { obj := fun n => canonicalUnramifiedLayer (k := k) n.val
      map := fun f => CategoryTheory.homOfLE
        (canonicalUnramifiedLayer_mono (k := k) f.le)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨F, fun _ => rfl⟩

/-! ## Packaging of the canonical unramified tower -/

/-- The local-field and finite-Galois structures carried by one literal canonical unramified
subfield of `AlgebraicClosure k`.  Keeping the carrier equal to `canonicalUnramifiedLayer n`
allows tower inclusions to remain the actual intermediate-field inclusions. -/
structure CanonicalUnramifiedLayerPackage (k : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) where
  /-- The valuation relation on the canonical layer. -/
  [valuativeRel : ValuativeRel ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The valuation topology on the canonical layer. -/
  [topologicalSpace : TopologicalSpace ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The canonical layer is a nonarchimedean local field. -/
  [localField : IsNonarchimedeanLocalField
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The canonical layer is finite-dimensional over `k`. -/
  [finiteDimensional : FiniteDimensional k
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The canonical layer is Galois over `k`. -/
  [isGalois : IsGalois k ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The canonical-layer valuation extends the valuation on `k`. -/
  [valuativeExtension : ValuativeExtension k
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The packaged extension is unramified. -/
  unramified : IsUnramifiedLocalExt k
    ↥(canonicalUnramifiedLayer (k := k) n.val)
  /-- The canonical layer has the prescribed degree. -/
  finrank_eq : Module.finrank k
    ↥(canonicalUnramifiedLayer (k := k) n.val) = n.val

/-- A lifted-adjoin unramified layer is algebraically equivalent to the literal root-of-unity
subfield in the fixed algebraic closure.  A primitive root generates the source, while every
root in the defining set of `canonicalUnramifiedLayer` is a power of its image. -/
private theorem liftedAdjoin_equiv_canonicalUnramifiedLayer {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) [NeZero n] (P : ResiduePrimitiveMinpolyData (k := k) n)
    (F : ResidueMinpolyMonicLiftData P) (R : LiftedMinpolyAdjoinData F)
    (Q : LiftedAdjoinLocalFieldPackage R) :
    letI : Field Q.U := Q.fieldU
    letI : Algebra k Q.U := Q.algebraU
    Nonempty (Q.U ≃ₐ[k] ↥(canonicalUnramifiedLayer (k := k) n)) := by
  letI : Field Q.U := Q.fieldU
  letI : ValuativeRel Q.U := Q.valuativeRelU
  letI : TopologicalSpace Q.U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField Q.U := Q.localFieldU
  letI : Algebra k Q.U := Q.algebraU
  letI : FiniteDimensional k Q.U := Q.finiteDimensionalU
  letI : ValuativeExtension k Q.U := Q.valuativeExtensionU
  obtain ⟨ζ, hζPrimitive, hζAdjoin⟩ := unramifiedLayer_primitiveRoot n P F R Q
  let f : Q.U →ₐ[k] AlgebraicClosure k :=
    (IntermediateField.adjoin k {R.root}).val.comp Q.adjoinEquiv.symm.toAlgHom
  let m := Nat.card
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))) ^ n - 1
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (NeZero.ne n) Finite.one_lt_card)
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hfPrimitive : IsPrimitiveRoot (f ζ) m :=
    hζPrimitive.map_of_injective f.injective
  have hAdjoin : IntermediateField.adjoin k {f ζ} =
      canonicalUnramifiedLayer (k := k) n := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      apply IntermediateField.subset_adjoin
      change (f ζ) ^ m = 1
      exact hfPrimitive.pow_eq_one
    · change IntermediateField.adjoin k {z : AlgebraicClosure k | z ^ m = 1} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      change z ^ m = 1 at hz
      obtain ⟨i, -, hi⟩ := hfPrimitive.eq_pow_of_pow_eq_one hz
      rw [← hi]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self k (f ζ)) i
  have hMap : IntermediateField.map f (⊤ : IntermediateField k Q.U) =
      canonicalUnramifiedLayer (k := k) n := by
    rw [← hζAdjoin, IntermediateField.adjoin_map]
    simpa only [Set.image_singleton] using hAdjoin
  exact ⟨(IntermediateField.topEquiv (F := k) (E := Q.U)).symm |>.trans
    ((⊤ : IntermediateField k Q.U).equivMap f) |>.trans
    (IntermediateField.equivOfEq hMap)⟩

/-- **Canonical unramified-layer local-field package**: specialize the lifted-adjoin
construction to the root-of-unity presentation defining `canonicalUnramifiedLayer n`, transport
the resulting finite-dimensional carrier to the literal intermediate field, and install the same
spectral valuation construction there. -/
noncomputable def canonicalUnramifiedLayer_package {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    CanonicalUnramifiedLayerPackage k n := by
  letI : NeZero n.val := ⟨n.ne_zero⟩
  let P := Classical.choice (residuePrimitiveMinpoly_exists (k := k) n.val)
  let F := Classical.choice (residueMinpoly_monicLift n.val P)
  let R := Classical.choice (liftedMinpoly_adjoin_finrank n.val P F)
  let Q₀ := Classical.choice (liftedAdjoin_localFieldPackage n.val P F R)
  let e := Classical.choice
    (liftedAdjoin_equiv_canonicalUnramifiedLayer n.val P F R Q₀)
  let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
  let fieldU : Field U := inferInstance
  let algebraU : Algebra k U := inferInstance
  letI : Field Q₀.U := Q₀.fieldU
  letI : Algebra k Q₀.U := Q₀.algebraU
  have hfinrank : Module.finrank k U = n.val :=
    (LinearEquiv.finrank_eq e.toLinearEquiv).symm.trans Q₀.finrank_eq
  letI finiteDimensionalU : FiniteDimensional k U :=
    FiniteDimensional.of_finrank_pos (hfinrank.symm ▸ NeZero.pos n.val)
  let extensionNormedField := liftedAdjoinExtensionNormedField (k := k) (U := U)
  let valuativeRelU := liftedAdjoinExtensionValuativeRel (k := k) (U := U)
  let localFieldU := liftedAdjoinExtensionIsNonarchimedeanLocalField (k := k) (U := U)
  let valuativeExtensionU := liftedAdjoinExtensionValuativeExtension (k := k) (U := U)
  let Q : LiftedAdjoinLocalFieldPackage R :=
    { U := U
      fieldU := fieldU
      valuativeRelU := valuativeRelU
      topologicalSpaceU :=
        extensionNormedField.toNormedField.toMetricSpace.toUniformSpace.toTopologicalSpace
      localFieldU := localFieldU
      algebraU := algebraU
      finiteDimensionalU := finiteDimensionalU
      valuativeExtensionU := valuativeExtensionU
      adjoinEquiv := Q₀.adjoinEquiv.trans e
      finrank_eq := hfinrank }
  have hζ := unramifiedLayer_primitiveRoot n.val P F R Q
  letI : Field U := Q.fieldU
  letI : ValuativeRel U := Q.valuativeRelU
  letI : TopologicalSpace U := Q.topologicalSpaceU
  letI : IsNonarchimedeanLocalField U := Q.localFieldU
  letI : Algebra k U := Q.algebraU
  letI : FiniteDimensional k U := Q.finiteDimensionalU
  letI : ValuativeExtension k U := Q.valuativeExtensionU
  letI : IsGalois k U := unramifiedLayer_isGalois n.val P F R Q hζ
  exact
    { valuativeRel := Q.valuativeRelU
      topologicalSpace := Q.topologicalSpaceU
      localField := Q.localFieldU
      finiteDimensional := Q.finiteDimensionalU
      isGalois := inferInstance
      valuativeExtension := Q.valuativeExtensionU
      unramified := liftedAdjoin_unramified_eq n.val P F R Q
      finrank_eq := Q.finrank_eq }

/-! ## Functorial identification of the residue tower -/

/-- One finite residue layer in the fixed residue-field algebraic closure, together with its
comparison to Mathlib's standard finite-field extension and its degree computation. -/
private structure CanonicalResidueLayerData (k : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) where
  /-- Positivity of the degree, installed for the standard finite extension. -/
  [neZero : NeZero n.val]
  /-- The finite Galois subfield of the residue-field algebraic closure. -/
  layer : FiniteGaloisIntermediateField
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
    (AlgebraicClosure (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))
  /-- Identification with the standard finite-field extension of degree `n`. -/
  equivExtension : finiteResidueExtension k n.val ≃ₐ[
    IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))] layer
  /-- The layer has degree `n` over the base residue field. -/
  finrank_eq : Module.finrank
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))) layer = n.val

/-- Embed the standard finite-field extension into the fixed algebraic closure and take its field
range.  Galoisness and finite-dimensionality are transported across the range equivalence. -/
private noncomputable def canonicalResidueLayerData {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    CanonicalResidueLayerData k n := by
  letI : NeZero n.val := ⟨n.ne_zero⟩
  let κ := IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))
  let E := finiteResidueExtension k n.val
  let f : E →ₐ[κ] AlgebraicClosure κ := IsAlgClosed.lift
  let L : IntermediateField κ (AlgebraicClosure κ) := f.fieldRange
  let e : E ≃ₐ[κ] L := f.equivFieldRange
  letI : FiniteDimensional κ L :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  letI : IsGalois κ L := IsGalois.of_algEquiv e
  let layer : FiniteGaloisIntermediateField κ (AlgebraicClosure κ) :=
    { toIntermediateField := L
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  exact
    { neZero := inferInstance
      layer := layer
      equivExtension := e
      finrank_eq := (LinearEquiv.finrank_eq e.toLinearEquiv).symm.trans
        (FiniteField.finrank_extension κ (ringChar κ) n.val) }

/-- The canonical finite residue layers are nested when their degrees divide.  An embedding of the
smaller finite field into the larger one exists by the finite-field divisibility criterion; since
the smaller extension is normal, its image in the common algebraic closure is its original field
range. -/
private theorem canonicalResidueLayer_mono {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    (canonicalResidueLayerData (k := k) m).layer ≤
      (canonicalResidueLayerData (k := k) n).layer := by
  let κ := IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))
  let Dm := canonicalResidueLayerData (k := k) m
  let Dn := canonicalResidueLayerData (k := k) n
  let Em := Dm.layer
  let En := Dn.layer
  letI : Algebra κ Em := Em.algebra'
  letI : Algebra κ En := En.algebra'
  letI : Finite En := Module.finite_of_finite κ
  have hd : Module.finrank κ Em ∣ Module.finrank κ En := by
    rw [Dm.finrank_eq, Dn.finrank_eq]
    exact h
  let φ : Em →ₐ[κ] En := Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd hd)
  let g : Em →ₐ[κ] AlgebraicClosure κ := En.1.val.comp φ
  let σ : Em ≃ₐ[κ] Em :=
    Normal.algHomEquivAut κ (AlgebraicClosure κ) (E := Em) g
  intro x hx
  let xEm : Em := ⟨x, hx⟩
  let y : Em := σ.symm xEm
  have hinv :=
    (Normal.algHomEquivAut κ (AlgebraicClosure κ) (E := Em)).symm_apply_apply g
  have hgy : g y = x := by
    have happ := DFunLike.congr_fun hinv y
    rw [← happ]
    change ((σ y : Em) : AlgebraicClosure κ) = x
    exact congrArg Subtype.val (σ.apply_symm_apply xEm)
  dsimp [g] at hgy
  rw [← hgy]
  exact (φ y).property

/-- The divisibility-ordered canonical residue layers as a functor into finite Galois intermediate
fields of the fixed residue-field algebraic closure. -/
private noncomputable def canonicalResidueLayerFunctor {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    CategoryTheory.Functor CanonicalUnramifiedDegree
      (FiniteGaloisIntermediateField
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
        (AlgebraicClosure
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))) where
  obj n := (canonicalResidueLayerData (k := k) n).layer
  map f := CategoryTheory.homOfLE (canonicalResidueLayer_mono (k := k) f.le)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

set_option maxHeartbeats 400000 in
/-- A functorial identification of the residue fields of the canonical unramified tower with
finite Galois intermediate fields of the fixed residue-field algebraic closure.  The final field
records compatibility of the finite residue Galois maps with actual restriction in that closure. -/
structure CanonicalUnramifiedLayerResidueIdentification (k : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where
  /-- The finite residue-field object corresponding to each canonical unramified degree. -/
  residueFunctor : CategoryTheory.Functor CanonicalUnramifiedDegree
    (FiniteGaloisIntermediateField
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (AlgebraicClosure
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))))
  /-- The residue field of each packaged canonical layer is the corresponding functor value. -/
  identification : ∀ n : CanonicalUnramifiedDegree,
    let P := canonicalUnramifiedLayer_package (k := k) n
    letI : NeZero n.val := ⟨n.ne_zero⟩
    letI : ValuativeRel ↥(canonicalUnramifiedLayer (k := k) n.val) := P.valuativeRel
    letI : TopologicalSpace ↥(canonicalUnramifiedLayer (k := k) n.val) := P.topologicalSpace
    letI : IsNonarchimedeanLocalField
        ↥(canonicalUnramifiedLayer (k := k) n.val) := P.localField
    letI : FiniteDimensional k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
      P.finiteDimensional
    letI : IsGalois k ↥(canonicalUnramifiedLayer (k := k) n.val) := P.isGalois
    letI : ValuativeExtension k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
      P.valuativeExtension
    IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) n.val))) ≃ₐ[
        IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))]
          (residueFunctor.obj n).1
  /-- The finite residue Galois maps commute with restriction along every divisibility inclusion. -/
  restrictionSquare : ∀ {m n : CanonicalUnramifiedDegree} (h : m ≤ n),
    let Pm := canonicalUnramifiedLayer_package (k := k) m
    let Pn := canonicalUnramifiedLayer_package (k := k) n
    let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
    let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
    letI : ValuativeRel Um := Pm.valuativeRel
    letI : TopologicalSpace Um := Pm.topologicalSpace
    letI : IsNonarchimedeanLocalField Um := Pm.localField
    letI : FiniteDimensional k Um := Pm.finiteDimensional
    letI : IsGalois k Um := Pm.isGalois
    letI : ValuativeExtension k Um := Pm.valuativeExtension
    letI : ValuativeRel Un := Pn.valuativeRel
    letI : TopologicalSpace Un := Pn.topologicalSpace
    letI : IsNonarchimedeanLocalField Un := Pn.localField
    letI : FiniteDimensional k Un := Pn.finiteDimensional
    letI : IsGalois k Un := Pn.isGalois
    letI : ValuativeExtension k Un := Pn.valuativeExtension
    ∃ restriction : (Un ≃ₐ[k] Un) →* (Um ≃ₐ[k] Um),
      ∀ σ,
        ((finGaloisGroupFunctor
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
          (AlgebraicClosure
            (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))).map
          (residueFunctor.map (CategoryTheory.homOfLE h)).op)
            (AlgEquiv.autCongr (identification n) (residueGalHom k Un σ)) =
          AlgEquiv.autCongr (identification m)
            (residueGalHom k Um (restriction σ))

/-- **Canonical residue-field identification**: identify every packaged canonical layer with the
degree-matched field range in one residue algebraic closure.  Restriction on local automorphisms is
the transport of the actual finite-field restriction through the two residue Galois equivalences. -/
noncomputable def canonicalUnramifiedLayer_residueIdentification {k : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    CanonicalUnramifiedLayerResidueIdentification k := by
  let RF := canonicalResidueLayerFunctor (k := k)
  let identification : ∀ n : CanonicalUnramifiedDegree,
      let P := canonicalUnramifiedLayer_package (k := k) n
      letI : NeZero n.val := ⟨n.ne_zero⟩
      letI : ValuativeRel ↥(canonicalUnramifiedLayer (k := k) n.val) := P.valuativeRel
      letI : TopologicalSpace ↥(canonicalUnramifiedLayer (k := k) n.val) := P.topologicalSpace
      letI : IsNonarchimedeanLocalField
          ↥(canonicalUnramifiedLayer (k := k) n.val) := P.localField
      letI : FiniteDimensional k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
        P.finiteDimensional
      letI : IsGalois k ↥(canonicalUnramifiedLayer (k := k) n.val) := P.isGalois
      letI : ValuativeExtension k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
        P.valuativeExtension
      IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val))) ≃ₐ[
          IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))]
            (RF.obj n).1 := fun n => by
    let P := canonicalUnramifiedLayer_package (k := k) n
    letI : NeZero n.val := ⟨n.ne_zero⟩
    let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
    letI : ValuativeRel U := P.valuativeRel
    letI : TopologicalSpace U := P.topologicalSpace
    letI : IsNonarchimedeanLocalField U := P.localField
    letI : FiniteDimensional k U := P.finiteDimensional
    letI : IsGalois k U := P.isGalois
    letI : ValuativeExtension k U := P.valuativeExtension
    let κ := IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))
    letI : Algebra κ (finiteResidueExtension k n.val) := by
      dsimp [κ]
      infer_instance
    let eU : IsLocalRing.ResidueField ↥(Valuation.integer (valuation U)) ≃ₐ[κ]
        finiteResidueExtension k n.val :=
      FiniteField.algEquivExtension κ (ringChar κ) n.val
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation U)))
        (P.unramified.trans P.finrank_eq)
    exact eU.trans (canonicalResidueLayerData (k := k) n).equivExtension
  refine
    { residueFunctor := RF
      identification := identification
      restrictionSquare := ?_ }
  intro m n h
  let Pm := canonicalUnramifiedLayer_package (k := k) m
  let Pn := canonicalUnramifiedLayer_package (k := k) n
  let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
  let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
  letI : ValuativeRel Um := Pm.valuativeRel
  letI : TopologicalSpace Um := Pm.topologicalSpace
  letI : IsNonarchimedeanLocalField Um := Pm.localField
  letI : FiniteDimensional k Um := Pm.finiteDimensional
  letI : IsGalois k Um := Pm.isGalois
  letI : ValuativeExtension k Um := Pm.valuativeExtension
  letI : ValuativeRel Un := Pn.valuativeRel
  letI : TopologicalSpace Un := Pn.topologicalSpace
  letI : IsNonarchimedeanLocalField Un := Pn.localField
  letI : FiniteDimensional k Un := Pn.finiteDimensional
  letI : IsGalois k Un := Pn.isGalois
  letI : ValuativeExtension k Un := Pn.valuativeExtension
  let κ := IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))
  let en := identification n
  let em := identification m
  let targetRestriction : ((RF.obj n).1 ≃ₐ[κ] (RF.obj n).1) →*
      ((RF.obj m).1 ≃ₐ[κ] (RF.obj m).1) :=
    ((finGaloisGroupFunctor κ (AlgebraicClosure κ)).map
      (RF.map (CategoryTheory.homOfLE h)).op).hom.hom
  let rn := residueGalEquiv k Un Pn.unramified
  let rm := residueGalEquiv k Um Pm.unramified
  let restriction : (Un ≃ₐ[k] Un) →* (Um ≃ₐ[k] Um) :=
    rm.symm.toMonoidHom.comp
      ((AlgEquiv.autCongr em).symm.toMonoidHom.comp
        (targetRestriction.comp
          ((AlgEquiv.autCongr en).toMonoidHom.comp
            rn.toMonoidHom)))
  refine ⟨restriction, fun σ => ?_⟩
  change targetRestriction (AlgEquiv.autCongr en (rn σ)) =
    AlgEquiv.autCongr em (rm (restriction σ))
  simp only [restriction, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

/-- Finite Galois intermediate fields of a finite field's algebraic closure are determined by
their degree.  An embedding from one field to the other exists when the degrees agree, and
normality forces its image in the common algebraic closure to be the original subfield. -/
theorem finiteGaloisIntermediateField_eq_of_finrank_eq {F : Type*}
    [Field F] [Finite F]
    (E M : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (hfin : Module.finrank F E = Module.finrank F M) : E = M := by
  letI : Algebra F E := E.algebra'
  letI : Algebra F M := M.algebra'
  letI : Finite M := Module.finite_of_finite F
  have hd : Module.finrank F E ∣ Module.finrank F M := hfin ▸ dvd_refl _
  let φ : E →ₐ[F] M := Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd hd)
  let g : E →ₐ[F] AlgebraicClosure F := M.1.val.comp φ
  let σ : E ≃ₐ[F] E :=
    Normal.algHomEquivAut F (AlgebraicClosure F) (E := E) g
  have hle : E.1 ≤ M.1 := by
    intro x hx
    let xE : E := ⟨x, hx⟩
    let y : E := σ.symm xE
    have hinv :=
      (Normal.algHomEquivAut F (AlgebraicClosure F) (E := E)).symm_apply_apply g
    have hgy : g y = x := by
      have happ := DFunLike.congr_fun hinv y
      rw [← happ]
      change ((σ y : E) : AlgebraicClosure F) = x
      exact congrArg Subtype.val (σ.apply_symm_apply xE)
    dsimp [g] at hgy
    rw [← hgy]
    exact (φ y).property
  apply FiniteGaloisIntermediateField.val_injective
  exact IntermediateField.eq_of_le_of_finrank_eq hle hfin

end LocalFieldBasics
