import Otriangle.LFB.Extension.UnitGroupExtension
import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.GaloisAction.FixedFieldLocal
import Otriangle.LFB.GaloisAction.GaloisLocalExtension
import Otriangle.LFB.GaloisAction.GalEquivExpLog
import Otriangle.LFB.Cohomology.IntegerCohomology
import Otriangle.LFB.Cohomology.ResidueCohomology
import Otriangle.LFB.Tate.Corestriction
import Otriangle.LFB.Tate.Devissage

/-!
# WP5（p-進限定）: 深部単数 `U⁽ⁿ⁾ ≅ 𝓂[L]^n` の Rep ℤ Gal 同型（CP5-4-C）

有限 Galois 局所拡大 `L/k`（ℚ_p 上の塔 `ℚ_p ⊆ k ⊆ L`・**char-0 = p-進限定**）における、
深部 norm-ball 単数部分群 `U_c = {u : 𝒪[L]ˣ | spectralNorm(u−1) ≤ c}`（`c < 1`）と加法 ball
`B_c = {x : L | spectralNorm(x) ≤ c}` の間の **Gal 同変（Rep ℤ Gal）同型**を構成する。

- **消費**: WP3 `normBallUnitsEquivBall`（単一体 `MulEquiv` `U_c ≃* Multiplicative B_c`・c 固定）を
  `L` に instantiate し、CP-AB（`GalEquivExpLog`）の Gal 同変 exp/log
  `kLog_algEquiv`/`kExp_algEquiv`・`spectralNorm_algEquiv` で **Rep ℤ Gal 同型に昇格**する。
- **器**: `GaloisLocalExtension`（2026-07 整理済み）の `galMulSemiringAction`（`σ` の 𝒪[L] 保存）・
  `galMulDistribMulActionUnits`（単数への作用）・`galIntegerUnits`（`Rep ℤ Gal`）を利用。

## スコープと `c` の扱い（tripwire (β) の honest 回避）

`normBallUnitsEquivBall` は **strict 整数冪条件 `c^(p−1)·p < 1` を仮説 `hcp` として取る**（付値語彙で
`n > e/(p−1)`・教科書の exp 同型域に対応）。本 CP は WP3 の API をそのまま踏襲し、**`c` を抽象パラメータ・
`hcp` を仮説のまま**にして同型を述べる。これにより CP5-4b2 の tripwire **(β)**（`𝓂[L]^n = ball(|π|ⁿ)` への
具体化で分岐指数 `e` が入る numeric 橋）に触れずに済む（`c = |π|ⁿ` への特殊化＝(β) は本 CP のスコープ外・
CP-4-E/後続で合流）。〔手計算：`c^(p−1)·p < 1 ⟺ n > e/(p−1)` の対応は WP3 の設計注に既述〕

## 罠 #1（ambient 付値位相 vs spectral 位相）と defeq

`kLog_algEquiv` は `letI := spectralNontriviallyNormedField p L`、`normBallUnitsEquivBall` の内部は
`letI := spectralNormedField p L` で `kLog`/`kExp` を計算する。前者は後者を継承した bundle
（`{ spectralNormedField p L with non_trivial := … }`）ゆえ underlying `NormedField` は defeq で、
`kLog` の値は一致する（`equivariance` の証明が `(kLog_algEquiv …).symm` の `exact` 一発で閉じることで実測）。

## 主結果

- `galSMul_mem_normBallSubmodule` / `galSMul_mem_normBallUnits`: `σ ∈ Gal(L/k)` の sub-object 保存
  （`spectralNorm_algEquiv` で 2-3 手・Gal 安定性）。
- 作用インスタンス: `DistribMulAction (L ≃ₐ[k] L) ↥B_c`・`MulDistribMulAction (L ≃ₐ[k] L) ↥U_c`。
- `deepBallRep` / `deepUnitsRep`: `Rep ℤ Gal(L/k)`（加法 ball・乗法単数 sub-Rep）。
- `normBallUnitsEquivBall_galSMul`: `MulEquiv` の Gal 同変性（CP-AB `kLog_algEquiv` の消費）。
- **`deepUnitsRepIsoBall`**（本丸）: `deepUnitsRep ≅ deepBallRep`（`Rep ℤ Gal` の同型）。
- `isZero_tate_higherUnits`: 深部消滅から graded 短完全列を有限回下降して `U⁽¹⁾` の
  Tate コホモロジー消滅を得る。
- `isZero_tate_integerUnits`: 単数の剰余短完全列と巡回群の周期性から整数単数群の
  Tate コホモロジーを全非零整数次数で消す。
- `isZero_tate_integerUnits_all`: 次数 0 を周期性で次数 2 に移し、整数単数群を全整数次数で消す。
- `tateUnitsOrdIso` / `tate_units_iso_ord`: 付値短完全列から得る正準同型とその存在 wrapper。
- `invUnramified` / `inv_unramified_iso` / `inv_unramified`: arithmetic Frobenius で正規化した
  `Ĥ²(Gal(L/k), Lˣ) ≅ ℤ/[L:k]ℤ` の同型とその存在形。
- `tateNakayamaLocalIso` / `tateNakayama_local`: Frobenius で正規化した周期性と
  `inv_unramified_iso` を合成する `Ĥ⁻²(Gal(L/k), ℤ) ≅ Ĥ⁰(Gal(L/k), Lˣ)`。
- `repNorm_eq_algebraNorm`: `galUnits` の representation norm と体ノルムの同定。
- `repNorm_range_eq_fieldNorm_range`: representation norm 像と体ノルム像の加法群同型。
- `galUnits_resIso_fixedField`: 部分群への restriction と上側固定体拡大の単元表現の同型。
- `tate_zero_units_iso_normQuotient`: 単元係数の `Ĥ⁰` と体ノルム商の同型。
- `tateH2InfRes_units`: 正規部分群に対する単元係数の `Ĥ²` inflation--restriction。
- `tate_two_units_primary_restrict_mono`: Sylow restriction の p-primary 成分上の単射性。
- `artinTower_unramified`: 不分岐有限層の同型を v1 Artin 塔の入力として公開する。
- `towerAutHom` / `towerAutHom_arithFrobenius`: 塔の Galois restriction と、不分岐塔での
  arithmetic Frobenius 保存。
- `fundamentalClass` / `inv_fundamentalClass_eq_one`: 不分岐拡大の基本類と、
  不変量同型の下で `1` に対応することによる特徴付け。

## 宇宙

加法 ball・乗法 ball・同変性の層は任意宇宙で成り立つ（`Type u`）。`towerAutHom` は体三つの宇宙が
完全に独立でよい。それ以外の層は `tateCohomology`（係数環・群・台加群を同一宇宙に強制）または
mathlib の `groupCohomology.norm_ofAlgebraAutOnUnits_eq`（`Type 0` 固定）を経由するので、
`ℤ` 係数のまま `Type 0` に留まる。
-/

open scoped NNReal Nat
open ValuativeRel CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

namespace LocalFieldBasics

noncomputable section

universe u v w

section NormIdentification

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]

/-- Restricting the Galois-unit representation to a subgroup agrees with the unit representation
for the extension over its fixed field, transported along the subgroup--Galois-group equivalence. -/
noncomputable def galUnits_resIso_fixedField (H : Subgroup (L ≃ₐ[k] L)) :
    Rep.res H.subtype (galUnits k L) ≅
      Rep.res (IntermediateField.subgroupEquivAlgEquiv H).toMonoidHom
        (galUnits (IntermediateField.fixedField H) L) :=
  eqToIso (subgroupUnitsRep_eq (k := k) (L := L) H).symm

/-- The representation norm on Galois units is the field norm after extending the resulting unit
from `k` back to `L`.

Proved by combining:
- `groupCohomology.norm_ofAlgebraAutOnUnits_eq`, which computes the representation norm on the
  underlying unit;
- `fieldNormUnits`, which packages `Algebra.norm` on unit groups. -/
theorem repNorm_eq_algebraNorm (x : Lˣ) :
    (galUnits k L).norm.hom (Additive.ofMul x) =
      Additive.ofMul (Units.map (algebraMap k L).toMonoidHom
        (fieldNormUnits (k := k) (L := L) x)) := by
  apply Additive.toMul.injective
  apply Units.ext
  have h := groupCohomology.norm_ofAlgebraAutOnUnits_eq (K := k) (L := L) x
  simp only [Rep.toAdditive_apply, Rep.toAdditive_symm_apply] at h
  refine h.trans ?_
  rfl

/-- Extending units along `k → L` identifies the range of the field norm with the range of the
representation norm on `galUnits k L`.

Proved by restricting the additive homomorphism induced by `Units.map (algebraMap k L)` to the two
ranges. Surjectivity follows from `repNorm_eq_algebraNorm`, and injectivity follows from the
injectivity of the algebra map. -/
noncomputable def repNorm_range_eq_fieldNorm_range :
    Additive (fieldNormUnits (k := k) (L := L)).range ≃+
      LinearMap.range (galUnits k L).norm.hom.toLinearMap := by
  let e : Additive (fieldNormUnits (k := k) (L := L)).range →+
      LinearMap.range (galUnits k L).norm.hom.toLinearMap :=
    ((Units.map (algebraMap k L).toMonoidHom).comp
      (fieldNormUnits (k := k) (L := L)).range.subtype).toAdditive.codRestrict _ (fun y => by
        obtain ⟨x, hx⟩ := y.toMul.2
        refine ⟨Additive.ofMul x, ?_⟩
        exact (repNorm_eq_algebraNorm (k := k) (L := L) x).trans
          (congrArg (fun z => Additive.ofMul
            (Units.map (algebraMap k L).toMonoidHom z)) hx))
  refine AddEquiv.ofBijective e ⟨?_, ?_⟩
  · intro y₁ y₂ h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply (algebraMap k L).injective
    exact congrArg (fun z : LinearMap.range (galUnits k L).norm.hom.toLinearMap =>
      ((Additive.toMul z.1 : Lˣ) : L)) h
  · intro z
    obtain ⟨x, hx⟩ := z.2
    let y : Additive (fieldNormUnits (k := k) (L := L)).range :=
      Additive.ofMul ⟨fieldNormUnits (k := k) (L := L) (Additive.toMul x),
        ⟨Additive.toMul x, rfl⟩⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    rw [← hx]
    exact (repNorm_eq_algebraNorm (k := k) (L := L) (Additive.toMul x)).symm

/-- The additive group of Galois-invariant units is equivalent to the additive group of base-field
units.  The fixed field of the full Galois group is transported to the bottom intermediate field,
then identified with the base field. -/
private noncomputable def galUnitsInvariantsAddEquiv :
    Representation.invariants (galUnits k L).ρ ≃+ Additive kˣ := by
  let eTop : Representation.invariants (galUnits k L).ρ ≃+
      Representation.invariants
        ((galUnits k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) :=
    { toFun := fun x => ⟨x.1, fun g => x.2 g.1⟩
      invFun := fun x => ⟨x.1, fun g => x.2 ⟨g, Subgroup.mem_top g⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun _ _ => rfl }
  let hff : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) =
      (⊥ : IntermediateField k L) := IsGalois.fixedField_top
  let eField : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) ≃ₐ[k] k :=
    (IntermediateField.equivOfEq hff).trans (IntermediateField.botEquiv k L)
  let eMulTop : Multiplicative (Representation.invariants
      ((galUnits k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype)) ≃* kˣ :=
    (units_fixedPoints_eq_fixedField_units (k := k) (L := L)
      (⊤ : Subgroup (L ≃ₐ[k] L))).trans (Units.mapEquiv eField.toMulEquiv)
  let eAddTop : Representation.invariants
      ((galUnits k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) ≃+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (eMulTop (Multiplicative.ofAdd x))
      invFun := fun u => (eMulTop.symm u.toMul).toAdd
      left_inv := fun x =>
        congrArg Multiplicative.toAdd (eMulTop.left_inv (Multiplicative.ofAdd x))
      right_inv := fun u => congrArg Additive.ofMul (eMulTop.right_inv u.toMul)
      map_add' := fun x y => by
        apply Additive.toMul.injective
        exact eMulTop.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
  exact eTop.trans eAddTop

/-- Extending an invariant base-field unit back to `L` recovers its ambient Galois-invariant unit. -/
private lemma algebraMap_galUnitsInvariantsAddEquiv
    (x : Representation.invariants (galUnits k L).ρ) :
    algebraMap k L
        (((galUnitsInvariantsAddEquiv (k := k) (L := L) x).toMul : kˣ) : k) =
      ((Additive.toMul (show Additive Lˣ from x.1) : Lˣ) : L) := by
  let xTop : Representation.invariants
      ((galUnits k L).ρ.comp (⊤ : Subgroup (L ≃ₐ[k] L)).subtype) :=
    ⟨x.1, fun g => x.2 g.1⟩
  let hff : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) =
      (⊥ : IntermediateField k L) := IsGalois.fixedField_top
  let eField : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) ≃ₐ[k] k :=
    (IntermediateField.equivOfEq hff).trans (IntermediateField.botEquiv k L)
  let u := units_fixedPoints_eq_fixedField_units (k := k) (L := L)
    (⊤ : Subgroup (L ≃ₐ[k] L)) (Multiplicative.ofAdd xTop)
  have heField (z : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L))) :
      algebraMap k L (eField z) = (z : L) := by
    let y : (⊥ : IntermediateField k L) := IntermediateField.equivOfEq hff z
    have hy := congrArg (fun w : (⊥ : IntermediateField k L) => (w : L))
      ((IntermediateField.botEquiv k L).symm_apply_apply y)
    change algebraMap k L (IntermediateField.botEquiv k L y) = (y : L) at hy
    change algebraMap k L
      (IntermediateField.botEquiv k L (IntermediateField.equivOfEq hff z)) = (z : L)
    exact hy
  change algebraMap k L ((Units.mapEquiv eField.toMulEquiv u : kˣ) : k) = _
  rw [Units.coe_mapEquiv]
  exact heField u.val

/-- The concrete invariant kernel in the Tate `H⁰` short complex is linearly equivalent to the
additive group of base-field units. -/
private noncomputable def galUnitsInvariantsLinearEquiv :
    LinearMap.ker (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (galUnits k L)).g) ≃ₗ[ℤ] Additive kˣ :=
  (LinearEquiv.ofEq _ _
      (Rep.TateLowDegree.tateH0_ker_eq_invariants (galUnits k L))).trans
    ((galUnitsInvariantsAddEquiv (k := k) (L := L)).toIntLinearEquiv
      (modM := (Representation.invariants (galUnits k L).ρ).module))

/-- Under `galUnitsInvariantsLinearEquiv`, the representation norm is the field norm. -/
private lemma galUnitsInvariantsLinearEquiv_norm (x : Additive Lˣ) :
    galUnitsInvariantsLinearEquiv (k := k) (L := L)
        ((Rep.TateLowDegree.shortComplexH0 (galUnits k L)).moduleCatToCycles x) =
      Additive.ofMul (fieldNormUnits (k := k) (L := L) x.toMul) := by
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap k L).injective
  have hnorm := congrArg (fun z : Additive Lˣ => (z.toMul : L))
    (repNorm_eq_algebraNorm (k := k) (L := L) x.toMul)
  calc
    algebraMap k L
        (((galUnitsInvariantsLinearEquiv (k := k) (L := L)
          ((Rep.TateLowDegree.shortComplexH0 (galUnits k L)).moduleCatToCycles x)).toMul : kˣ) : k) =
        ((Additive.toMul (show Additive Lˣ from
          ((Rep.TateLowDegree.shortComplexH0 (galUnits k L)).moduleCatToCycles x).1) : Lˣ) : L) :=
      algebraMap_galUnitsInvariantsAddEquiv
        (k := k) (L := L)
        ((LinearEquiv.ofEq _ _
          (Rep.TateLowDegree.tateH0_ker_eq_invariants (galUnits k L)))
          ((Rep.TateLowDegree.shortComplexH0 (galUnits k L)).moduleCatToCycles x))
    _ = algebraMap k L ((fieldNormUnits (k := k) (L := L) x.toMul : kˣ) : k) := hnorm

/-- The degree-zero Tate cohomology of the Galois-unit representation is the quotient of the
base-field unit group by the image of the field norm.

Proved by combining:
- `Rep.TateLowDegree.tateH0Iso`, which presents Tate `H⁰` as invariants modulo representation norms;
- `units_fixedPoints_eq_fixedField_units` at the full Galois group and `IsGalois.fixedField_top`;
- `repNorm_eq_algebraNorm`, which identifies the two norm images. -/
noncomputable def tate_zero_units_iso_normQuotient :
    tateCohomology (galUnits k L) 0 ≅
      ModuleCat.of ℤ (Additive (kˣ ⧸
        (Units.map (Algebra.norm k : L →* k)).range)) := by
  let S := Rep.TateLowDegree.shortComplexH0 (galUnits k L)
  let P := LinearMap.range S.moduleCatToCycles
  let Q := (fieldNormUnits (k := k) (L := L)).range.toAddSubgroup.toIntSubmodule
  let e : LinearMap.ker (ModuleCat.Hom.hom S.g) ≃ₗ[ℤ] Additive kˣ := by
    simpa [S] using galUnitsInvariantsLinearEquiv (k := k) (L := L)
  have e_norm (z : S.X₁) :
      e (S.moduleCatToCycles z) =
        Additive.ofMul (fieldNormUnits (k := k) (L := L)
          (show Additive Lˣ from z).toMul) := by
    simpa [e, S] using galUnitsInvariantsLinearEquiv_norm
      (k := k) (L := L) (show Additive Lˣ from z)
  have hPQ : P.map e.toLinearMap = Q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      change (e (S.moduleCatToCycles z)).toMul ∈
        (fieldNormUnits (k := k) (L := L)).range
      rw [e_norm]
      exact ⟨(show Additive Lˣ from z).toMul, rfl⟩
    · intro hy
      change y.toMul ∈ (fieldNormUnits (k := k) (L := L)).range at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨S.moduleCatToCycles (Additive.ofMul z), ⟨Additive.ofMul z, rfl⟩, ?_⟩
      exact e_norm (Additive.ofMul z)
  refine Rep.TateLowDegree.tateH0Iso (galUnits k L) ≪≫ ?_
  apply LinearEquiv.toModuleIso
  let qAdd : (LinearMap.ker (ModuleCat.Hom.hom S.g) ⧸ P) ≃+
      Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range) := by
    exact (Submodule.Quotient.equiv P Q e hPQ).toAddEquiv.trans
      (by
        simpa [Q] using
          (show (Additive kˣ ⧸
              (fieldNormUnits (k := k) (L := L)).range.toAddSubgroup.toIntSubmodule) ≃+
              Additive (kˣ ⧸ (fieldNormUnits (k := k) (L := L)).range) from
            AddEquiv.refl _))
  exact qAdd.toIntLinearEquiv

/-- Every degree-zero Tate class represented by an invariant Galois unit is sent to the
class of the corresponding base-field unit in norm-quotient coordinates. -/
theorem tate_zero_units_iso_normQuotient_tateH0π_rep
    {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    (x : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnits k L)).g)) :
    ∃ u : kˣ,
      Units.map (algebraMap k L).toMonoidHom u =
          (show Additive Lˣ from x.1).toMul ∧
      (tate_zero_units_iso_normQuotient (k := k) (L := L)).hom
          (Rep.TateLowDegree.tateH0π (galUnits k L) x) =
        Additive.ofMul
          ((QuotientGroup.mk'
            (Units.map (Algebra.norm k : L →* k)).range) u) := by
  let S := Rep.TateLowDegree.shortComplexH0 (galUnits k L)
  let xInv : Representation.invariants (galUnits k L).ρ :=
    ⟨x.1, by
      rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact x.2⟩
  let u : kˣ := (galUnitsInvariantsAddEquiv (k := k) (L := L) xInv).toMul
  refine ⟨u, ?_, ?_⟩
  · apply Units.ext
    simpa [u, xInv] using
      algebraMap_galUnitsInvariantsAddEquiv (k := k) (L := L) xInv
  · have htate :
        (Rep.TateLowDegree.tateH0Iso (galUnits k L)).hom
            (Rep.TateLowDegree.tateH0π (galUnits k L) x) =
          Submodule.Quotient.mk x := by
      change ModuleCat.Hom.hom S.moduleCatHomologyIso.hom
          (ModuleCat.Hom.hom
            (Rep.TateLowDegree.tateH0IsoHomology (galUnits k L)).hom
            (ModuleCat.Hom.hom
              (Rep.TateLowDegree.tateH0IsoHomology (galUnits k L)).inv
              (S.homologyπ (S.moduleCatCyclesIso.inv x)))) = _
      rw [Iso.inv_hom_id_apply]
      change ModuleCat.Hom.hom
          (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫
            S.moduleCatHomologyIso.hom) x = _
      rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    change ((Rep.TateLowDegree.tateH0Iso (galUnits k L) ≪≫ _).hom
      (Rep.TateLowDegree.tateH0π (galUnits k L) x)) = _
    rw [Iso.trans_hom, ConcreteCategory.comp_apply, htate]
    let e : LinearMap.ker (ModuleCat.Hom.hom S.g) ≃ₗ[ℤ] Additive kˣ := by
      simpa [S] using galUnitsInvariantsLinearEquiv (k := k) (L := L)
    have e_norm (z : S.X₁) :
        e (S.moduleCatToCycles z) =
          Additive.ofMul (fieldNormUnits (k := k) (L := L)
            (show Additive Lˣ from z).toMul) := by
      simpa [e, S] using galUnitsInvariantsLinearEquiv_norm
        (k := k) (L := L) (show Additive Lˣ from z)
    have hPQ :
        (LinearMap.range S.moduleCatToCycles).map e.toLinearMap =
          (fieldNormUnits (k := k) (L := L)).range.toAddSubgroup.toIntSubmodule := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        change (e (S.moduleCatToCycles z)).toMul ∈
          (fieldNormUnits (k := k) (L := L)).range
        rw [e_norm]
        exact ⟨(show Additive Lˣ from z).toMul, rfl⟩
      · intro hy
        change y.toMul ∈ (fieldNormUnits (k := k) (L := L)).range at hy
        obtain ⟨z, rfl⟩ := hy
        refine ⟨S.moduleCatToCycles (Additive.ofMul z), ⟨Additive.ofMul z, rfl⟩, ?_⟩
        exact e_norm (Additive.ofMul z)
    change (Submodule.Quotient.equiv
      (LinearMap.range S.moduleCatToCycles)
      ((fieldNormUnits (k := k) (L := L)).range.toAddSubgroup.toIntSubmodule)
      e hPQ)
        (Submodule.Quotient.mk x) = _
    change ((LinearMap.range S.moduleCatToCycles).mapQ
      ((fieldNormUnits (k := k) (L := L)).range.toAddSubgroup.toIntSubmodule)
      e.toLinearMap (by
        intro y hy
        rw [← hPQ]
        exact ⟨y, hy, rfl⟩)) (Submodule.Quotient.mk x) = _
    rw [Submodule.mapQ_apply]
    have hex : e x = Additive.ofMul u := by
      apply Additive.toMul.injective
      rfl
    exact (congrArg (fun y : Additive kˣ => Submodule.Quotient.mk y) hex).trans (by rfl)

end NormIdentification

section InflationRestriction

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L]

/-- For a normal subgroup of the Galois group, inflation on unit-valued Tate `H²` is
injective and its image is the kernel of restriction.

Hilbert 90 over the subgroup fixed field supplies the degree-one vanishing required by the
ordinary `H²` inflation--restriction theorem.  The result is then transported through the
positive-degree comparison between Tate and ordinary group cohomology. -/
theorem tateH2InfRes_units (N : Subgroup (L ≃ₐ[k] L)) [N.Normal]
    [Fintype N] [Fintype ((L ≃ₐ[k] L) ⧸ N)] :
    Function.Injective (tateInfH2 (galUnits k L) N) ∧
      Function.Exact (tateInfH2 (galUnits k L) N)
        (tateResH2 (galUnits k L) N) := by
  let K := IntermediateField.fixedField N
  let eH1 :
      groupCohomology (Rep.res N.subtype (galUnits k L)) 1 ≅
        groupCohomology (galUnits K L) 1 :=
    groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv N)
      (LinearEquiv.refl ℤ (Additive Lˣ)) (by intro g; rfl) 1
  have hTate : IsZero (tateCohomology (galUnits K L) 1) :=
    tate_one_units_isZero
  have hOrdTop : IsZero (groupCohomology (galUnits K L) 1) :=
    ((TateCohomology.isoGroupCohomology 1).app (galUnits K L)).isZero_iff.mp hTate
  have h1 : IsZero (groupCohomology (Rep.res N.subtype (galUnits k L)) 1) :=
    eH1.isZero_iff.mpr hOrdTop
  have hInf := infH2_mono_of_H1IsZero (galUnits k L) N h1
  have hExact := infRes_exact_of_H1IsZero (galUnits k L) N h1
  let eQ : tateCohomology ((galUnits k L).quotientToInvariants N) 2 ≅
      (Rep.quotientToInvariantsFunctor ℤ N ⋙
        groupCohomology.functor ℤ ((L ≃ₐ[k] L) ⧸ N) 2).obj (galUnits k L) :=
    (TateCohomology.isoGroupCohomology 2).app
        ((galUnits k L).quotientToInvariants N) ≪≫ eqToIso (by rfl)
  let eG := (TateCohomology.isoGroupCohomology 2).app (galUnits k L)
  let eN : tateCohomology (Rep.res N.subtype (galUnits k L)) 2 ≅
      (Rep.resFunctor N.subtype ⋙ groupCohomology.functor ℤ N 2).obj (galUnits k L) :=
    (TateCohomology.isoGroupCohomology 2).app
        (Rep.res N.subtype (galUnits k L)) ≪≫ eqToIso (by rfl)
  constructor
  · have eQ_hom_injective :=
      (ModuleCat.mono_iff_injective eQ.hom).mp (inferInstance : Mono eQ.hom)
    have eG_inv_injective :=
      (ModuleCat.mono_iff_injective eG.inv).mp (inferInstance : Mono eG.inv)
    intro x y hxy
    apply eQ_hom_injective
    apply hInf
    apply eG_inv_injective
    change eG.inv
        ((groupCohomology.infNatTrans ℤ N 2).app (galUnits k L) (eQ.hom x)) =
      eG.inv
        ((groupCohomology.infNatTrans ℤ N 2).app (galUnits k L) (eQ.hom y)) at hxy
    exact hxy
  · have h₁₂ :
        (tateInfH2 (galUnits k L) N).hom ∘ₗ eQ.symm.toLinearEquiv =
          eG.symm.toLinearEquiv ∘ₗ
            ((groupCohomology.infNatTrans ℤ N 2).app (galUnits k L)).hom := by
      apply LinearMap.ext
      intro x
      change eG.inv
          ((groupCohomology.infNatTrans ℤ N 2).app (galUnits k L)
            (eQ.hom (eQ.inv x))) =
        eG.inv ((groupCohomology.infNatTrans ℤ N 2).app (galUnits k L) x)
      rw [eQ.inv_hom_id_apply]
    have h₂₃ :
        (tateResH2 (galUnits k L) N).hom ∘ₗ eG.symm.toLinearEquiv =
          eN.symm.toLinearEquiv ∘ₗ
            ((groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k L)).hom := by
      apply LinearMap.ext
      intro x
      change eN.inv
          ((groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k L)
            (eG.hom (eG.inv x))) =
        eN.inv ((groupCohomology.resNatTrans ℤ N.subtype 2).app (galUnits k L) x)
      rw [eG.inv_hom_id_apply]
    exact Function.Exact.of_ladder_linearEquiv_of_exact h₁₂ h₂₃ hExact

end InflationRestriction

section PrimaryRestriction

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L]

/-- Restriction to a p-Sylow subgroup is injective on the p-primary component of
unit-valued Tate `H²`.

The restriction--corestriction composite is multiplication by the Sylow index.  Since that
index is prime to `p`, multiplication by it is an equivalence on the p-primary subgroup. -/
theorem tate_two_units_primary_restrict_mono (p : ℕ) [Fact p.Prime]
    (P : Sylow p (L ≃ₐ[k] L)) :
    letI : Fintype P := Fintype.ofFinite P
    Function.Injective (fun x : AddCommGroup.primaryComponent
        ↥(tateCohomology (galUnits k L) 2) p =>
      tateResH2 (galUnits k L) (P : Subgroup (L ≃ₐ[k] L)) x.1) := by
  letI : Fintype P := Fintype.ofFinite P
  let H : Subgroup (L ≃ₐ[k] L) := P
  intro x y hres
  have hCorRes := tate_res_comp_coresH2_eq_index (galUnits k L) H
  have hmul (z : ↥(tateCohomology (galUnits k L) 2)) :
      tateCoresH2 (galUnits k L) H (tateResH2 (galUnits k L) H z) =
        H.index • z := by
    have h := congrArg (fun f => f.hom z) hCorRes
    simpa [Category.assoc] using h
  have hIndexAmbient : H.index • x.1 = H.index • y.1 := by
    have hresH :
        tateResH2 (galUnits k L) H x.1 = tateResH2 (galUnits k L) H y.1 := by
      simpa [H] using hres
    rw [← hmul x.1, ← hmul y.1, hresH]
  have hIndex : H.index • x = H.index • y := by
    apply Subtype.ext
    exact hIndexAmbient
  have hcop : p.Coprime H.index :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index
  let X := AddCommGroup.primaryComponent
    ↥(tateCohomology (galUnits k L) 2) p
  have hpg : IsPGroup p (Multiplicative X) := by
    intro z
    obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp z.toAdd.property
    refine ⟨m, ?_⟩
    apply Multiplicative.toAdd.injective
    change p ^ m • z.toAdd = 0
    apply Subtype.ext
    exact hm
  have hpow :
      hpg.powEquiv hcop (Multiplicative.ofAdd x) =
        hpg.powEquiv hcop (Multiplicative.ofAdd y) := by
    simp only [IsPGroup.powEquiv_apply]
    apply Multiplicative.toAdd.injective
    change H.index • x = H.index • y
    exact hIndex
  exact Multiplicative.ofAdd.injective ((hpg.powEquiv hcop).injective hpow)

end PrimaryRestriction

section AdditiveBall

variable (p : ℕ) [hp : Fact p.Prime]
variable {k L : Type u}
  [Field k] [Field L] [Algebra k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] L]

variable {c : ℝ} (hc0 : 0 ≤ c)

/-! ## Gal 安定性（sub-object 保存・tripwire (γ') は 2-3 手で clean）

`σ ∈ Gal(L/k)` は `spectralNorm ℚ_[p] L` を保存する（`spectralNorm_algEquiv`・CP-AB）。
これから加法 ball `B_c` と単数 ball `U_c` の Gal 安定性が即従する。 -/

/-- **加法 ball `B_c` の Gal 安定性**: `σ x ∈ B_c`（`x ∈ B_c`）。`spectralNorm_algEquiv` で即。 -/
theorem galSMul_mem_normBallSubmodule (σ : L ≃ₐ[k] L) {x : L}
    (hx : x ∈ normBallSubmodule p L c hc0) : σ x ∈ normBallSubmodule p L c hc0 := by
  rw [mem_normBallSubmodule_iff] at hx ⊢
  rwa [spectralNorm_algEquiv p σ x]

/-! ## 加法側 sub-Rep: `𝓂[L]^n = B_c` を `Rep ℤ Gal(L/k)` として立てる -/

/-- `Gal(L/k)` の加法 ball `B_c` への作用（`σ` が付値を保存＝ball を保存）。 -/
instance galSMulNormBallSubmodule : SMul (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0) where
  smul σ x := ⟨σ (x : L), galSMul_mem_normBallSubmodule p hc0 σ x.2⟩

@[simp] theorem coe_galSMulNormBallSubmodule (σ : L ≃ₐ[k] L)
    (x : ↥(normBallSubmodule p L c hc0)) :
    ((σ • x : ↥(normBallSubmodule p L c hc0)) : L) = σ x := rfl

/-- 加法 ball 上の Galois スカラー作用は群作用をなす。 -/
instance : MulAction (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0) where
  one_smul x := Subtype.ext (by simp)
  mul_smul σ τ x := Subtype.ext (by simp)

/-- 加法 ball 上の Galois 作用は加法を保つ。 -/
instance : DistribMulAction (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0) where
  smul_zero σ := Subtype.ext (by simp)
  smul_add σ x y := Subtype.ext (by simp)

/-- `σ` は加法的ゆえ ℤ-スカラー倍と可換（`Rep ℤ` 化に必要な `SMulCommClass`）。 -/
instance smulCommClassNormBallSubmodule :
    SMulCommClass (L ≃ₐ[k] L) ℤ ↥(normBallSubmodule p L c hc0) where
  smul_comm σ n x := by
    apply Subtype.ext
    rw [coe_galSMulNormBallSubmodule, SetLike.val_smul_of_tower, SetLike.val_smul_of_tower,
      coe_galSMulNormBallSubmodule, map_zsmul]

/-- **加法側 sub-Rep**: `𝓂[L]^n = B_c` の `Rep ℤ Gal(L/k)`（台加群 `↥B_c`）。
CP-4-D の `𝒪[L]⁺` Rep とは `B_c ↪ 𝒪[L]⁺`（`normBallSubmodule_le_integer`）で接続予定
（加法 acyclic の消費は CP-4-E で合流）。 -/
abbrev deepBallRep : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.ofDistribMulAction ℤ (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0)

end AdditiveBall

section MultiplicativeBall

variable (p : ℕ) [hp : Fact p.Prime]
variable {k L : Type u}
  [Field k] [Field L] [Algebra k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] L]
variable {c : ℝ} (hc0 : 0 ≤ c)
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [ValuativeExtension ℚ_[p] L]

/-! ## 乗法側 sub-Rep: `U⁽ⁿ⁾ = U_c` を `Rep ℤ Gal(L/k)` として立てる -/

/-- **単数 ball `U_c` の Gal 安定性**: `σ • u ∈ U_c`（`u ∈ U_c`）。
`((σ • u : 𝒪[L]ˣ) : L) = σ (u : L)`（rfl）と `σ 1 = 1`・`spectralNorm_algEquiv` で即。 -/
theorem galSMul_mem_normBallUnits {hc1 : c < 1} (σ : L ≃ₐ[k] L) {u : 𝒪[L]ˣ}
    (hu : u ∈ normBallUnits p L c hc0 hc1) : (σ • u) ∈ normBallUnits p L c hc0 hc1 := by
  rw [mem_normBallUnits_iff] at hu ⊢
  have hcoe : (((σ • u : 𝒪[L]ˣ) : 𝒪[L]) : L) = σ ((u : 𝒪[L]) : L) := rfl
  rw [hcoe, show σ ((u : 𝒪[L]) : L) - 1 = σ (((u : 𝒪[L]) : L) - 1) by rw [map_sub, map_one],
    spectralNorm_algEquiv p σ]
  exact hu

/-- `Gal(L/k)` の単数 ball `U_c` への作用（器 `galMulDistribMulActionUnits` の制限・Gal 安定）。 -/
instance galSMulNormBallUnits {hc1 : c < 1} :
    SMul (L ≃ₐ[k] L) ↥(normBallUnits p L c hc0 hc1) where
  smul σ u := ⟨σ • (u : 𝒪[L]ˣ), galSMul_mem_normBallUnits p hc0 σ u.2⟩

@[simp] theorem coe_galSMulNormBallUnits {hc1 : c < 1} (σ : L ≃ₐ[k] L)
    (u : ↥(normBallUnits p L c hc0 hc1)) :
    ((σ • u : ↥(normBallUnits p L c hc0 hc1)) : 𝒪[L]ˣ) = σ • (u : 𝒪[L]ˣ) := rfl

/-- 単数 ball 上の Galois スカラー作用は群作用をなす。 -/
instance {hc1 : c < 1} : MulAction (L ≃ₐ[k] L) ↥(normBallUnits p L c hc0 hc1) where
  one_smul u := Subtype.ext (by simp)
  mul_smul σ τ u := Subtype.ext (by simp [mul_smul])

/-- 単数 ball 上の Galois 作用は乗法を保つ。 -/
instance {hc1 : c < 1} : MulDistribMulAction (L ≃ₐ[k] L) ↥(normBallUnits p L c hc0 hc1) where
  smul_one σ := Subtype.ext (by simp)
  smul_mul σ u v := Subtype.ext (by simp [smul_mul'])

/-- **乗法側 sub-Rep**: `U⁽ⁿ⁾ = U_c` の `Rep ℤ Gal(L/k)`（台加群 `Additive ↥U_c`）。
器 `galIntegerUnits`（`Rep.ofMulDistribMulAction … 𝒪[L]ˣ`）の sub-Rep。 -/
abbrev deepUnitsRep {hc1 : c < 1} : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.ofMulDistribMulAction (L ≃ₐ[k] L) ↥(normBallUnits p L c hc0 hc1)

end MultiplicativeBall

section Equivariance

variable (p : ℕ) [hp : Fact p.Prime]
variable {k L : Type u}
  [Field k] [Field L] [Algebra k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] L]
variable {c : ℝ} (hc0 : 0 ≤ c)
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [ValuativeExtension ℚ_[p] L]

/-! ## `MulEquiv` の Gal 同変性（CP-AB `kLog_algEquiv` の消費） -/

/-- **`normBallUnitsEquivBall` の Gal 同変性**（本 CP の核心）: WP3 の `MulEquiv`
`U_c ≃* Multiplicative B_c`（写像 `u ↦ kLog u`）は `Gal(L/k)` 作用と同変。
`(E (σ • u)).toAdd = σ • (E u).toAdd`（`↥B_c` 上の等式）。証明は `kLog (σ y) = σ (kLog y)`
＝CP-AB `kLog_algEquiv` へ帰着（`σ` の付値保存で strict 収束仮説が保たれる）。 -/
theorem normBallUnitsEquivBall_galSMul {hcp : c ^ (p - 1) * p < 1} (σ : L ≃ₐ[k] L)
    (u : ↥(normBallUnits p L c hc0 (lt_one_of_cond p hc0 hcp.le))) :
    (normBallUnitsEquivBall p L c hc0 hcp (σ • u)).toAdd
      = σ • (normBallUnitsEquivBall p L c hc0 hcp u).toAdd := by
  have hu : spectralNorm ℚ_[p] L ((((u : 𝒪[L]ˣ) : 𝒪[L]) : L) - 1) < 1 :=
    lt_of_le_of_lt u.2 (lt_one_of_cond p hc0 hcp.le)
  apply Subtype.ext
  exact (kLog_algEquiv p σ hu).symm

/-! ## 本丸: `Rep ℤ Gal` 同型 `U⁽ⁿ⁾ ≅ 𝓂[L]^n` -/

/-- **★深部単数の Rep ℤ Gal 同型（CP5-4-C 本丸）**: strict 整数冪条件 `c^(p−1)·p < 1`
（付値語彙で `n > e/(p−1)`）の下で、深部単数 sub-Rep `U⁽ⁿ⁾` と加法 ball sub-Rep `𝓂[L]^n`
は `Rep ℤ Gal(L/k)` として同型。WP3 の `MulEquiv`（`kLog`/`kExp`）を `MulEquiv.toAdditiveLeft`
・`toIntLinearEquiv` で ℤ-線型同型に持ち上げ、`normBallUnitsEquivBall_galSMul`（CP-AB 消費）で
`Representation.Equiv` の intertwining を供給する。 -/
def deepUnitsRepIsoBall {hcp : c ^ (p - 1) * p < 1} :
    Rep.ofMulDistribMulAction (L ≃ₐ[k] L)
        ↥(normBallUnits p L c hc0 (lt_one_of_cond p hc0 hcp.le))
      ≅ Rep.ofDistribMulAction ℤ (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0) :=
  Rep.mkIso <| Representation.Equiv.mk
    (MulEquiv.toAdditiveLeft (normBallUnitsEquivBall p L c hc0 hcp)).toIntLinearEquiv (by
      intro σ
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AddEquiv.coe_toIntLinearEquiv]
      exact congrArg Subtype.val
        (normBallUnitsEquivBall_galSMul (hcp := hcp) p hc0 σ (Additive.toMul x)))

end Equivariance

section Vanishing

variable (p : ℕ) [Fact p.Prime]
variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

/-- **E1b: sufficiently deep higher units are Tate-acyclic.**

At the radius given by `uniformizerUp h ^ i`, the numerical ball theorem identifies
the additive ball with `𝓂[L]^i` and the multiplicative ball with `U⁽ⁱ⁾`.
The logarithm representation isomorphism then transports maximal-ideal vanishing to
the higher-unit representation. -/
theorem isZero_tate_deepUnits (h : IsUnramifiedLocalExt k L) (i n : ℕ)
    [NeZero n]
    (hcp : (spectralNorm ℚ_[p] L ((uniformizerUp h : 𝒪[L]) : L) ^ i) ^ (p - 1) * p < 1) :
    IsZero (tateCohomology (higherUnitRep k L i) n) := by
  let c : ℝ := spectralNorm ℚ_[p] L ((uniformizerUp h : 𝒪[L]) : L) ^ i
  have hc0 : 0 ≤ c := pow_nonneg (spectralNorm_nonneg _) _
  have hπ : Irreducible (uniformizerUp h) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (uniformizerUp_ne_zero h)
      (maximalIdeal_eq_span_uniformizerUp h)
  have hball := (deepUnits_ball_numeric p L hπ i).1
  let eBall : ↥(normBallSubmodule p L c hc0) ≃+ ↥((maximalIdeal 𝒪[L]) ^ i) :=
    { toFun := fun x =>
        let y : 𝒪[L] := ⟨x, (mem_integer_iff_spectralNorm_le_one p L x).mpr
          (le_trans x.2 (lt_one_of_cond p hc0 hcp.le).le)⟩
        ⟨y, (hball y).mpr x.2⟩
      invFun := fun y => ⟨(y : L), (hball y).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hBall : IsZero (tateCohomology
      (Rep.ofDistribMulAction ℤ (L ≃ₐ[k] L) ↥(normBallSubmodule p L c hc0)) n) := by
    apply isZero_tate_maximalIdealPow h i n _ eBall
    intro σ x
    rfl
  have hDeep : IsZero (tateCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[k] L)
        ↥(normBallUnits p L c hc0 (lt_one_of_cond p hc0 hcp.le))) n) :=
    hBall.of_iso ((tateCohomologyFunctor (n : ℤ)).mapIso
      (deepUnitsRepIsoBall (k := k) (L := L) p hc0 (hcp := hcp)))
  let eUnits : ↥(higherUnitGroup L i) ≃* ↥(normBallUnits p L c hc0
      (lt_one_of_cond p hc0 hcp.le)) :=
    { toFun := fun u => ⟨u, by
          rw [mem_normBallUnits_iff]
          exact (hball (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1)).mp u.2⟩
      invFun := fun u => ⟨u, by
          apply (hball (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1)).mpr
          have hu := u.property
          rwa [mem_normBallUnits_iff] at hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let eRep : higherUnitRep k L i ≅
      Rep.ofMulDistribMulAction (L ≃ₐ[k] L)
        ↥(normBallUnits p L c hc0 (lt_one_of_cond p hc0 hcp.le)) :=
    Rep.mkIso <| Representation.Equiv.mk eUnits.toAdditive.toIntLinearEquiv (by
      intro σ
      ext x
      rfl)
  exact hDeep.of_iso ((tateCohomologyFunctor (n : ℤ)).mapIso eRep)

/-- **E3: the first higher-unit group is Tate-acyclic.**

For an unramified `p`-adic extension, the depth `e_L + 1` satisfies the logarithmic convergence
inequality. Starting from `isZero_tate_deepUnits` at that depth, the proof descends one step at a
time through the short exact sequences
`0 → U⁽ⁱ⁺¹⁾ → U⁽ⁱ⁾ → 𝓀[L]⁺ → 0`.

Proved by combining:
- `deepUnits_ball_numeric`, using `p ≥ 2` to verify convergence at depth `e_L + 1`;
- `ResidueCohomology.isZero_tate_residueAdd`, transported along `residueGalEquiv` and then across
  restriction of scalars by `isZero_tate_restrictScalars`;
- `higherUnitShortComplex_shortExact` and
  `TateCohomology.isZero_middle_of_shortExact` for each descending step. -/
theorem isZero_tate_higherUnits (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (higherUnitRep k L 1) n) := by
  let A : Rep 𝓀[k] (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
    ResidueCohomology.residueAddRep (F := 𝓀[k]) (F' := 𝓀[L])
  let M : Rep 𝓀[k] (L ≃ₐ[k] L) := Rep.res (residueGalHom k L) A
  have hA : IsZero (tateCohomology A n) :=
    ResidueCohomology.isZero_tate_residueAdd n
  have hAGC : IsZero (groupCohomology A n) :=
    hA.of_iso ((TateCohomology.isoGroupCohomology
      (R := 𝓀[k]) (G := 𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) n).app A).symm
  have hMGC : IsZero (groupCohomology M n) :=
    hAGC.of_iso (groupCohomology.mapIso
      (A := A) (B := M) (residueGalEquiv k L h)
      (LinearEquiv.refl 𝓀[k] 𝓀[L]) (by intro σ; rfl) n)
  have hM : IsZero (tateCohomology M n) :=
    hMGC.of_iso ((TateCohomology.isoGroupCohomology
      (R := 𝓀[k]) (G := L ≃ₐ[k] L) n).app M)
  have hresidue : IsZero (tateCohomology (galResidueAddRep k L) n) := by
    refine isZero_tate_restrictScalars M (galResidueAddRep k L)
      (AddEquiv.refl 𝓀[L]) ?_ n hM
    intro σ x
    exact (galResidueAddRep_rho_apply_eq_residueAddRep σ x).symm
  let e := absRamificationIdx (p := p) L
  have hπ : Irreducible (uniformizerUp h) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (uniformizerUp_ne_zero h)
      (maximalIdeal_eq_span_uniformizerUp h)
  have hcp :
      (spectralNorm ℚ_[p] L ((uniformizerUp h : 𝒪[L]) : L) ^ (e + 1)) ^ (p - 1) * p < 1 := by
    apply (deepUnits_ball_numeric p L hπ (e + 1)).2.mpr
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp1 : 1 ≤ p - 1 := by omega
    calc
      e < e + 1 := Nat.lt_succ_self e
      _ = (e + 1) * 1 := by simp
      _ ≤ (e + 1) * (p - 1) := Nat.mul_le_mul_left (e + 1) hp1
  have hdeep : IsZero (tateCohomology (higherUnitRep k L (e + 1)) n) :=
    isZero_tate_deepUnits p h (e + 1) n hcp
  have hstep : ∀ i : ℕ, 1 ≤ i →
      IsZero (tateCohomology (higherUnitRep k L (i + 1)) n) →
      IsZero (tateCohomology (higherUnitRep k L i) n) := by
    intro i hi hnext
    exact TateCohomology.isZero_middle_of_shortExact
      (higherUnitShortComplex_shortExact h hi) n hnext hresidue
  have hdesc : ∀ m : ℕ,
      IsZero (tateCohomology (higherUnitRep k L (m + 1)) n) →
      IsZero (tateCohomology (higherUnitRep k L 1) n) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simpa using hm
    | succ m ih =>
        intro hm
        apply ih
        apply hstep (m + 1) (by omega)
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hm
  exact hdesc e hdeep

end Vanishing

section IntegerUnits

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

attribute [local instance] IsCyclic.commGroup

/-- Integer units are Tate-acyclic in every positive degree for an unramified
`p`-adic extension.

Proved by combining:
- `integerUnitsResidueShortComplex_shortExact`;
- `isZero_tate_higherUnits` and `isZero_tate_galResidueUnits`;
- `TateCohomology.isZero_middle_of_shortExact`. -/
theorem isZero_tate_integerUnits_pos (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (galIntegerUnits k L) n) :=
  TateCohomology.isZero_middle_of_shortExact
    (integerUnitsResidueShortComplex_shortExact (k := k) (L := L)) n
    (isZero_tate_higherUnits (k := k) (L := L) p h n)
    (isZero_tate_galResidueUnits (k₀ := k) (L₀ := L) h n)

/-- **E4/L1: integer units are Tate-acyclic in every nonzero integral degree.**

For an unramified `p`-adic extension, the unit-filtration short exact sequence
`0 → U⁽¹⁾ → 𝒪[L]ˣ → 𝓀[L]ˣ → 0` first gives vanishing in every positive degree.
The cyclicity of `Gal(L/k)` and integral Tate periodicity then extend the result to
every nonzero integer degree.

Proved by combining:
- `integerUnitsResidueShortComplex_shortExact` and
  `TateCohomology.isZero_middle_of_shortExact`;
- `isZero_tate_higherUnits` and `isZero_tate_galResidueUnits`;
- `isCyclic_of_unramified` and `Rep.TateLowDegree.isZero_tate_of_forall_pos`. -/
theorem isZero_tate_integerUnits (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) [Fact (n ≠ 0)] :
    IsZero (tateCohomology (galIntegerUnits k L) n) := by
  have hpos : ∀ (m : ℕ) [NeZero m],
      IsZero (tateCohomology (galIntegerUnits k L) m) := by
    intro m _
    exact isZero_tate_integerUnits_pos p h m
  haveI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified (k := k) (L := L) h
  obtain ⟨g, hg⟩ : ∃ g : (L ≃ₐ[k] L), ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := L ≃ₐ[k] L)
    exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
  exact Rep.TateLowDegree.isZero_tate_of_forall_pos
    (galIntegerUnits k L) g hg hpos n Fact.out

/-- **E4/L1, including degree zero: integer units are Tate-acyclic in every integral degree.**

The nonzero degrees are `isZero_tate_integerUnits`. In degree zero, integral Tate periodicity for
the cyclic Galois group identifies `Ĥ⁰` with `Ĥ²`, and the latter vanishes by the nonzero-degree
result.

Proved by combining:
- `isZero_tate_integerUnits` in every nonzero degree;
- `isCyclic_of_unramified`;
- `Rep.TateLowDegree.tatePeriodicity_int` from degree zero to degree two. -/
theorem isZero_tate_integerUnits_all (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    IsZero (tateCohomology (galIntegerUnits k L) n) := by
  by_cases hn : n = 0
  · subst n
    haveI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified (k := k) (L := L) h
    obtain ⟨g, hg⟩ : ∃ g : (L ≃ₐ[k] L), ∀ x, x ∈ Subgroup.zpowers g := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := L ≃ₐ[k] L)
      exact ⟨g, fun x => by obtain ⟨m, hm⟩ := hg x; exact ⟨m, hm⟩⟩
    letI : Fact ((2 : ℤ) ≠ 0) := ⟨by omega⟩
    have h₂ : IsZero (tateCohomology (galIntegerUnits k L) 2) :=
      isZero_tate_integerUnits p h 2
    have e : tateCohomology (galIntegerUnits k L) 0 ≅
        tateCohomology (galIntegerUnits k L) 2 := by
      simpa using Rep.TateLowDegree.tatePeriodicity_int (galIntegerUnits k L) g hg 0
    exact h₂.of_iso e
  · letI : Fact (n ≠ 0) := ⟨hn⟩
    exact isZero_tate_integerUnits p h n

/-- **Canonical valuation isomorphism in every Tate degree.**

For an unramified `p`-adic extension, the valuation short exact sequence
`0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` induces a specified isomorphism in every integral degree.  Keeping the
isomorphism itself, rather than merely its `Nonempty` wrapper, makes its functorial origin
available to the invariant comparison layer.

Proved by combining:
- `valShortComplex_shortExact`;
- `isZero_tate_integerUnits_all` in degrees `n` and `n + 1`;
- `TateCohomology.iso_right_of_shortExact`. -/
noncomputable def tateUnitsOrdIso (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    tateCohomology (galUnits k L) n ≅
      tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) n :=
  TateCohomology.iso_right_of_shortExact (valShortComplex_shortExact k L) n
    (isZero_tate_integerUnits_all p h n)
    (isZero_tate_integerUnits_all p h (n + 1))

/-- **L1: valuation identifies Tate cohomology of `Lˣ` with that of trivial `ℤ` coefficients.**

For an unramified `p`-adic extension, the valuation short exact sequence
`0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` induces the isomorphism in every integral degree. The two adjacent
integer-unit terms in the Tate long exact sequence vanish by
`isZero_tate_integerUnits_all`.

Proved by combining:
- `valShortComplex_shortExact`;
- `isZero_tate_integerUnits_all` in degrees `n` and `n + 1`;
- `TateCohomology.iso_right_of_shortExact`. -/
theorem tate_units_iso_ord (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    Nonempty (tateCohomology (galUnits k L) n ≅
      tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) n) := by
  exact ⟨TateCohomology.iso_right_of_shortExact (valShortComplex_shortExact k L) n
    (isZero_tate_integerUnits_all p h n)
    (isZero_tate_integerUnits_all p h (n + 1))⟩

/-- **L2: the Frobenius-normalized invariant isomorphism for an unramified extension.**

The arithmetic Frobenius has order `[L : k]`, hence generates the unramified Galois group.
Composing the valuation isomorphism with cyclic Tate periodicity identifies
`Ĥ²(Gal(L/k), Lˣ)` with `ℤ/[L : k]ℤ`.

The arithmetic Frobenius fixes the generator used by Tate periodicity; the valuation isomorphism
is the specified canonical map `tateUnitsOrdIso`.

Proved by combining:
- `tateUnitsOrdIso` in degree two;
- `orderOf_arithFrobenius`, `Nat.card_zpowers`, and `Subgroup.eq_top_of_card_eq`;
- `Rep.TateLowDegree.tate_two_trivial_int_iso_zmod`;
- `IsGalois.card_aut_eq_finrank`. -/
noncomputable def invUnramified (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    tateCohomology (galUnits k L) 2 ≅
      ModuleCat.of ℤ (ZMod (Module.finrank k L)) := by
  letI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  have horder : orderOf (arithFrobenius k L h) = Nat.card (L ≃ₐ[k] L) := by
    calc
      orderOf (arithFrobenius k L h) = Module.finrank k L :=
        (orderOf_arithFrobenius h).trans h
      _ = Nat.card (L ≃ₐ[k] L) := (IsGalois.card_aut_eq_finrank k L).symm
  have hgen : ∀ x, x ∈ Subgroup.zpowers (arithFrobenius k L h) := by
    have htop : Subgroup.zpowers (arithFrobenius k L h) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, horder])
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  let e₁ := tateUnitsOrdIso p h 2
  let e₂ := Rep.TateLowDegree.tate_two_trivial_int_iso_zmod
    (arithFrobenius k L h) hgen
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank k L
  rw [← hcard]
  exact e₁ ≪≫ e₂

/-- Compatibility alias for the Frobenius-normalized unramified invariant.

The specified canonical isomorphism is `invUnramified`; this snake-case name is retained for
downstream code written against the earlier interface. -/
noncomputable def inv_unramified_iso (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    tateCohomology (galUnits k L) 2 ≅
      ModuleCat.of ℤ (ZMod (Module.finrank k L)) :=
  invUnramified p h

/-- **L3: the Frobenius-normalized local Tate--Nakayama isomorphism.**

For an unramified `p`-adic extension, integral Tate periodicity for the arithmetic Frobenius
identifies degree `-2` with degree zero for trivial integer coefficients. The standard computation
of trivial-coefficient degree zero gives `ZMod |Gal(L/k)|`; after identifying the group order with
`[L : k]`, the inverse unramified invariant and a second Frobenius-normalized periodicity identify
this group with degree zero for `Lˣ`.

The two periodicity maps use the same arithmetic Frobenius, so the resulting constructive `Iso`
retains the normalization needed by downstream reciprocity constructions. -/
noncomputable def tateNakayamaLocalIso (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
      tateCohomology (galUnits k L) 0 := by
  letI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  have horder : orderOf (arithFrobenius k L h) = Nat.card (L ≃ₐ[k] L) := by
    calc
      orderOf (arithFrobenius k L h) = Module.finrank k L :=
        (orderOf_arithFrobenius h).trans h
      _ = Nat.card (L ≃ₐ[k] L) := (IsGalois.card_aut_eq_finrank k L).symm
  have hgen : ∀ x, x ∈ Subgroup.zpowers (arithFrobenius k L h) := by
    have htop : Subgroup.zpowers (arithFrobenius k L h) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, horder])
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  let eNeg :
      tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
        tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) 0 := by
    simpa using Rep.TateLowDegree.tatePeriodicity_int
      (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (arithFrobenius k L h) hgen (-2)
  let eZero := Rep.TateLowDegree.tate_zero_trivial_int_iso_zmod
    (G := L ≃ₐ[k] L)
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank k L
  let eInv : ModuleCat.of ℤ (ZMod (Fintype.card (L ≃ₐ[k] L))) ≅
      tateCohomology (galUnits k L) 2 := by
    rw [hcard]
    exact (inv_unramified_iso p h).symm
  let eUnits : tateCohomology (galUnits k L) 2 ≅
      tateCohomology (galUnits k L) 0 := by
    simpa using (Rep.TateLowDegree.tatePeriodicity_int
      (galUnits k L) (arithFrobenius k L h) hgen 0).symm
  exact eNeg ≪≫ eZero ≪≫ eInv ≪≫ eUnits

/-- **L3 main theorem (local Tate--Nakayama for an unramified extension).**
The Frobenius-normalized constructive isomorphism identifies
`Ĥ⁻²(Gal(L/k), ℤ)` with `Ĥ⁰(Gal(L/k), Lˣ)`.

Proved by combining:
- `Rep.TateLowDegree.tatePeriodicity_int` in degrees `-2` and `0`;
- `Rep.TateLowDegree.tate_zero_trivial_int_iso_zmod`;
- `inv_unramified_iso` and `IsGalois.card_aut_eq_finrank`;
- the constructive interface `tateNakayamaLocalIso`. -/
theorem tateNakayama_local (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    Nonempty (tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
      tateCohomology (galUnits k L) 0) :=
  ⟨tateNakayamaLocalIso p h⟩

/-- **L4-v1: the Artin isomorphism at each finite unramified layer.**

The Frobenius-normalized constructive local Tate--Nakayama isomorphism supplies the finite-layer
input for unramified reciprocity. Naturality across a tower—the commutative square relating norm
and Galois restriction—is deliberately not asserted here: it remains a design obligation of the
v2 `artinTower` construction once those transition morphisms have landed.

Proved by packaging `tateNakayamaLocalIso` in its existence interface. -/
theorem artinTower_unramified (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    Nonempty (tateCohomology (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) (-2) ≅
      tateCohomology (galUnits k L) 0) :=
  ⟨tateNakayamaLocalIso p h⟩

/-- **L3: the fundamental class of an unramified local extension.**

It is the unique class in `Ĥ²(Gal(L/k), Lˣ)` corresponding to
`1 : ZMod [L : k]` under the Frobenius-normalized invariant isomorphism
`inv_unramified_iso`. -/
noncomputable def fundamentalClass (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    ↥(tateCohomology (galUnits k L) 2) :=
  (inv_unramified_iso p h).inv (1 : ZMod (Module.finrank k L))

/-- The Frobenius-normalized invariant of `fundamentalClass p h` is `1`.

This characterizes the fundamental class because `inv_unramified_iso p h` is an
isomorphism. -/
@[simp] theorem inv_fundamentalClass_eq_one (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    (inv_unramified_iso p h).hom (fundamentalClass p h) =
      (1 : ZMod (Module.finrank k L)) := by
  simp [fundamentalClass]

/-- **L2 main theorem (unramified invariant).** For an unramified `p`-adic extension,
`Ĥ²(Gal(L/k), Lˣ)` is isomorphic to `ℤ/[L : k]ℤ`.

Proved by combining:
- the Frobenius-normalized construction `inv_unramified_iso`;
- the `Nonempty` interface used by the reciprocity blueprint. -/
theorem inv_unramified (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L) :
    Nonempty (tateCohomology (galUnits k L) 2 ≅
      ModuleCat.of ℤ (ZMod (Module.finrank k L))) :=
  ⟨inv_unramified_iso p h⟩

end IntegerUnits

/-! ## Arithmetic Frobenius in unramified towers -/

/-- The restriction homomorphism on Galois groups induced by a field embedding.

The field range of the embedding is used to express restriction as a normal-subextension map,
then transported back to the original middle field. -/
noncomputable def towerAutHom
    {k : Type u} {U : Type v} {V : Type w} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) : (V ≃ₐ[k] V) →* (U ≃ₐ[k] U) := by
  let E := i.fieldRange
  let e : U ≃ₐ[k] E := i.equivFieldRange
  letI : FiniteDimensional k E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois k E := IsGalois.of_algEquiv e
  exact (AlgEquiv.autCongr e.symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom E)

/-- In an unramified tower, restriction carries the arithmetic Frobenius of the top extension to
the arithmetic Frobenius of the middle extension.

Proved by comparing both automorphisms through the injective residue Galois homomorphism.  On
residue fields both sides are the same `Fintype.card 𝓀[k]`-power Frobenius, and scalar extension
commutes with this power map. -/
theorem towerAutHom_arithFrobenius
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U)
    (hV : IsUnramifiedLocalExt k V) :
    towerAutHom (IsScalarTower.toAlgHom k U V) (arithFrobenius k V hV) =
      arithFrobenius k U hU := by
  have htower (σ : V ≃ₐ[k] V) (y : U) :
      algebraMap U V (towerAutHom (IsScalarTower.toAlgHom k U V) σ y) =
        σ (algebraMap U V y) := by
    let i := IsScalarTower.toAlgHom k U V
    let E := i.fieldRange
    let e : U ≃ₐ[k] E := i.equivFieldRange
    letI : FiniteDimensional k E :=
      FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
    letI : IsGalois k E := IsGalois.of_algEquiv e
    simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      AlgEquiv.autCongr_apply]
    change ((i.equivFieldRange
        (i.equivFieldRange.symm
          ((AlgEquiv.restrictNormalHom i.fieldRange σ) (i.equivFieldRange y))) :
            i.fieldRange) : V) = _
    rw [i.equivFieldRange.apply_symm_apply]
    exact AlgEquiv.restrictNormalHom_apply i.fieldRange σ (i.equivFieldRange y)
  have hresU (τ : U ≃ₐ[k] U) (y : 𝒪[U]) :
      residueGalHom k U τ (Ideal.Quotient.mk 𝓂[U] y) =
        Ideal.Quotient.mk 𝓂[U] (τ • y) := rfl
  have hresV (τ : V ≃ₐ[k] V) (y : 𝒪[V]) :
      residueGalHom k V τ (Ideal.Quotient.mk 𝓂[V] y) =
        Ideal.Quotient.mk 𝓂[V] (τ • y) := rfl
  have halg (y : 𝒪[U]) :
      algebraMap 𝓀[U] 𝓀[V] (Ideal.Quotient.mk 𝓂[U] y) =
        Ideal.Quotient.mk 𝓂[V] (algebraMap 𝒪[U] 𝒪[V] y) := rfl
  have htowerRes (σ : V ≃ₐ[k] V) (z : 𝓀[U]) :
      algebraMap 𝓀[U] 𝓀[V]
          (residueGalHom k U
            (towerAutHom (IsScalarTower.toAlgHom k U V) σ) z) =
        residueGalHom k V σ (algebraMap 𝓀[U] 𝓀[V] z) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    calc
      algebraMap 𝓀[U] 𝓀[V]
          (residueGalHom k U
            (towerAutHom (IsScalarTower.toAlgHom k U V) σ)
              (Ideal.Quotient.mk 𝓂[U] y)) =
          algebraMap 𝓀[U] 𝓀[V]
            (Ideal.Quotient.mk 𝓂[U]
              (towerAutHom (IsScalarTower.toAlgHom k U V) σ • y)) :=
        congrArg (algebraMap 𝓀[U] 𝓀[V]) (hresU _ _)
      _ = (show 𝓀[V] from Ideal.Quotient.mk 𝓂[V]
            (algebraMap 𝒪[U] 𝒪[V]
              (towerAutHom (IsScalarTower.toAlgHom k U V) σ • y))) :=
        halg _
      _ = (show 𝓀[V] from Ideal.Quotient.mk 𝓂[V]
            (σ • algebraMap 𝒪[U] 𝒪[V] y)) := by
        apply congrArg (Ideal.Quotient.mk 𝓂[V])
        exact Subtype.ext (htower σ y)
      _ = residueGalHom k V σ
            (Ideal.Quotient.mk 𝓂[V] (algebraMap 𝒪[U] 𝒪[V] y)) :=
        (hresV _ _).symm
      _ = residueGalHom k V σ
            (algebraMap 𝓀[U] 𝓀[V] (Ideal.Quotient.mk 𝓂[U] y)) :=
        congrArg (residueGalHom k V σ) (halg y).symm
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  have hFrobU :
      residueGalHom k U (arithFrobenius k U hU) =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U] := by
    simpa [residueGalEquiv] using residueGalEquiv_arithFrobenius hU
  have hFrobV :
      residueGalHom k V (arithFrobenius k V hV) =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[V] := by
    simpa [residueGalEquiv] using residueGalEquiv_arithFrobenius hV
  apply residueGalHom_injective_of_unramified hU
  ext z
  apply (algebraMap 𝓀[U] 𝓀[V]).injective
  calc
    algebraMap 𝓀[U] 𝓀[V]
        (residueGalHom k U
          (towerAutHom (IsScalarTower.toAlgHom k U V)
            (arithFrobenius k V hV)) z) =
        residueGalHom k V (arithFrobenius k V hV)
          (algebraMap 𝓀[U] 𝓀[V] z) := htowerRes _ _
    _ = (algebraMap 𝓀[U] 𝓀[V] z) ^ Fintype.card 𝓀[k] := by
      rw [hFrobV]
      rfl
    _ = algebraMap 𝓀[U] 𝓀[V] (z ^ Fintype.card 𝓀[k]) := by
      rw [map_pow]
    _ = algebraMap 𝓀[U] 𝓀[V]
        (residueGalHom k U (arithFrobenius k U hU) z) := by
      rw [hFrobU]
      rfl

end

end LocalFieldBasics
