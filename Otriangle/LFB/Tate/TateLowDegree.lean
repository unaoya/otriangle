import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.QuotientRing

/-!
# Tate コホモロジー低次 API（WP5・CP5-3）

mathlib の `tateCohomology` は本体・長完全列・`isoGroupCohomology`（`n ≥ 1`）まで整うが、
**接続点 `n = 0, −1` の具体記述と巡回群の実効周期性が不在**（Connect.lean の TODO
「Computation of `h.cochainComplex.homology k` when `k = 0` or `k = -1`」）。本ファイルは
CP5-4（不分岐コホ消滅）・CP5-5（inv_K）が消費する production API として次を整備する
（**mathlib のみ依存**・LFB 受理済ファイル非依存）:

## 主結果

* `Rep.TateLowDegree.tateH0Iso`：`Ĥ⁰(G, A) ≅ A^G ⧸ N(A)`（接続点 `n = 0` の homology 計算）。
  元レベル判定 `tateH0π_eq_zero_iff`：不変元のクラスが 0 ⟺ その元がノルムの像に属す。
* `Rep.TateLowDegree.tateHm1Iso`：`Ĥ⁻¹(G, A) ≅ ker(N) ⧸ aug`（接続点 `n = −1`）。
  元レベル判定 `tateHm1π_eq_zero_iff`。
* 巡回群（`[CommGroup G]`＋生成元）の実効周期性：`isoGroupCohomology` を
  `Rep.FiniteCyclicGroup.groupCohomologyIsoEven/Odd` に接続して
  `tateIsoEven/Odd`（`Ĥⁿ ≅ norm 複体のホモロジー`・`n ≥ 1`）と、明示周期
  `tatePeriodicity`（正次数）と `tatePeriodicity_int`（全整数次数、`Ĥⁿ ≅ Ĥⁿ⁺²`）を得る。
  `isZero_tate_of_two_periodic` は連続 2 次数の消滅を全整数次数へ、
  `isZero_tate_of_forall_pos` は正次数の消滅を全非零整数次数へ延長する。
  元レベル判定 `tateπEven/Odd_eq_zero_iff` 付き。
* `tate_zero_trivial_int_iso_zmod` と `tate_two_trivial_int_iso_zmod`：有限巡回群の自明な
  整数係数に対する `Ĥ⁰` と、生成元で正準化した `Ĥ²` を `ZMod |G|` と同型化する。
* `LocalFieldBasics.isZero_tate_restrictScalars`：作用を保つ台加法群同型に沿って、異なる係数環の
  Tate cohomology の消滅を移送する。

## 実装ノート（技法バンク #14 候補）

`(tateComplex M).sc' i j k` の対象型は `(shortComplexFunctor' …).obj …` に包まれ
`(inhomogeneousChains M).X 0` 等と **defeq だが非構文一致**。`ShortComplex.isoMk` の可換平方を
tactic 内で証明すると iso 補題（`Iso.inv_hom_id`）が包み型の transparency で不発火する。
**回避策**：可換平方を **unwrapped 型の独立補題（項モード）** で先に証明し `isoMk` に供給する。
基幹恒等式 `M.tateNorm ≫ (cochainsIso₀ M).hom = (chainsIso₀ M).hom ≫ M.norm.toModuleCatHom` は
`by rw [Rep.tateNorm]; simp` で単独完走し、`sc'.f = tateNorm` の defeq が包み型を橋渡しする。
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

/-- 一般環 `R` 上の `Rep` 短完全列の完全性を、忘却函手 `forget₂ (Rep R G) (ModuleCat R)`
（faithful）の元像の完全性から反映で得る補題。**`R` を一般に取ることで**、`R = ℤ` 直書きだと
`Rep ℤ` の `ConcreteCategory` synth が `AddCommGroup.toIntModule` ⇄ `hV2` の module diamond で
落ちる問題を回避する（一般 `R` で elaborate 済みの補題を `ℤ` に instantiate）。 -/
theorem rep_shortComplex_exact {R G : Type*} [CommRing R] [Group G]
    (S : CategoryTheory.ShortComplex (Rep R G))
    (h : ∀ x : S.X₂, S.g x = 0 → ∃ y : S.X₁, S.f y = x) : S.Exact := by
  apply (CategoryTheory.forget₂ (Rep R G) (ModuleCat R)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  exact h

namespace Rep.TateLowDegree

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (M : Rep R G)

/-! ## Ĥ⁰(G, A) ≅ A^G ⧸ N(A) -/

/-- 補助短完全列 `A --N--> A --d₀₁--> (G → A)`（接続点 `n = 0` の周りの Tate 複体に同型）。 -/
noncomputable abbrev shortComplexH0 : ShortComplex (ModuleCat R) :=
  ShortComplex.mk M.norm.toModuleCatHom (d₀₁ M) (Rep.norm_comp_d_eq_zero M)

/-- 基幹可換平方（`f` 側）：`tateNorm` と `cochainsIso₀` の相性。unwrapped 型で証明。 -/
lemma sqH0_f :
    (groupHomology.chainsIso₀ M).hom ≫ (shortComplexH0 M).f
      = ((tateComplex M).sc' (-1) 0 1).f ≫ (cochainsIso₀ M).hom :=
  (show M.tateNorm ≫ (cochainsIso₀ M).hom
      = (groupHomology.chainsIso₀ M).hom ≫ M.norm.toModuleCatHom by
    rw [Rep.tateNorm]; simp).symm

/-- 基幹可換平方（`g` 側）：既存 `comp_d₀₁_eq`。 -/
lemma sqH0_g :
    (cochainsIso₀ M).hom ≫ (shortComplexH0 M).g
      = ((tateComplex M).sc' (-1) 0 1).g ≫ (cochainsIso₁ M).hom :=
  comp_d₀₁_eq M

/-- 接続点 `n = 0` の Tate 複体短完全列を標準短完全列 `shortComplexH0` に同型化。 -/
noncomputable def scH0Iso : ((tateComplex M).sc' (-1) 0 1) ≅ shortComplexH0 M :=
  ShortComplex.isoMk (groupHomology.chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M)
    (sqH0_f M) (sqH0_g M)

/-- `Ĥ⁰(G, A)` を `shortComplexH0` のホモロジーに同型化（接続点 `n = 0` の homology 計算）。 -/
noncomputable def tateH0IsoHomology : tateCohomology M 0 ≅ (shortComplexH0 M).homology :=
  ShortComplex.homologyMapIso
    ((tateComplex M).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫ scH0Iso M)

/-- **`Ĥ⁰(G, A) ≅ A^G ⧸ N(A)`**：`shortComplexH0` の `moduleCat` 左ホモロジー
（`ker(d₀₁) ⧸ range(N)`）として具体化。`ker(d₀₁) = A^G` は `d₀₁_ker_eq_invariants`。 -/
noncomputable def tateH0Iso :
    tateCohomology M 0 ≅ (shortComplexH0 M).moduleCatLeftHomologyData.H :=
  tateH0IsoHomology M ≪≫ (shortComplexH0 M).moduleCatHomologyIso

/-- `ker(d₀₁) = A^G`（`Ĥ⁰` の cocycle 部が不変元であることの明示）。 -/
lemma tateH0_ker_eq_invariants :
    LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g) = M.ρ.invariants :=
  d₀₁_ker_eq_invariants M

/-- `A^G = ker(d₀₁)` から `Ĥ⁰(G, A)` への商写像。`tateH0π x = 0` ⟺ `x` がノルムの像。 -/
noncomputable abbrev tateH0π :
    ModuleCat.of R (LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g)) ⟶ tateCohomology M 0 :=
  (shortComplexH0 M).moduleCatCyclesIso.inv ≫ (shortComplexH0 M).homologyπ ≫
    (tateH0IsoHomology M).inv

/-- **元レベル判定**：`A^G` の元 `x` の `Ĥ⁰` クラスが 0 ⟺ `x` がノルム `N` の像に属す。
CP5-4 の消滅 `Ĥ⁰(𝒪ˣ) = 0`（＝任意の不変元がノルム）の主 API。 -/
lemma tateH0π_eq_zero_iff
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g)) :
    tateH0π M x = 0 ↔ x.1 ∈ LinearMap.range M.norm.hom.toLinearMap := by
  let y : (shortComplexH0 M).moduleCatLeftHomologyData.K := ⟨x.1, x.2⟩
  change (tateH0IsoHomology M).inv
      ((shortComplexH0 M).homologyπ ((shortComplexH0 M).moduleCatCyclesIso.inv y)) = 0 ↔ _
  rw [map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  rw [← map_eq_zero_iff (ModuleCat.Hom.hom (shortComplexH0 M).moduleCatHomologyIso.hom)
    ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  change ModuleCat.Hom.hom ((shortComplexH0 M).moduleCatCyclesIso.inv ≫
    (shortComplexH0 M).homologyπ ≫ (shortComplexH0 M).moduleCatHomologyIso.hom) y = 0 ↔ _
  rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (LinearMap.range (shortComplexH0 M).moduleCatToCycles).mkQ y = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

/-! ## Ĥ⁻¹(G, A) ≅ ker(N) ⧸ aug -/

/-- 補助短完全列 `(G →₀ A) --d₁₀--> A --N--> A`（接続点 `n = −1` の周りの Tate 複体に同型）。
`range(d₁₀) = Coinvariants.ker`（augmentation 部分）。 -/
noncomputable abbrev shortComplexHm1 : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (d₁₀ M) M.norm.toModuleCatHom (Rep.comp_eq_zero M)

/-- 基幹可換平方（`f` 側）：既存 `comp_d₁₀_eq`。 -/
lemma sqHm1_f :
    (groupHomology.chainsIso₁ M).hom ≫ (shortComplexHm1 M).f
      = ((tateComplex M).sc' (-2) (-1) 0).f ≫ (groupHomology.chainsIso₀ M).hom :=
  comp_d₁₀_eq M

/-- 基幹可換平方（`g` 側）：`tateNorm` と `cochainsIso₀`。 -/
lemma sqHm1_g :
    (groupHomology.chainsIso₀ M).hom ≫ (shortComplexHm1 M).g
      = ((tateComplex M).sc' (-2) (-1) 0).g ≫ (cochainsIso₀ M).hom :=
  (show M.tateNorm ≫ (cochainsIso₀ M).hom
      = (groupHomology.chainsIso₀ M).hom ≫ M.norm.toModuleCatHom by
    rw [Rep.tateNorm]; simp).symm

/-- 接続点 `n = −1` の Tate 複体短完全列を標準短完全列 `shortComplexHm1` に同型化。 -/
noncomputable def scHm1Iso : ((tateComplex M).sc' (-2) (-1) 0) ≅ shortComplexHm1 M :=
  ShortComplex.isoMk (groupHomology.chainsIso₁ M) (groupHomology.chainsIso₀ M) (cochainsIso₀ M)
    (sqHm1_f M) (sqHm1_g M)

/-- `Ĥ⁻¹(G, A)` を `shortComplexHm1` のホモロジーに同型化（接続点 `n = −1` の homology 計算）。 -/
noncomputable def tateHm1IsoHomology : tateCohomology M (-1) ≅ (shortComplexHm1 M).homology :=
  ShortComplex.homologyMapIso
    ((tateComplex M).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫ scHm1Iso M)

/-- **`Ĥ⁻¹(G, A) ≅ ker(N) ⧸ aug`**：`shortComplexHm1` の `moduleCat` 左ホモロジー
（`ker(N) ⧸ range(d₁₀)`）として具体化。`range(d₁₀) = Coinvariants.ker`（augmentation）。 -/
noncomputable def tateHm1Iso :
    tateCohomology M (-1) ≅ (shortComplexHm1 M).moduleCatLeftHomologyData.H :=
  tateHm1IsoHomology M ≪≫ (shortComplexHm1 M).moduleCatHomologyIso

/-- `range(d₁₀) = Coinvariants.ker`（`Ĥ⁻¹` の境界が augmentation 部分であることの明示）。 -/
lemma tateHm1_range_eq_coinvariantsKer :
    LinearMap.range (ModuleCat.Hom.hom (shortComplexHm1 M).f) = Representation.Coinvariants.ker M.ρ :=
  range_d₁₀_eq_coinvariantsKer M

/-- `ker(N)` から `Ĥ⁻¹(G, A)` への商写像。`tateHm1π x = 0` ⟺ `x` が augmentation の像。 -/
noncomputable abbrev tateHm1π :
    ModuleCat.of R (LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 M).g)) ⟶
      tateCohomology M (-1) :=
  (shortComplexHm1 M).moduleCatCyclesIso.inv ≫ (shortComplexHm1 M).homologyπ ≫
    (tateHm1IsoHomology M).inv

/-- **元レベル判定**：`ker(N)` の元 `x` の `Ĥ⁻¹` クラスが 0 ⟺ `x` が `range(d₁₀)`（augmentation）
に属す。 -/
lemma tateHm1π_eq_zero_iff
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 M).g)) :
    tateHm1π M x = 0 ↔ x.1 ∈ LinearMap.range (ModuleCat.Hom.hom (d₁₀ M)) := by
  let y : (shortComplexHm1 M).moduleCatLeftHomologyData.K := ⟨x.1, x.2⟩
  change (tateHm1IsoHomology M).inv
      ((shortComplexHm1 M).homologyπ ((shortComplexHm1 M).moduleCatCyclesIso.inv y)) = 0 ↔ _
  rw [map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  rw [← map_eq_zero_iff (ModuleCat.Hom.hom (shortComplexHm1 M).moduleCatHomologyIso.hom)
    ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  change ModuleCat.Hom.hom ((shortComplexHm1 M).moduleCatCyclesIso.inv ≫
    (shortComplexHm1 M).homologyπ ≫ (shortComplexHm1 M).moduleCatHomologyIso.hom) y = 0 ↔ _
  rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (LinearMap.range (shortComplexHm1 M).moduleCatToCycles).mkQ y = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

end Rep.TateLowDegree

namespace LocalFieldBasics

universe w

/-- The Tate complex after forgetting the coefficient ring down to additive commutative groups. -/
private noncomputable def tateAddComplex {G R : Type w} [Group G] [Fintype G] [CommRing R]
    (M : Rep R G) : CochainComplex AddCommGrpCat ℤ where
  X i := AddCommGrpCat.of ((tateComplex M).X i)
  d i j := AddCommGrpCat.ofHom (ModuleCat.Hom.hom ((tateComplex M).d i j)).toAddMonoidHom
  shape i j hij := by
    ext x
    change (tateComplex M).d i j x = 0
    rw [(tateComplex M).shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    ext x
    change ((tateComplex M).d i j ≫ (tateComplex M).d j k) x = 0
    rw [(tateComplex M).d_comp_d i j k]
    rfl

/-- The degreewise additive-group isomorphism induced by an equivariant additive equivalence. -/
private noncomputable def tateAddEquivAt {G R S : Type w} [Group G] [Fintype G] [CommRing R]
    [CommRing S] (M : Rep R G) (N : Rep S G) (e : M ≃+ N) (i : ℤ) :
    (tateAddComplex M).X i ≅ (tateAddComplex N).X i :=
  match i with
  | .ofNat n =>
      { hom := AddCommGrpCat.ofHom
          { toFun := fun f x => e (f x)
            map_zero' := by funext x; exact e.map_zero
            map_add' := fun f g => by funext x; exact e.map_add _ _ }
        inv := AddCommGrpCat.ofHom
          { toFun := fun f x => e.symm (f x)
            map_zero' := by funext x; exact e.symm.map_zero
            map_add' := fun f g => by funext x; exact e.symm.map_add _ _ }
        hom_inv_id := by
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          funext x
          exact e.symm_apply_apply _
        inv_hom_id := by
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          funext x
          exact e.apply_symm_apply _ }
  | .negSucc n =>
      { hom := AddCommGrpCat.ofHom
          { toFun := fun f => Finsupp.mapRange e e.map_zero
              (show (Fin n → G) →₀ M from f)
            map_zero' := by
              change Finsupp.mapRange e e.map_zero (0 : (Fin n → G) →₀ M) = 0
              ext x
              simp
            map_add' := fun f g => by
              change Finsupp.mapRange e e.map_zero (f + g) =
                Finsupp.mapRange e e.map_zero f + Finsupp.mapRange e e.map_zero g
              ext x
              change e ((show (Fin n → G) →₀ M from f) x +
                  (show (Fin n → G) →₀ M from g) x) =
                e ((show (Fin n → G) →₀ M from f) x) +
                  e ((show (Fin n → G) →₀ M from g) x)
              exact e.map_add _ _ }
        inv := AddCommGrpCat.ofHom
          { toFun := fun f => Finsupp.mapRange e.symm e.symm.map_zero
              (show (Fin n → G) →₀ N from f)
            map_zero' := by
              change Finsupp.mapRange e.symm e.symm.map_zero (0 : (Fin n → G) →₀ N) = 0
              ext x
              simp
            map_add' := fun f g => by
              change Finsupp.mapRange e.symm e.symm.map_zero (f + g) =
                Finsupp.mapRange e.symm e.symm.map_zero f +
                  Finsupp.mapRange e.symm e.symm.map_zero g
              ext x
              change e.symm ((show (Fin n → G) →₀ N from f) x +
                  (show (Fin n → G) →₀ N from g) x) =
                e.symm ((show (Fin n → G) →₀ N from f) x) +
                  e.symm ((show (Fin n → G) →₀ N from g) x)
              exact e.symm.map_add _ _ }
        hom_inv_id := by
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          apply Finsupp.ext
          intro x
          change e.symm (e ((show (Fin n → G) →₀ M from f) x)) =
            (show (Fin n → G) →₀ M from f) x
          exact e.symm_apply_apply _
        inv_hom_id := by
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          apply Finsupp.ext
          intro x
          change e (e.symm ((show (Fin n → G) →₀ N from f) x)) =
            (show (Fin n → G) →₀ N from f) x
          exact e.apply_symm_apply _ }

set_option backward.isDefEq.respectTransparency false in
/-- The additive-group Tate complexes attached to equivariantly additively equivalent representations are isomorphic. -/
private noncomputable def tateAddIso {G R S : Type w} [Group G] [Fintype G] [CommRing R]
    [CommRing S] (M : Rep R G) (N : Rep S G) (e : M ≃+ N)
    (he : ∀ g x, e (M.ρ g x) = N.ρ g (e x)) :
    tateAddComplex M ≅ tateAddComplex N := by
  refine HomologicalComplex.Hom.isoOfComponents (tateAddEquivAt M N e) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  cases i with
  | ofNat n =>
      have hsucc : Int.ofNat n + 1 = Int.ofNat (n + 1) := Int.natCast_succ n |>.symm
      rw [hsucc]
      simp only [tateAddEquivAt]
      simp only [tateAddComplex]
      change _ ≫ AddCommGrpCat.ofHom
          (ModuleCat.Hom.hom ((groupCohomology.inhomogeneousCochains N).d n (n + 1))).toAddMonoidHom =
        AddCommGrpCat.ofHom
          (ModuleCat.Hom.hom ((groupCohomology.inhomogeneousCochains M).d n (n + 1))).toAddMonoidHom ≫ _
      dsimp only [groupCohomology.inhomogeneousCochains]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro f
      funext g
      simp only [ConcreteCategory.comp_apply]
      change (inhomogeneousCochains.d N n) (fun x => e (f x)) g =
        e ((inhomogeneousCochains.d M n) f g)
      simp only [inhomogeneousCochains.d_hom_apply]
      rw [map_add, he, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      rcases ((x : ℕ) + 1).even_or_odd with h | h
      · rw [h.neg_one_pow, h.neg_one_pow]
        simp
      · rw [h.neg_one_pow, h.neg_one_pow]
        simp
  | negSucc n =>
      cases n with
      | zero =>
          have hzero : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
          rw [hzero]
          simp only [tateAddEquivAt]
          simp only [tateAddComplex]
          change _ ≫ AddCommGrpCat.ofHom
              (ModuleCat.Hom.hom N.tateNorm).toAddMonoidHom =
            AddCommGrpCat.ofHom (ModuleCat.Hom.hom M.tateNorm).toAddMonoidHom ≫ _
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          simp only [ConcreteCategory.comp_apply]
          induction f using Finsupp.induction with
          | zero => simp [Rep.tateNorm_eq]
          | single_add i a f hi ha ih =>
              have hsingle :
                  (N.tateNorm : _)
                      (Finsupp.mapRange e e.map_zero (Finsupp.single i a)) =
                    fun x => e (M.tateNorm (Finsupp.single i a) x) := by
                funext x
                simp [Rep.tateNorm_eq, Representation.norm, he]
              simp only [map_add]
              rw [ih]
              congr 1
      | succ m =>
          have hneg : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
          rw [hneg]
          simp only [tateAddEquivAt]
          simp only [tateAddComplex]
          change _ ≫ AddCommGrpCat.ofHom
              (ModuleCat.Hom.hom ((groupHomology.inhomogeneousChains N).d (m + 1) m)).toAddMonoidHom =
            AddCommGrpCat.ofHom
              (ModuleCat.Hom.hom ((groupHomology.inhomogeneousChains M).d (m + 1) m)).toAddMonoidHom ≫ _
          dsimp only [groupHomology.inhomogeneousChains]
          rw [ChainComplex.of_d, ChainComplex.of_d]
          apply AddCommGrpCat.hom_ext
          apply AddMonoidHom.ext
          intro f
          simp only [ConcreteCategory.comp_apply]
          induction f using Finsupp.induction with
          | zero => simp
          | single_add g a f hi ha ih =>
              have hsingle :
                  (groupHomology.inhomogeneousChains.d N m)
                      (Finsupp.mapRange e e.map_zero (Finsupp.single g a)) =
                    Finsupp.mapRange e e.map_zero
                      ((groupHomology.inhomogeneousChains.d M m) (Finsupp.single g a)) := by
                simp only [Finsupp.mapRange_single]
                rw [groupHomology.inhomogeneousChains.d_single,
                  groupHomology.inhomogeneousChains.d_single]
                rw [Finsupp.mapRange_add e.map_add,
                  Finsupp.mapRange_finsetSum e Finset.univ]
                apply congrArg₂ (· + ·)
                · rw [Finsupp.mapRange_single]
                  congr 1
                  exact (he _ _).symm
                · apply Finset.sum_congr rfl
                  intro c hc
                  ext y
                  by_cases hcy : Fin.contractNth c (· * ·) g = y
                  · subst y
                    simp only [Finsupp.smul_apply, Finsupp.single_eq_same,
                      Finsupp.mapRange_apply]
                    rcases ((c : ℕ) + 1).even_or_odd with h | h
                    · rw [h.neg_one_pow, h.neg_one_pow]
                      simp
                    · rw [h.neg_one_pow, h.neg_one_pow]
                      simp
                  · simp [hcy]
              simp only [map_add]
              rw [ih]
              congr 1

/-- Forgetting the coefficient ring commutes with Tate-complex homology. -/
private noncomputable def tateAddHomologyIso {G R : Type w} [Group G] [Fintype G] [CommRing R]
    (M : Rep R G) (n : ℤ) :
    (tateAddComplex M).homology n ≅
      (forget₂ (ModuleCat R) AddCommGrpCat).obj (tateCohomology M n) :=
  ((tateComplex M).sc n).mapHomologyIso (forget₂ (ModuleCat R) AddCommGrpCat)

/-- Tate cohomology vanishing transfers across an equivariant additive equivalence, independently of the coefficient ring. -/
theorem isZero_tate_restrictScalars {G R S : Type w} [Group G] [Fintype G]
    [CommRing R] [CommRing S] (M : Rep R G) (N : Rep S G) (e : M ≃+ N)
    (he : ∀ g x, e (M.ρ g x) = N.ρ g (e x)) (n : ℤ)
    (hM : IsZero (tateCohomology M n)) :
    IsZero (tateCohomology N n) := by
  have hforgetM : IsZero
      ((forget₂ (ModuleCat R) AddCommGrpCat).obj (tateCohomology M n)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      (ModuleCat.isZero_iff_subsingleton.mp hM)
  have hAddM : IsZero ((tateAddComplex M).homology n) :=
    IsZero.of_iso hforgetM (tateAddHomologyIso M n)
  have hAddN : IsZero ((tateAddComplex N).homology n) :=
    IsZero.of_iso hAddM (HomologicalComplex.homologyMapIso (tateAddIso M N e he) n).symm
  have hforgetN : IsZero
      ((forget₂ (ModuleCat S) AddCommGrpCat).obj (tateCohomology N n)) :=
    IsZero.of_iso hAddN (tateAddHomologyIso N n).symm
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp hforgetN)


end LocalFieldBasics

/-! ## 巡回群の実効周期性（`[CommGroup G]`・生成元 `g`） -/

namespace Rep.TateLowDegree

open Rep.FiniteCyclicGroup

universe u'

variable {k G : Type u'} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G)
  (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- **`Ĥⁿ(G, A) ≅ H(A --N--> A --(ρ(g)-1)--> A)`**（`n ≥ 1` 偶）：`isoGroupCohomology`（Tate ≅ 群コホ）
に `groupCohomologyIsoEven` を接続した実効周期形。 -/
noncomputable def tateIsoEven (n : ℕ) [NeZero n] (hn : Even n) :
    tateCohomology A n ≅ (normHomCompSub A g).homology :=
  (TateCohomology.isoGroupCohomology n).app A ≪≫ groupCohomologyIsoEven A g hg n hn

/-- **`Ĥⁿ(G, A) ≅ H(A --(ρ(g)-1)--> A --N--> A)`**（`n ≥ 1` 奇）。 -/
noncomputable def tateIsoOdd (n : ℕ) [NeZero n] (hn : Odd n) :
    tateCohomology A n ≅ (subCompNormHom A g).homology :=
  (TateCohomology.isoGroupCohomology n).app A ≪≫ groupCohomologyIsoOdd A g hg n hn

/-- `ker(ρ(g)-1)` から `Ĥⁿ(G, A)`（`n ≥ 1` 偶）への商写像。 -/
noncomputable abbrev tateπEven (n : ℕ) [NeZero n] (hn : Even n) :
    ModuleCat.of k (LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) ⟶ tateCohomology A n :=
  groupCohomologyπEven A g hg n hn ≫ ((TateCohomology.isoGroupCohomology n).app A).inv

/-- **元レベル判定（偶）**：`x ∈ ker(ρ(g)-1)` の `Ĥⁿ` クラスが 0 ⟺ `x ∈ range(N)`。 -/
lemma tateπEven_eq_zero_iff (n : ℕ) [NeZero n] (hn : Even n)
    (x : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    tateπEven A g hg n hn x = 0 ↔ x.1 ∈ LinearMap.range A.norm.hom.toLinearMap := by
  change ((TateCohomology.isoGroupCohomology n).app A).inv
      (groupCohomologyπEven A g hg n hn x) = 0 ↔ _
  rw [map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  exact groupCohomologyπEven_eq_zero_iff A g hg n hn x

/-- `ker(N)` から `Ĥⁿ(G, A)`（`n ≥ 1` 奇）への商写像。 -/
noncomputable abbrev tateπOdd (n : ℕ) [NeZero n] (hn : Odd n) :
    ModuleCat.of k (LinearMap.ker A.norm.hom.toLinearMap) ⟶ tateCohomology A n :=
  groupCohomologyπOdd A g hg n hn ≫ ((TateCohomology.isoGroupCohomology n).app A).inv

/-- **元レベル判定（奇）**：`x ∈ ker(N)` の `Ĥⁿ` クラスが 0 ⟺ `x ∈ range(ρ(g)-1)`。 -/
lemma tateπOdd_eq_zero_iff (n : ℕ) [NeZero n] (hn : Odd n)
    (x : LinearMap.ker A.norm.hom.toLinearMap) :
    tateπOdd A g hg n hn x = 0 ↔
      x.1 ∈ LinearMap.range (applyAsHom A g - 𝟙 A).hom.toLinearMap := by
  change ((TateCohomology.isoGroupCohomology n).app A).inv
      (groupCohomologyπOdd A g hg n hn x) = 0 ↔ _
  rw [map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)]
  exact groupCohomologyπOdd_eq_zero_iff A g hg n hn x

/-- **明示周期性 `Ĥⁿ(G, A) ≅ Ĥⁿ⁺²(G, A)`**（`n ≥ 1`）：偶奇が保存され標的ホモロジーが一致する
ことから合成。CP5-5 が `Ĥ²` を扱う際の次数移動に使える明示形。 -/
noncomputable def tatePeriodicity (n : ℕ) [NeZero n] :
    tateCohomology A n ≅ tateCohomology A (n + 2) := by
  by_cases hn : Even n
  · exact tateIsoEven A g hg n hn ≪≫ (tateIsoEven A g hg (n + 2) (hn.add even_two)).symm
  · rw [Nat.not_even_iff_odd] at hn
    exact tateIsoOdd A g hg n hn ≪≫ (tateIsoOdd A g hg (n + 2) (hn.add_even even_two)).symm

/-! ## 全整数次数の周期性と消滅の延長 -/

/-- `Ĥ⁰(G, A)` の cycle と、生成元 `g` による標準偶周期複体の cycle は一致する。 -/
private lemma tateH0_ker_eq_standard (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 A).g) =
      LinearMap.ker (ModuleCat.Hom.hom (normHomCompSub A g).g) := by
  rw [tateH0_ker_eq_invariants]
  ext x
  simpa [normHomCompSub, sub_hom, Rep.applyAsHom, sub_eq_zero] using
    (Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ g hg x)

/-- 低次計算 `Ĥ⁰(G, A) ≅ Aᴳ/N(A)` を、巡回群の標準偶周期短複体のホモロジーに移す。 -/
private noncomputable def tateH0StandardIso
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology A 0 ≅ (normHomCompSub A g).homology := by
  refine tateH0Iso A ≪≫ ?_ ≪≫ (normHomCompSub A g).moduleCatHomologyIso.symm
  have hker := tateH0_ker_eq_standard A g hg
  apply LinearEquiv.toModuleIso
  apply Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker)
  apply le_antisymm
  · rintro x ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, Subtype.ext rfl⟩
  · rintro x ⟨z, rfl⟩
    refine ⟨(shortComplexH0 A).moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
    exact Subtype.ext rfl

/-- `Ĥ⁻¹(G, A)` の boundary と、生成元 `g` による標準奇周期複体の boundary は一致する。 -/
private lemma tateHm1_range_eq_standard (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (ModuleCat.Hom.hom (shortComplexHm1 A).f) =
      LinearMap.range (ModuleCat.Hom.hom (subCompNormHom A g).f) := by
  rw [tateHm1_range_eq_coinvariantsKer,
    Representation.FiniteCyclicGroup.coinvariantsKer_eq_range A.ρ g hg]
  rfl

/-- 低次計算 `Ĥ⁻¹(G, A) ≅ ker(N)/augmentation` を、巡回群の標準奇周期短複体の
ホモロジーに移す。 -/
private noncomputable def tateHm1StandardIso
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology A (-1) ≅ (subCompNormHom A g).homology := by
  refine tateHm1Iso A ≪≫ ?_ ≪≫ (subCompNormHom A g).moduleCatHomologyIso.symm
  apply LinearEquiv.toModuleIso
  apply Submodule.quotEquivOfEq
  have hrange := tateHm1_range_eq_standard A g hg
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    have hy : (shortComplexHm1 A).f y ∈
        LinearMap.range (ModuleCat.Hom.hom (subCompNormHom A g).f) := by
      rw [← hrange]
      exact ⟨y, rfl⟩
    rcases hy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change (subCompNormHom A g).f z = (shortComplexHm1 A).f y
    exact hz
  · rintro x ⟨y, rfl⟩
    have hy : (subCompNormHom A g).f y ∈
        LinearMap.range (ModuleCat.Hom.hom (shortComplexHm1 A).f) := by
      rw [hrange]
      exact ⟨y, rfl⟩
    rcases hy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change (shortComplexHm1 A).f z = (subCompNormHom A g).f y
    exact hz

/-- 負次数 `-(m+1)` の Tate コホモロジーを、`m` が偶数のとき標準奇周期短複体へ移す。 -/
private noncomputable def tateIsoNegEven (m : ℕ) [NeZero m] (hm : Even m) :
    tateCohomology A (Int.negSucc m) ≅ (subCompNormHom A g).homology := by
  letI := Classical.decEq G
  exact (TateCohomology.isoGroupHomology (Int.negSucc m) m rfl).app A ≪≫
    groupHomologyIsoEven A g hg m hm

/-- 負次数 `-(m+1)` の Tate コホモロジーを、`m` が奇数のとき標準偶周期短複体へ移す。 -/
private noncomputable def tateIsoNegOdd (m : ℕ) [NeZero m] (hm : Odd m) :
    tateCohomology A (Int.negSucc m) ≅ (normHomCompSub A g).homology := by
  letI := Classical.decEq G
  exact (TateCohomology.isoGroupHomology (Int.negSucc m) m rfl).app A ≪≫
    groupHomologyIsoOdd A g hg m hm

/-- **全整数次数の Tate 周期性 `Ĥⁿ(G, A) ≅ Ĥⁿ⁺²(G, A)`**。

正次数では `tatePeriodicity`、負次数では `isoGroupHomology` と巡回群ホモロジーの
偶奇計算を使う。接続次数 `0,-1` は `tateH0Iso` と `tateHm1Iso` の商表示で埋める。 -/
noncomputable def tatePeriodicity_int (n : ℤ) :
    tateCohomology A n ≅ tateCohomology A (n + 2) := by
  match n with
  | .ofNat 0 =>
      exact tateH0StandardIso A g hg ≪≫ (tateIsoEven A g hg 2 even_two).symm
  | .ofNat (m + 1) =>
      letI : NeZero (m + 1) := ⟨by omega⟩
      exact tatePeriodicity A g hg (m + 1)
  | .negSucc 0 =>
      exact tateHm1StandardIso A g hg ≪≫ (tateIsoOdd A g hg 1 odd_one).symm
  | .negSucc 1 =>
      letI : NeZero 1 := ⟨by omega⟩
      exact tateIsoNegOdd A g hg 1 odd_one ≪≫ (tateH0StandardIso A g hg).symm
  | .negSucc 2 =>
      letI : NeZero 2 := ⟨by omega⟩
      exact tateIsoNegEven A g hg 2 even_two ≪≫ (tateHm1StandardIso A g hg).symm
  | .negSucc (m + 3) =>
      letI : NeZero (m + 3) := ⟨by omega⟩
      letI : NeZero (m + 1) := ⟨by omega⟩
      by_cases hm : Even (m + 3)
      · have hm' : Even (m + 1) := by
          rcases hm with ⟨a, ha⟩
          refine ⟨a - 1, ?_⟩
          omega
        exact tateIsoNegEven A g hg (m + 3) hm ≪≫
          (tateIsoNegEven A g hg (m + 1) hm').symm
      · rw [Nat.not_even_iff_odd] at hm
        have hm' : Odd (m + 1) := by
          rcases hm with ⟨a, ha⟩
          refine ⟨a - 1, ?_⟩
          omega
        exact tateIsoNegOdd A g hg (m + 3) hm ≪≫
          (tateIsoNegOdd A g hg (m + 1) hm').symm

/-- For a finite cyclic group with a specified generator, vanishing in two consecutive Tate
degrees forces vanishing in every integral degree.

The proof transports the two given zero objects by `tatePeriodicity_int` in both directions.
Integer induction supplies all two-degree translates of either starting degree, and the
even-or-odd decomposition of `n - r` selects the appropriate translate. -/
theorem isZero_tate_of_two_periodic {H : Type u'} [CommGroup H] [Fintype H]
    (A : Rep k H) (g : H) (hg : ∀ x, x ∈ Subgroup.zpowers g) (r n : ℤ)
    (hr : IsZero (tateCohomology A r))
    (hr1 : IsZero (tateCohomology A (r + 1))) :
    IsZero (tateCohomology A n) := by
  have shift (m : ℤ) (hm : IsZero (tateCohomology A m)) (k : ℤ) :
      IsZero (tateCohomology A (m + 2 * k)) := by
    exact Int.inductionOn' k 0 (by simpa using hm)
      (fun k _ ih => by
        have hz := IsZero.of_iso ih (tatePeriodicity_int A g hg (m + 2 * k)).symm
        have heq : m + 2 * (k + 1) = m + 2 * k + 2 := by ring
        rw [heq]
        exact hz)
      (fun k _ ih => by
        apply IsZero.of_iso ?_ (tatePeriodicity_int A g hg (m + 2 * (k - 1)))
        have heq : m + 2 * (k - 1) + 2 = m + 2 * k := by ring
        rw [heq]
        exact ih)
  rcases Int.even_or_odd' (n - r) with ⟨k, hk | hk⟩
  · have hn : n = r + 2 * k := by omega
    subst n
    exact shift r hr k
  · have hn : n = r + 1 + 2 * k := by omega
    subst n
    exact shift (r + 1) hr1 k

/-! ## 自明な整数係数の `Ĥ⁰` と `Ĥ²` -/

/-- 有限群 `G` 上の自明な整数表現。低次 Tate コホモロジーの商表示を計算するための略記。 -/
private abbrev trivialIntRep (G : Type) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G (ULift.{0} ℤ)

/-- 自明な整数表現の `Ĥ⁰` の cycle を、台の整数と同一視する線形同値。
自明作用では `d₀₁ = 0` なので cycle は `ULift ℤ` 全体である。 -/
private noncomputable def trivialIntCyclesEquiv {G : Type} [Group G] [Fintype G] :
    LinearMap.ker
        (ModuleCat.Hom.hom (shortComplexH0 (trivialIntRep G)).g) ≃ₗ[ℤ] ℤ := by
  have hker : LinearMap.ker
      (ModuleCat.Hom.hom (shortComplexH0 (trivialIntRep G)).g) = ⊤ := by
    rw [show (shortComplexH0 (trivialIntRep G)).g = 0 from d₀₁_eq_zero (trivialIntRep G)]
    exact LinearMap.ker_zero
  exact ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv).trans ULift.moduleEquiv

/-- `trivialIntCyclesEquiv` の下で、自明な整数表現の Tate boundary はちょうど
`|G|` の倍数全体に移る。 -/
private lemma trivialIntBoundaries_map {G : Type} [Group G] [Fintype G] :
    Submodule.map (trivialIntCyclesEquiv (G := G)).toLinearMap
        (LinearMap.range (shortComplexH0 (trivialIntRep G)).moduleCatToCycles) =
      Ideal.span ({(Fintype.card G : ℤ)} : Set ℤ) := by
  ext z
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    rw [← hy, Ideal.mem_span_singleton]
    refine ⟨y.down, ?_⟩
    simp [trivialIntCyclesEquiv, ShortComplex.moduleCatToCycles, Rep.norm,
      Representation.norm, mul_comm]
  · rw [Ideal.mem_span_singleton]
    rintro ⟨a, rfl⟩
    refine ⟨(shortComplexH0 (trivialIntRep G)).moduleCatToCycles (ULift.up a),
      ⟨ULift.up a, rfl⟩, ?_⟩
    simp [trivialIntCyclesEquiv, ShortComplex.moduleCatToCycles, Rep.norm,
      Representation.norm, mul_comm]

/-- **有限巡回群の自明 `ℤ` 係数 Tate `Ĥ⁰`**：不変元は `ℤ` 全体であり、ノルム像は
`|G|ℤ` なので `Ĥ⁰(G, ℤ) ≅ ZMod |G|`。

`tateH0Iso` の商表示に `trivialIntCyclesEquiv` と
`Int.quotientSpanNatEquivZMod` を順に合成して構成する。 -/
noncomputable def tate_zero_trivial_int_iso_zmod {G : Type} [CommGroup G] [Fintype G]
    [IsCyclic G] :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) 0 ≅
      ModuleCat.of ℤ (ZMod (Fintype.card G)) :=
  tateH0Iso (trivialIntRep G) ≪≫ LinearEquiv.toModuleIso
    ((Submodule.Quotient.equiv _ _ (trivialIntCyclesEquiv (G := G))
        (trivialIntBoundaries_map (G := G))).trans
      (Int.quotientSpanNatEquivZMod (Fintype.card G)).toAddEquiv.toIntLinearEquiv)

/-- **有限巡回群の自明 `ℤ` 係数 Tate `Ĥ²`（生成元による正準化）**：生成元 `g` による
全整数次数の周期同型 `Ĥ⁰ ≅ Ĥ²` の逆と `tate_zero_trivial_int_iso_zmod` を合成する。
したがって、この同型は明示した `g` と生成条件 `hg` に依存する。 -/
noncomputable def tate_two_trivial_int_iso_zmod {G : Type} [CommGroup G] [Fintype G]
    [IsCyclic G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) 2 ≅
      ModuleCat.of ℤ (ZMod (Fintype.card G)) :=
  (tatePeriodicity_int (trivialIntRep G) g hg 0).symm ≪≫
    tate_zero_trivial_int_iso_zmod

/-- 有限巡回群で、全正次数の Tate コホモロジーが消滅するなら、全非零整数次数で消滅する。

負の奇次数は周期性で次数 `1` へ、負の偶次数は `-2 → 0 → 2` を経て次数 `2` へ移すため、
次数 `0` の消滅は仮定しない。 -/
theorem isZero_tate_of_forall_pos
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hpos : ∀ (m : ℕ) [NeZero m], IsZero (tateCohomology A m))
    (n : ℤ) (hn : n ≠ 0) : IsZero (tateCohomology A n) := by
  cases n with
  | ofNat m =>
      cases m with
      | zero => exact (hn rfl).elim
      | succ m =>
          letI : NeZero (m + 1) := ⟨by omega⟩
          exact hpos (m + 1)
  | negSucc m =>
      clear hn
      induction m using Nat.twoStepInduction with
      | zero =>
          letI : NeZero 1 := ⟨by omega⟩
          have e : tateCohomology A (-1) ≅ tateCohomology A 1 := by
            simpa using tatePeriodicity_int A g hg (-1)
          exact (hpos 1).of_iso e
      | one =>
          letI : NeZero 2 := ⟨by omega⟩
          have e₁ : tateCohomology A (-2) ≅ tateCohomology A 0 := by
            simpa using tatePeriodicity_int A g hg (-2)
          have e₂ : tateCohomology A 0 ≅ tateCohomology A 2 := by
            simpa using tatePeriodicity_int A g hg 0
          exact (hpos 2).of_iso (e₁ ≪≫ e₂)
      | more m hm _ =>
          have e : tateCohomology A (Int.negSucc (m + 2)) ≅
              tateCohomology A (Int.negSucc m) := by
            have hi : Int.negSucc (m + 2) + 2 = Int.negSucc m := by omega
            exact tatePeriodicity_int A g hg (Int.negSucc (m + 2)) ≪≫
              eqToIso (congrArg (tateCohomology A) hi)
          exact hm.of_iso e

end Rep.TateLowDegree
