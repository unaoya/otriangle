/-
移植元: IUTFormalization/LFB_準備/移植キット/GroupTheoryAux.lean（2026-06-16 キット、
元は IUTFormalization/Common/GroupTheoryAux.lean）。axiom 依存なし（純群論・Mathlib のみ）。
WP1-1 で namespace Common → LocalFieldBasics として配置（2026-07-06、rev v4.32.0-rc1/c093ecaf）。
-/
import Otriangle.LFB.Auxiliary.TopologicalAbelianization
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Torsion
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.LinearCombination

/-!
# GroupTheoryAux — トーション・商・完全列の群論補助（局所体非依存）

可換群 `G` とその商・捻れ部分群まわりの一般補題群（純群論）。局所復元
（剰余単数群 κ_v^× ≅ torsion(Fˣ/U)、値群 Z_s ≅ ℤ）の足場。

- `torsionCongr`           : 乗法群同型が捻れ部分群の同型を誘導。
- `torsionCongr_coe`       : その coe 作用（torsion クラスを ψ で写すだけ）。
- `torsion_map_eq`         : 乗法群同型は捻れ部分群を捻れ部分群へ写す。
- `torsionQuotMulEquiv`    : 完全列 `1 → V/U → G/U → G/V → 1` の捻れ部分の同定。
- `torsionQuotMulEquiv_apply` : その element-wise 仕様。
- `torsion_eq_lift_ker`    : 持ち上げ `wbar : G/U →* ℤᵐ` の核 = torsion(G/U)。
- `quotTorsionMulEquiv`    : `(G/U)/torsion ≃* Multiplicative ℤ`。
- `quotTorsionMulEquiv_apply` : その element-wise 仕様。
- `finite_middle_and_natCard_le_mul_of_exact` : exact 三項の有限性と位数上界。
- `exists_normal_cyclic_quotient_of_solvable` : 非自明有限可解群の非自明巡回商。

2026-07-12 追加（mathlib upstream 候補）:
- `monoidHom_int_eq`        : 同じ核と符号をもつ 2 つの全射 `G →* Multiplicative ℤ` は一致。
- `mulSemiringActionOfStable` / `smulCommClassOfStable` : Galois-stable な部分環
  （SubringClass 一般）への `MulSemiringAction` / `SMulCommClass` の一般構成。
- `exists_normal_central_subgroup_card_prime` : 非自明有限 p 群の中心にある位数 p の
  正規部分群。
-/

namespace LocalFieldBasics

/-! ## Finite exact triples -/

/-- If `A → B → C` is an exact pair of additive homomorphisms and the outer groups are finite,
then the middle group is finite and has cardinality at most `|A| * |C|`.

Proved by choosing a section of `g` over its range and, for every `b : B`, an `f`-preimage of
the resulting kernel element. These choices give an injection `B → A × C`, from which both
claims follow. -/
theorem finite_middle_and_natCard_le_mul_of_exact
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hexact : Function.Exact f g)
    [Finite A] [Finite C] :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  classical
  let s : g.range → B := fun y => Classical.choose y.2
  have hs (y : g.range) : g (s y) = y := Classical.choose_spec y.2
  have hpre (b : B) : ∃ x : A, f x = b - s ⟨g b, ⟨b, rfl⟩⟩ := by
    exact (hexact _).mp (by rw [map_sub, hs]; exact sub_self _)
  let a : B → A := fun b => Classical.choose (hpre b)
  have ha (b : B) : f (a b) = b - s ⟨g b, ⟨b, rfl⟩⟩ :=
    Classical.choose_spec (hpre b)
  let e : B → A × C := fun b => (a b, g b)
  have he : Function.Injective e := by
    intro b₁ b₂ h
    have haeq : a b₁ = a b₂ := congrArg Prod.fst h
    have hgeq : g b₁ = g b₂ := congrArg Prod.snd h
    have hseq : s ⟨g b₁, ⟨b₁, rfl⟩⟩ = s ⟨g b₂, ⟨b₂, rfl⟩⟩ := by
      apply congrArg s
      exact Subtype.ext hgeq
    calc
      b₁ = (b₁ - s ⟨g b₁, ⟨b₁, rfl⟩⟩) + s ⟨g b₁, ⟨b₁, rfl⟩⟩ :=
        (sub_add_cancel _ _).symm
      _ = f (a b₁) + s ⟨g b₁, ⟨b₁, rfl⟩⟩ := by rw [ha]
      _ = f (a b₂) + s ⟨g b₂, ⟨b₂, rfl⟩⟩ := by rw [haeq, hseq]
      _ = (b₂ - s ⟨g b₂, ⟨b₂, rfl⟩⟩) + s ⟨g b₂, ⟨b₂, rfl⟩⟩ := by rw [← ha]
      _ = b₂ := sub_add_cancel _ _
  letI : Finite B := Finite.of_injective e he
  exact ⟨inferInstance, by simpa using Nat.card_le_card_of_injective e he⟩

/-! ## Finite solvable groups -/

/-- Every nontrivial finite solvable group has a normal subgroup with nontrivial cyclic quotient.

The commutator is proper by solvability. Extend it to a maximal proper subgroup `K`; containment
of the commutator makes `K` normal, and maximality forces every nontrivial cyclic subgroup of
`G/K` to be the whole quotient. -/
theorem exists_normal_cyclic_quotient_of_solvable
    {G : Type*} [Group G] [Fintype G] [Nontrivial G] [IsSolvable G] :
    ∃ (K : Subgroup G) (hK : K.Normal),
      letI := hK
      Nontrivial (G ⧸ K) ∧ IsCyclic (G ⧸ K) := by
  have hcomm : ⁅(⊤ : Subgroup G), ⊤⁆ < ⊤ :=
    IsSolvable.commutator_lt_top_of_nontrivial G
  obtain ⟨K, hKcoatom, hcommK⟩ :=
    (eq_top_or_exists_le_coatom ⁅(⊤ : Subgroup G), ⊤⁆).resolve_left hcomm.ne
  have hKnormal : K.Normal := Subgroup.commutator_top_left_le_iff.mp <|
    (Subgroup.commutator_mono le_rfl le_top).trans hcommK
  refine ⟨K, hKnormal, ?_⟩
  letI := hKnormal
  haveI : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hKcoatom.1
  refine ⟨inferInstance, ?_⟩
  obtain ⟨q, hq⟩ := exists_ne (1 : G ⧸ K)
  have hpowTop : Subgroup.zpowers q = ⊤ := by
    let L : Subgroup G := (Subgroup.zpowers q).comap (QuotientGroup.mk' K)
    have hKL : K ≤ L := QuotientGroup.le_comap_mk' K (Subgroup.zpowers q)
    have hLne : L ≠ K := by
      intro hLK
      have hpBot : Subgroup.zpowers q = ⊥ := by
        apply Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
        change L = (⊥ : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K)
        rw [hLK]
        ext g
        simp
      exact (Subgroup.zpowers_ne_bot.mpr hq) hpBot
    have hKLt : K < L := lt_of_le_of_ne hKL (Ne.symm hLne)
    have hLtop : L = ⊤ := hKcoatom.2 L hKLt
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
    change L = (⊤ : Subgroup (G ⧸ K)).comap (QuotientGroup.mk' K)
    simp [hLtop]
  exact ⟨⟨q, (Subgroup.eq_top_iff' _).mp hpowTop⟩⟩

/-! ## Finite p-groups -/

/-- A nontrivial finite p-group contains a normal subgroup of order `p` in its center.

Proved by combining:
- `IsPGroup.center_nontrivial`, which makes the center a nontrivial p-group;
- `Sylow.exists_subgroup_le_card_pow_prime_of_le_card`, which extracts an order-`p` subgroup;
- centrality, which makes the extracted subgroup normal. -/
theorem exists_normal_central_subgroup_card_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Nontrivial G] (hp : IsPGroup p G) :
    ∃ C : Subgroup G, C ≤ Subgroup.center G ∧ C.Normal ∧ Nat.card C = p := by
  letI : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hpCenter : IsPGroup p (Subgroup.center G) := hp.to_subgroup _
  obtain ⟨n, hn, hcard⟩ := hpCenter.nontrivial_iff_card.mp inferInstance
  have hp_le_center : p ^ 1 ≤ Nat.card (Subgroup.center G) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos hn
  obtain ⟨C, hCcenter, hCcard⟩ :=
    Sylow.exists_subgroup_le_card_pow_prime_of_le_card
      (G := G) (n := 1) (Fact.out (p := p.Prime)) hp hp_le_center
  refine ⟨C, hCcenter, ?_, by simpa using hCcard⟩
  constructor
  intro z hz g
  have hzCenter := hCcenter hz
  rw [← hzCenter.comm g]
  simpa using hz

/-! ## Galois-stable subrings (mathlib upstream candidates) -/

/-- The semiring action on a subring stable under every algebra automorphism.
The action on elements is definitionally the restriction of the automorphism. -/
@[implicit_reducible]
def mulSemiringActionOfStable {k M A : Type*} [CommRing k] [CommRing M] [Algebra k M]
    [SetLike A M] [SubringClass A M] (S : A)
    (h : ∀ σ : M ≃ₐ[k] M, ∀ x ∈ S, σ x ∈ S) :
    MulSemiringAction (M ≃ₐ[k] M) S where
  smul σ x := ⟨σ x.1, h σ x.1 x.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ x y := Subtype.ext (map_add σ x.1 y.1)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ x y := Subtype.ext (map_mul σ x.1 y.1)

/-- A restricted Galois action commutes with scalars whose action, after coercion,
is multiplication by an element of the base field. This is the common core used
for integer subrings of local fields. -/
theorem smulCommClassOfStable {k M R A : Type*} [CommRing k] [CommRing M] [Algebra k M]
    [SetLike A M] [SubringClass A M] (S : A) [SMul R S] (algebraMapR : R → k)
    (hsmul : ∀ (r : R) (x : S), ((r • x : S) : M) = algebraMap k M (algebraMapR r) * x.1)
    (hstable : ∀ σ : M ≃ₐ[k] M, ∀ x ∈ S, σ x ∈ S) :
    letI := mulSemiringActionOfStable S hstable
    SMulCommClass (M ≃ₐ[k] M) R S := by
  letI := mulSemiringActionOfStable S hstable
  constructor
  intro σ r x
  apply Subtype.ext
  change σ (((r • x : S) : M)) =
    ((r • (⟨σ x.1, hstable σ x.1 x.2⟩ : S) : S) : M)
  rw [hsmul r x, hsmul r ⟨σ x.1, hstable σ x.1 x.2⟩, map_mul, σ.commutes]

/-! ## 一般補題: ℤ への 2 準同型の一意性（order-auto = id の核） -/

/-- 同じ核と符号をもつ 2 つの全射 `G →* Multiplicative ℤ` は一致する。
`ℤ` の順序群自己同型が自明であることの群論版（valuation-native チェーンの終段）。 -/
theorem monoidHom_int_eq {G : Type*} [CommGroup G]
    (f g : G →* Multiplicative ℤ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ x, f x = 1 ↔ g x = 1)
    (hsign : ∀ x, f x ≤ 1 ↔ g x ≤ 1) : f = g := by
  obtain ⟨a, ha⟩ := hg (Multiplicative.ofAdd 1)
  set m : ℤ := Multiplicative.toAdd (f a) with hm
  have key : ∀ x, Multiplicative.toAdd (f x) = m * Multiplicative.toAdd (g x) := by
    intro x
    set n : ℤ := Multiplicative.toAdd (g x) with hn
    have hgy : g (x * a ^ (-n)) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_mul, map_zpow]
      simp only [toAdd_mul, toAdd_zpow, ha, toAdd_ofAdd, ← hn, toAdd_one, smul_eq_mul]
      ring
    have hfy : f (x * a ^ (-n)) = 1 := (hker _).mpr hgy
    have h2 := congrArg Multiplicative.toAdd hfy
    rw [map_mul, map_zpow] at h2
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul, ← hm] at h2
    linear_combination h2
  obtain ⟨c, hc⟩ := hf (Multiplicative.ofAdd 1)
  have hmdvd : m ∣ 1 := by
    refine ⟨Multiplicative.toAdd (g c), ?_⟩
    have := key c
    rw [hc, toAdd_ofAdd] at this
    linarith [this]
  have hpos : 0 < m := by
    have hga : ¬ (g a ≤ 1) := by rw [ha]; decide
    have hfa : ¬ (f a ≤ 1) := fun h => hga ((hsign a).mp h)
    rw [hm]
    by_contra hle
    rw [not_lt] at hle
    apply hfa
    have hle' : Multiplicative.toAdd (f a) ≤ Multiplicative.toAdd (1 : Multiplicative ℤ) := by
      rw [toAdd_one]; exact hle
    exact Multiplicative.toAdd_le.mp hle'
  have hm1 : m = 1 := Int.eq_one_of_dvd_one (le_of_lt hpos) hmdvd
  ext x
  have := key x
  rw [hm1, one_mul] at this
  exact Multiplicative.toAdd.injective this

/-- 乗法群の同型は捻れ部分群の同型を誘導する。 -/
noncomputable def torsionCongr {X Y : Type*} [CommGroup X] [CommGroup Y] (ψ : X ≃* Y) :
    CommGroup.torsion X ≃* CommGroup.torsion Y :=
  (ψ.subgroupMap (CommGroup.torsion X)).trans
    (MulEquiv.subgroupCongr (by
      ext y
      simp only [Subgroup.mem_map, CommGroup.mem_torsion]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (ψ : X →* Y).isOfFinOrder hx
      · intro hy
        exact ⟨ψ.symm y, (ψ.symm : Y →* X).isOfFinOrder hy, by simp⟩))

/-- `torsionCongr ψ` の coe 作用: torsion クラスを ψ で写すだけ。 -/
theorem torsionCongr_coe {X Y : Type*} [CommGroup X] [CommGroup Y] (ψ : X ≃* Y)
    (t : CommGroup.torsion X) :
    ((torsionCongr ψ t : CommGroup.torsion Y) : Y) = ψ ((t : CommGroup.torsion X) : X) := by
  simp only [torsionCongr, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

/-- 乗法群の同型は捻れ部分群を捻れ部分群に写す（`QuotientGroup.congr` の仮説用）。 -/
theorem torsion_map_eq {X Y : Type*} [CommGroup X] [CommGroup Y] (ψ : X ≃* Y) :
    (CommGroup.torsion X).map (ψ : X →* Y) = CommGroup.torsion Y := by
  ext y
  simp only [Subgroup.mem_map, CommGroup.mem_torsion]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (ψ : X →* Y).isOfFinOrder hx
  · intro hy; exact ⟨ψ.symm y, (ψ.symm : Y →* X).isOfFinOrder hy, by simp⟩

/-- 一般補題（完全列 `1 → V/U → G/U → G/V → 1` の捻れ部分の同定）。アーベル群 `G` とその部分群
    `U ≤ V` について、商 `V/U` が有限（したがって捻れ）かつ `G/V` が捻れ自由
    （`gⁿ ∈ V ⇒ g ∈ V`）ならば `torsion (G ⧸ U)` は `V ⧸ (U.subgroupOf V)` に一致する。
    局所完全列で `G = Fˣ, V = 𝒪_v^×, U = 1+m_v` の場合、`torsion(Fˣ/U) ≃* 𝒪_v^×/(1+m_v) = κ_v^×`
    を与える（`Fˣ/𝒪_v^× ≅ ℤ` が捻れ自由、`𝒪_v^×/(1+m_v) ≅ κ_v^×` が有限）。 -/
noncomputable def torsionQuotMulEquiv {G : Type*} [CommGroup G] (U V : Subgroup G)
    (hUV : U ≤ V) [Finite (V ⧸ U.subgroupOf V)]
    (hfree : ∀ (g : G) (n : ℕ), 0 < n → g ^ n ∈ V → g ∈ V) :
    CommGroup.torsion (G ⧸ U) ≃* (V ⧸ U.subgroupOf V) := by
  set f : V →* G ⧸ U := (QuotientGroup.mk' U).comp V.subtype with hf
  have hker : f.ker = U.subgroupOf V := by
    ext x
    simp only [hf, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
  haveI : Finite f.range := by
    have hfin : Finite (V ⧸ f.ker) := by rw [hker]; infer_instance
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hrange : CommGroup.torsion (G ⧸ U) = f.range := by
    ext y
    constructor
    · intro hy
      rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hy
      obtain ⟨n, hn, hyn⟩ := hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U y
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hyn
      exact ⟨⟨g, hfree g n hn (hUV hyn)⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      rw [CommGroup.mem_torsion]
      have hz : IsOfFinOrder (⟨f x, x, rfl⟩ : f.range) := isOfFinOrder_of_finite _
      simpa using f.range.subtype.isOfFinOrder hz
  exact (MulEquiv.subgroupCongr hrange).trans
    ((QuotientGroup.quotientKerEquivRange f).symm.trans (QuotientGroup.quotientMulEquivOfEq hker))

/-- `torsionQuotMulEquiv` の apply: torsion クラス `t`（代表 `↑t = mk_U x`, `x ∈ V`）を
    `V ⧸ (U.subgroupOf V)` の `x` のクラスに送る（完全列の torsion 同定の element-wise 仕様）。 -/
theorem torsionQuotMulEquiv_apply {G : Type*} [CommGroup G] (U V : Subgroup G)
    (hUV : U ≤ V) [Finite (V ⧸ U.subgroupOf V)]
    (hfree : ∀ (g : G) (n : ℕ), 0 < n → g ^ n ∈ V → g ∈ V)
    (t : CommGroup.torsion (G ⧸ U)) (x : V)
    (hx : (t : G ⧸ U) = QuotientGroup.mk' U (x : G)) :
    torsionQuotMulEquiv U V hUV hfree t = QuotientGroup.mk' (U.subgroupOf V) x := by
  -- f := (mk' U).comp V.subtype。`quotientKerEquivRange f` の symm を `symm_apply_eq` で潰す。
  have key : ∀ (hh : CommGroup.torsion (G ⧸ U)
        = ((QuotientGroup.mk' U).comp V.subtype).range),
      (QuotientGroup.quotientKerEquivRange ((QuotientGroup.mk' U).comp V.subtype)).symm
        ((MulEquiv.subgroupCongr hh) t) = QuotientGroup.mk x := by
    intro hh
    rw [MulEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [MulEquiv.subgroupCongr_apply, hx]
    rfl
  unfold torsionQuotMulEquiv
  simp only [MulEquiv.trans_apply, key, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.mk'_apply]

/-- `wbar : (G ⧸ U) →* Multiplicative ℤ`（`w : G →* ℤᵐ` を `U ≤ ker w` で持ち上げ）の核は
    `torsion (G ⧸ U)` に一致する。捻れ自由 ℤ ゆえ torsion ⊆ ker、`ker w / U` 有限ゆえ ker ⊆ torsion。 -/
theorem torsion_eq_lift_ker {G : Type*} [CommGroup G] (U : Subgroup G)
    (w : G →* Multiplicative ℤ) (hUw : U ≤ w.ker)
    [Finite (w.ker ⧸ U.subgroupOf w.ker)] :
    CommGroup.torsion (G ⧸ U) = (QuotientGroup.lift U w hUw).ker := by
  classical
  set wbar : (G ⧸ U) →* Multiplicative ℤ := QuotientGroup.lift U w hUw with hwbar
  set f : w.ker →* G ⧸ U := (QuotientGroup.mk' U).comp (w.ker).subtype with hf
  have hfker : f.ker = U.subgroupOf w.ker := by
    ext x
    simp only [hf, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
  have hwbarker : wbar.ker = f.range := by
    ext z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U z
    simp only [MonoidHom.mem_ker, hwbar, QuotientGroup.lift_mk', MonoidHom.mem_range, hf,
      MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
    constructor
    · intro hg
      exact ⟨⟨g, by rwa [MonoidHom.mem_ker]⟩, rfl⟩
    · rintro ⟨y, hy⟩
      have hyk : w (y : G) = 1 := by have := y.2; rwa [MonoidHom.mem_ker] at this
      rw [QuotientGroup.eq] at hy
      have hmem : (y : G)⁻¹ * g ∈ w.ker := hUw hy
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyk, inv_one, one_mul] at hmem
      exact hmem
  haveI : Finite f.range := by
    have hq : Finite (w.ker ⧸ f.ker) := by rw [hfker]; infer_instance
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  apply le_antisymm
  · intro z hz
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hz
    obtain ⟨n, hn, hzn⟩ := hz
    rw [MonoidHom.mem_ker]
    have hpow : (wbar z) ^ n = 1 := by rw [← map_pow, hzn, map_one]
    have h0 := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact toAdd_eq_zero.mp h
  · intro z hz
    rw [hwbarker] at hz
    rw [CommGroup.mem_torsion]
    have hzfin : IsOfFinOrder (⟨z, hz⟩ : f.range) := isOfFinOrder_of_finite _
    simpa using f.range.subtype.isOfFinOrder hzfin

/-- 一般補題: アーベル群 `G` と全射 `w : G →* Multiplicative ℤ`、部分群 `U ≤ ker w` について、
    `ker w / U` が有限なら `(G ⧸ U) ⧸ torsion ≃* Multiplicative ℤ`。 -/
noncomputable def quotTorsionMulEquiv {G : Type*} [CommGroup G] (U : Subgroup G)
    (w : G →* Multiplicative ℤ) (hsurj : Function.Surjective w) (hUw : U ≤ w.ker)
    [Finite (w.ker ⧸ U.subgroupOf w.ker)] :
    (G ⧸ U) ⧸ CommGroup.torsion (G ⧸ U) ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq (torsion_eq_lift_ker U w hUw)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (QuotientGroup.lift U w hUw)
      (fun m => by obtain ⟨g, hg⟩ := hsurj m; exact ⟨QuotientGroup.mk' U g, hg⟩))

/-- `quotTorsionMulEquiv` の apply: `g : G` の二重商クラスを `w g` に送る（element-wise 仕様、`rfl`）。 -/
theorem quotTorsionMulEquiv_apply {G : Type*} [CommGroup G] (U : Subgroup G)
    (w : G →* Multiplicative ℤ) (hsurj : Function.Surjective w) (hUw : U ≤ w.ker)
    [Finite (w.ker ⧸ U.subgroupOf w.ker)] (g : G) :
    quotTorsionMulEquiv U w hsurj hUw
        (QuotientGroup.mk' _ (QuotientGroup.mk' U g)) = w g := rfl

end LocalFieldBasics
