import Otriangle.LFB.Extension.CompositumUnramified
import Otriangle.LFB.Extension.CompositumDegree

/-!
# Compositum with an unramified leg over a general base

For a finite Galois unramified extension `U/k` and a general finite extension `L/k` sitting in a
common roof, this module constructs the compositum leg `W = L·U` inside the roof, proves that it
is Galois and unramified over `L`, computes its degree via the order of the arithmetic Frobenius,
and identifies the cross-base restriction of Frobenius as the residue-degree power.  Unlike the
landed compositum lemmas, no Galois hypothesis on `W/k` or `L/k` is required.

## Main results

* `LocalFieldBasics.compositumLegField` / `compositumLegHom`: the compositum leg and the
  `k`-algebra embedding of the unramified leg.
* `LocalFieldBasics.compositumLegField_isGalois` / `compositumLegField_compositum`: Galoisness
  over `L` and the generation property over `k`.
* `LocalFieldBasics.unramified_of_compositum_with_unramified_left`: `W/L` is unramified.
* `LocalFieldBasics.compositumRestrictionHom_arithFrobenius`: cross-base Frobenius restriction.
* `LocalFieldBasics.compositum_unramified_finrank_mul`: the degree identity
  `[W:L]·f(L/k) = [U:k]`.
-/

open ValuativeRel IsLocalRing IntermediateField

noncomputable section

namespace LocalFieldBasics

universe u


section CompositumLeg

variable {k L U R : Type u} [Field k] [Field L] [Field U] [Field R]
  [Algebra k L] [Algebra k U] [Algebra k R] [Algebra L R] [Algebra U R]
  [IsScalarTower k L R] [IsScalarTower k U R]
  [FiniteDimensional k L] [FiniteDimensional k U] [IsGalois k U]

/-- 屋根 R 内の合成脚 `W = L·U`（L 上の中間体として）。 -/
noncomputable def compositumLegField : IntermediateField L R :=
  IntermediateField.adjoin L (Set.range (algebraMap U R))

/-- U から合成脚への k-代数準同型。 -/
noncomputable def compositumLegHom :
    U →ₐ[k] ↥(compositumLegField (L := L) (U := U) (R := R)) where
  toFun x := ⟨algebraMap U R x,
    IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' r := Subtype.ext (by
    change algebraMap U R (algebraMap k U r) = algebraMap k R r
    rw [← IsScalarTower.algebraMap_apply k U R])

omit [FiniteDimensional k L] [FiniteDimensional k U] [IsGalois k U] in
/-- 合成脚の展開: 包含の値。 -/
theorem compositumLegHom_val (x : U) :
    ((compositumLegHom (k := k) (L := L) (U := U) (R := R) x : _) : R) =
      algebraMap U R x := rfl

include k in
omit [FiniteDimensional k L] in
/-- **合成脚は L 上 Galois**（U/k Galois の分割体を L に持ち上げる）。 -/
theorem compositumLegField_isGalois :
    IsGalois L ↥(compositumLegField (L := L) (U := U) (R := R)) := by
  obtain ⟨T, hT₁, hT₂⟩ := IsGalois.is_separable_splitting_field k U
  rw [isSplittingField_iff_intermediateField] at hT₂
  let Wf := compositumLegField (L := L) (U := U) (R := R)
  let iUW := compositumLegHom (k := k) (L := L) (U := U) (R := R)
  let T' := T.map (algebraMap k L)
  suffices h : T'.IsSplittingField L ↥Wf from
    IsGalois.of_separable_splitting_field (p := T') hT₁.map
  rw [isSplittingField_iff_intermediateField]
  have hsplitW : (T'.map (algebraMap L ↥Wf)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom hT₂.1 iUW
  refine ⟨hsplitW, ?_⟩
  -- 根の adjoin が全体
  apply IntermediateField.lift_injective Wf
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  -- 像の根集合 = R の根集合
  have himage : Subtype.val '' (T'.rootSet ↥Wf) = T'.rootSet R := by
    have := hsplitW.image_rootSet Wf.val
    simpa using this
  rw [himage]
  -- T' と T の根集合は一致
  have hroots : T'.rootSet R = T.rootSet R := by
    simp [Set.ext_iff, Polynomial.mem_rootSet', T']
  rw [hroots]
  -- 目標: adjoin L (T.rootSet R) = Wf
  have hUroots : (IsScalarTower.toAlgHom k U R) '' (T.rootSet U) = T.rootSet R := by
    exact hT₂.1.image_rootSet (IsScalarTower.toAlgHom k U R)
  apply le_antisymm
  · -- ⊆: 根は U の像
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [← hUroots] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
  · -- ⊇: U の像は根で生成
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ IntermediateField.adjoin k (T.rootSet U) := by
      rw [hT₂.2]
      trivial
    have hmap : algebraMap U R y ∈
        (IntermediateField.adjoin k (T.rootSet U)).map
          (IsScalarTower.toAlgHom k U R) :=
      ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map, hUroots] at hmap
    -- k-adjoin ⊆ L-adjoin
    have hle : IntermediateField.adjoin k (T.rootSet R) ≤
        (IntermediateField.adjoin L (T.rootSet R)).restrictScalars k := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact IntermediateField.subset_adjoin _ _
    exact hle hmap

include k in
omit [IsGalois k U] in
/-- **合成脚の compositum 性**: L と U の像が k 上生成する。 -/
theorem compositumLegField_compositum :
    letI : Algebra U ↥(compositumLegField (L := L) (U := U) (R := R)) :=
      (compositumLegHom (k := k) (L := L) (U := U) (R := R)).toRingHom.toAlgebra
    Algebra.adjoin k
      (Set.range (algebraMap L
        ↥(compositumLegField (L := L) (U := U) (R := R))) ∪
       Set.range (algebraMap U
        ↥(compositumLegField (L := L) (U := U) (R := R)))) = ⊤ := by
  letI : Algebra U ↥(compositumLegField (L := L) (U := U) (R := R)) :=
    (compositumLegHom (k := k) (L := L) (U := U) (R := R)).toRingHom.toAlgebra
  let Wf := compositumLegField (L := L) (U := U) (R := R)
  -- 中間体レベルの等式に持ち上げる
  have htop : IntermediateField.adjoin L
      (Set.range (algebraMap U ↥Wf)) = (⊤ : IntermediateField L ↥Wf) := by
    apply IntermediateField.lift_injective Wf
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    have himg : Subtype.val '' (Set.range (algebraMap U ↥Wf)) =
        Set.range (algebraMap U R) := by
      ext z
      constructor
      · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨algebraMap U ↥Wf u, ⟨u, rfl⟩, rfl⟩
    rw [himg]
    rfl
  -- IntermediateField.adjoin L S = ⊤ ⟹ Algebra.adjoin k (L の像 ∪ S) = ⊤
  have hrestrict : (IntermediateField.adjoin L
      (Set.range (algebraMap U ↥Wf))).restrictScalars k = ⊤ := by
    rw [htop]
    rfl
  have hIF : IntermediateField.adjoin k
      (Set.range (algebraMap L ↥Wf) ∪ Set.range (algebraMap U ↥Wf)) =
        (⊤ : IntermediateField k ↥Wf) := by
    rw [eq_top_iff]
    intro z hzt
    clear hzt
    have hz : z ∈ IntermediateField.adjoin L (Set.range (algebraMap U ↥Wf)) := by
      rw [htop]
      trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    | algebraMap x => exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
    | inv x _ hx => exact inv_mem hx
  -- IntermediateField.adjoin = ⊤ から Algebra.adjoin = ⊤ へ
  have halg := congrArg IntermediateField.toSubalgebra hIF
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic] at halg
  · exact halg
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨l, rfl⟩ := hx
      exact (((IsIntegral.of_finite k l).map
        (IsScalarTower.toAlgHom k L ↥Wf))).isAlgebraic
    · obtain ⟨u, rfl⟩ := hx
      exact (((IsIntegral.of_finite k u).map
        (compositumLegHom (k := k) (L := L) (U := U) (R := R)))).isAlgebraic

end CompositumLeg


section StageW

variable {k L U W : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
  [Algebra k W] [FiniteDimensional k W] [ValuativeExtension k W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W] [ValuativeExtension U W]
  [IsScalarTower k L W] [IsScalarTower k U W]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k U] [ValuativeExtension k U] [FiniteDimensional k W] [ValuativeExtension k W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W] [FiniteDimensional U W] [ValuativeExtension U W] in
/-- 制限準同型は体レベルで包含と可換。 -/
theorem compositumRestrictionHom_commutes
    (σ : W ≃ₐ[L] W) (y : U) :
    algebraMap U W
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ y) =
      σ (algebraMap U W y) :=
  (MulSemiringAction.toAlgEquiv k W σ).restrictNormal_commutes U y

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [ValuativeExtension k W] in
/-- cross-base 剰余正方形: 剰余 Galois 作用は制限と可換。 -/
private theorem compositumRestrictionHom_residueGalHom
    (σ : W ≃ₐ[L] W) (z : 𝓀[U]) :
    algebraMap 𝓀[U] 𝓀[W]
        (residueGalHom k U
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ) z) =
      residueGalHom L W σ (algebraMap 𝓀[U] 𝓀[W] z) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hresU (τ : U ≃ₐ[k] U) (x : 𝒪[U]) :
      residueGalHom k U τ (Ideal.Quotient.mk 𝓂[U] x) =
        Ideal.Quotient.mk 𝓂[U] (τ • x) := rfl
  have hresW (τ : W ≃ₐ[L] W) (x : 𝒪[W]) :
      residueGalHom L W τ (Ideal.Quotient.mk 𝓂[W] x) =
        Ideal.Quotient.mk 𝓂[W] (τ • x) := rfl
  have halg (x : 𝒪[U]) :
      algebraMap 𝓀[U] 𝓀[W] (Ideal.Quotient.mk 𝓂[U] x) =
        Ideal.Quotient.mk 𝓂[W] (algebraMap 𝒪[U] 𝒪[W] x) := rfl
  calc
    algebraMap 𝓀[U] 𝓀[W]
        (residueGalHom k U
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ)
          (Ideal.Quotient.mk 𝓂[U] y)) =
        algebraMap 𝓀[U] 𝓀[W]
          (Ideal.Quotient.mk 𝓂[U]
            (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ • y)) :=
      congrArg (algebraMap 𝓀[U] 𝓀[W]) (hresU _ _)
    _ = (show 𝓀[W] from Ideal.Quotient.mk 𝓂[W]
          (algebraMap 𝒪[U] 𝒪[W]
            (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ • y))) :=
      halg _
    _ = (show 𝓀[W] from Ideal.Quotient.mk 𝓂[W]
          (σ • algebraMap 𝒪[U] 𝒪[W] y)) := by
      apply congrArg (Ideal.Quotient.mk 𝓂[W])
      exact Subtype.ext (compositumRestrictionHom_commutes (k := k) σ (y : U))
    _ = residueGalHom L W σ
          (Ideal.Quotient.mk 𝓂[W] (algebraMap 𝒪[U] 𝒪[W] y)) :=
      (hresW _ _).symm
    _ = residueGalHom L W σ
          (algebraMap 𝓀[U] 𝓀[W] (Ideal.Quotient.mk 𝓂[U] y)) :=
      congrArg (residueGalHom L W σ) (halg y).symm

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [ValuativeExtension k W] in
/-- W2: 不分岐脚との compositum は左脚上不分岐（compositum の k-Galois 性を仮定しない）。 -/
theorem unramified_of_compositum_with_unramified_left
    (hU : IsUnramifiedLocalExt k U)
    (hcompositum : Algebra.adjoin k
      (Set.range (algebraMap L W) ∪ Set.range (algebraMap U W)) = ⊤) :
    IsUnramifiedLocalExt L W := by
  -- 剰余 Galois 準同型の単射性に帰着
  have hinj : Function.Injective (residueGalHom L W) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm
    · intro σ hσ
      change σ = 1
      -- σ の U への制限は剰余自明
      have hres : residueGalHom k U
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ) = 1 := by
        ext z
        apply (algebraMap 𝓀[U] 𝓀[W]).injective
        rw [compositumRestrictionHom_residueGalHom (k := k) σ z]
        have : residueGalHom L W σ = 1 := hσ
        rw [this]
        rfl
      have hfixU : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ = 1 :=
        (residueGalHom_injective_of_unramified hU) (by simpa using hres)
      -- 両脚で自明 ⟹ compositum 全体で自明
      have hkAlg : (MulSemiringAction.toAlgEquiv k W σ).toAlgHom =
          (AlgHom.id k W) := by
        apply AlgHom.ext_of_adjoin_eq_top hcompositum
        intro x hx
        rcases hx with hx | hx
        · obtain ⟨x, rfl⟩ := hx
          exact σ.commutes x
        · obtain ⟨x, rfl⟩ := hx
          calc
            σ (algebraMap U W x) =
                algebraMap U W
                  (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ x) :=
              (compositumRestrictionHom_commutes (k := k) σ x).symm
            _ = algebraMap U W ((1 : U ≃ₐ[k] U) x) := by rw [hfixU]
            _ = algebraMap U W x := rfl
      apply AlgEquiv.ext
      intro x
      exact DFunLike.congr_fun hkAlg x
    · exact bot_le
  -- 単射性 ⟹ 不分岐（isUnramifiedLocalExt_of_residueGalHom_injective の再導出）
  let e : (W ≃ₐ[L] W) ≃ (𝓀[W] ≃ₐ[𝓀[L]] 𝓀[W]) :=
    Equiv.ofBijective (residueGalHom L W) ⟨hinj, residueGalHom_surjective⟩
  have hc := Nat.card_congr e
  rw [IsGalois.card_aut_eq_finrank L W,
    IsGalois.card_aut_eq_finrank 𝓀[L] 𝓀[W]] at hc
  exact hc.symm

omit [FiniteDimensional k W] [ValuativeExtension k W] in
/-- W3: cross-base の Frobenius 制限は剰余次数冪。 -/
theorem compositumRestrictionHom_arithFrobenius
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W) :
    compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) =
      arithFrobenius k U hU ^ (Module.finrank 𝓀[k] 𝓀[L]) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : Fintype 𝓀[L] := Fintype.ofFinite _
  have hFrobU :
      residueGalHom k U (arithFrobenius k U hU) =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U] := by
    simpa [residueGalEquiv] using residueGalEquiv_arithFrobenius hU
  have hFrobW :
      residueGalHom L W (arithFrobenius L W hW) =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[L] 𝓀[W] := by
    simpa [residueGalEquiv] using residueGalEquiv_arithFrobenius hW
  have hcard : Fintype.card 𝓀[L] =
      Fintype.card 𝓀[k] ^ (Module.finrank 𝓀[k] 𝓀[L]) :=
    Module.card_eq_pow_finrank
  have hpow : ∀ (j : ℕ) (z : 𝓀[U]),
      ((FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U]) ^ j) z =
        z ^ (Fintype.card 𝓀[k]) ^ j := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih =>
        intro z
        rw [pow_succ, pow_succ]
        change ((FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U]) ^ j)
          ((FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U]) z) = _
        rw [show (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] 𝓀[U]) z =
          z ^ Fintype.card 𝓀[k] from rfl]
        rw [ih]
        rw [← pow_mul, mul_comm]
  apply residueGalHom_injective_of_unramified hU
  ext z
  apply (algebraMap 𝓀[U] 𝓀[W]).injective
  calc
    algebraMap 𝓀[U] 𝓀[W]
        (residueGalHom k U
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
            (arithFrobenius L W hW)) z) =
        residueGalHom L W (arithFrobenius L W hW)
          (algebraMap 𝓀[U] 𝓀[W] z) :=
      compositumRestrictionHom_residueGalHom (k := k) _ z
    _ = (algebraMap 𝓀[U] 𝓀[W] z) ^ Fintype.card 𝓀[L] := by
      rw [hFrobW]
      rfl
    _ = algebraMap 𝓀[U] 𝓀[W] (z ^ Fintype.card 𝓀[L]) := by
      rw [map_pow]
    _ = algebraMap 𝓀[U] 𝓀[W]
        (residueGalHom k U
          (arithFrobenius k U hU ^ (Module.finrank 𝓀[k] 𝓀[L])) z) := by
      apply congrArg (algebraMap 𝓀[U] 𝓀[W])
      rw [map_pow, hFrobU, hpow, hcard]

omit [FiniteDimensional k W] [ValuativeExtension k W] in
/-- W4: compositum の次数公式（orderOf 経由・剰余算術不要）。 -/
theorem compositum_unramified_finrank_mul
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    (hcompositum : Algebra.adjoin k
      (Set.range (algebraMap L W) ∪ Set.range (algebraMap U W)) = ⊤)
    (hdvd : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank k U) :
    Module.finrank L W * Module.finrank 𝓀[k] 𝓀[L] = Module.finrank k U := by
  have hinj : Function.Injective
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)) := by
    apply compositumRestrictionHom_injective (k := k) (L := U) (U := L) (M := W)
    rw [Set.union_comm]
    exact hcompositum
  have horder : orderOf (arithFrobenius L W hW) = Module.finrank L W :=
    (orderOf_arithFrobenius hW).trans hW
  have horderU : orderOf (arithFrobenius k U hU) = Module.finrank k U :=
    (orderOf_arithFrobenius hU).trans hU
  have hmap : orderOf (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
      (arithFrobenius L W hW)) = Module.finrank L W := by
    rw [orderOf_injective _ hinj, horder]
  rw [compositumRestrictionHom_arithFrobenius (k := k) hU hW] at hmap
  rw [orderOf_pow, horderU, Nat.gcd_eq_right hdvd] at hmap
  rw [← hmap]
  exact Nat.div_mul_cancel hdvd

end StageW


/-! ## Galois 仮定を外した塔補題 -/

section TowerGeneral

variable {K E M : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K E] [FiniteDimensional K E] [ValuativeExtension K E]
  [Algebra.IsSeparable K E]
  [Algebra K M] [FiniteDimensional K M] [ValuativeExtension K M]
  [Algebra.IsSeparable K M]
  [Algebra E M] [IsScalarTower K E M]

include K in
/-- 有限局所塔で上の付値は中間体の付値を制限する（Galois 仮定なしの変種）。 -/
theorem valuativeExtension_of_local_tower_general :
    ValuativeExtension E M := by
  have isIntegral_map_iff (x : E) :
      IsIntegral 𝒪[K] (algebraMap E M x) ↔ IsIntegral 𝒪[K] x := by
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      apply (algebraMap E M).injective
      rw [map_zero, Polynomial.hom_eval₂]
      simpa only [IsScalarTower.algebraMap_eq 𝒪[K] E M] using hpx
    · intro hx
      exact hx.map (IsScalarTower.toAlgHom K E M)
  have algebraMap_mem_integer_iff (x : E) :
      algebraMap E M x ∈ 𝒪[M] ↔ x ∈ 𝒪[E] := by
    rw [← integralClosure_eq_integer K M, ← integralClosure_eq_integer K E]
    exact isIntegral_map_iff x
  exact
    ⟨fun a b ↦ by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [← ValuativeRel.div_vle_one_iff ((map_ne_zero (algebraMap E M)).mpr hb),
          ← ValuativeRel.div_vle_one_iff hb, ← map_div₀]
        rw [Valuation.Compatible.vle_iff_le (v := valuation M),
          Valuation.Compatible.vle_iff_le (v := valuation E)]
        simp only [map_one]
        have hmemM : ∀ y : M, y ∈ 𝒪[M] ↔ valuation M y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        have hmemE : ∀ y : E, y ∈ 𝒪[E] ↔ valuation E y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        rw [← hmemM, ← hmemE]
        exact algebraMap_mem_integer_iff (a / b)⟩

omit [FiniteDimensional K E] [FiniteDimensional K M] in
/-- 剰余体の代数写像は塔をなす（Galois 仮定なしの変種）。 -/
theorem residueScalarTower_of_local_tower_general
    [ValuativeExtension E M] :
    IsScalarTower 𝓀[K] 𝓀[E] 𝓀[M] := by
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply congrArg (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]))
  apply Subtype.ext
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq K E M) x.1

end TowerGeneral

end LocalFieldBasics
