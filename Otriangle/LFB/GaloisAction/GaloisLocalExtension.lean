import Otriangle.LFB.LocalField.OrdHom
import Otriangle.LFB.Auxiliary.GroupTheoryAux
import Otriangle.LFB.Tate.TateLowDegree
import Otriangle.LFB.LocalField.Units
import Otriangle.LFB.Extension.CompleteIntegralClosure
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# WP5 の器: 有限 Galois 局所拡大の付値保存＋Rep 化＋付値 SES（CP5-1b→CP5-1）

有限 Galois 局所拡大 `L/k`（`k`, `L` はともに非アルキメデス局所体）における

- **本丸（CP5-1b・valuation-native）**: `valuation_algEquiv_apply`
  （`σ ∈ Gal(L/k)` が正準付値を保存する）。CP5-1c 主定理 `IsIntegralClosure 𝒪[L] 𝒪[k] L`
  （付値延長一意性・`import CompleteIntegralClosure` で発火）を土台に **norm-free** で実証明。
  設計チェーン: σ は 𝒪[k] を固定 ⇒ 整閉包 = 𝒪[L] を集合として保存
  （`integralClosure_eq_integer`）⇒ `v∘σ ≃ v`（同値付値）⇒ ℤ 値群 order-auto = id で等号。
  order-auto = id は `ordHom`（値群 ≅ ℤᵐ⁰）への還元と、単数群 ℤ への 2 準同型の一意性
  （`GroupTheoryAux` の `monoidHom_int_eq`）で discharge。

- **CP5-1 器**: `galMulSemiringAction`（`MulSemiringAction (L ≃ₐ[k] L) 𝒪[L]`）、
  単数への `MulDistribMulAction`、`Rep` packaging（`galIntegerUnits`/`galUnits`）、
  `ordHom` の Gal 不変性、付値 SES
  `1 → 𝒪[L]ˣ → Lˣ → ℤ → 0`（`ShortComplex.ShortExact`）。

`ordHom` の基本 API は `OrdHom`、文脈非依存の群論・Rep 補題は `GroupTheoryAux` に置く。

## 宇宙

`k` と `L` の宇宙は独立でよい（`galUnits k L` は `Field k`・`Field L`・`Algebra k L` のみを要求）。
唯一の例外が Tate コホモロジーで、係数環・群・台加群を同一宇宙に強制するため、`Rep ℤ` の
Tate 版 Hilbert 90 `tate_one_units_isZero` は `Type 0` 専用のままにし、任意宇宙版は係数を
`ULift ℤ` に取った `galUnitsGeneral` 上の `tate_one_units_isZeroGeneral` として与える。
両者は係数環に依らない `tate_one_units_isZero_of_addEquiv` から従う。

## 符号規約

`ordHom`（OrdHom.lean）の符号規約 **π ↦ ofAdd(負)** をそのまま踏襲（CP5-1 承認）。
SES の完全性・mono・epi は符号非依存。arithmetic Frobenius / 古典 ord への符号反転は CP5-5 に委譲。
-/

open ValuativeRel CategoryTheory
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u v

/-! ## 文脈: 有限 Galois 局所拡大 -/

section CanonicalContext

variable {k : Type u} {L : Type v}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-! ## 本丸（CP5-1b）: σ は付値・整数環を保存 -/

/-- **σ は整数環を集合として保存**（CP5-1c 主定理 `integralClosure_eq_integer`・norm-free）。
`σ` は `k`-環自己同型ゆえ `𝒪[k]` を固定 → 整元性を保存 → `𝒪[L]` を保存。 -/
theorem algEquiv_mem_integer (σ : L ≃ₐ[k] L) {x : L} (hx : x ∈ 𝒪[L]) : σ x ∈ 𝒪[L] := by
  have h1 : IsIntegral 𝒪[k] x := (integralClosure_eq_integer k L x).mpr hx
  have h2 : IsIntegral 𝒪[k] (σ x) := by
    simpa using h1.map (σ.restrictScalars 𝒪[k]).toAlgHom
  exact (integralClosure_eq_integer k L (σ x)).mp h2

/-- **本丸（CP5-1b・valuation-native）**: `σ ∈ Gal(L/k)` は正準付値を保存する。
集合保存 → 同値付値 → 値群 ℤᵐ⁰ の順序自己同型 = id で等号。norm-free。 -/
theorem valuation_algEquiv_apply (σ : L ≃ₐ[k] L) (x : L) :
    valuation L (σ x) = valuation L x := by
  have hmem : ∀ y : L, y ∈ 𝒪[L] ↔ valuation L y ≤ 1 := fun y => Valuation.mem_integer_iff _ _
  have hpres : ∀ y : L, valuation L (σ y) ≤ 1 ↔ valuation L y ≤ 1 := by
    intro y
    rw [← hmem, ← hmem]
    exact ⟨fun h => by simpa using algEquiv_mem_integer σ⁻¹ h, algEquiv_mem_integer σ⟩
  have hisEquiv : ((valuation L).comap σ.toRingEquiv.toRingHom).IsEquiv (valuation L) :=
    Valuation.isEquiv_of_val_le_one (fun y => hpres y)
  set Uσ : Lˣ ≃* Lˣ := Units.mapEquiv σ.toRingEquiv.toMulEquiv with hUσ
  have hcoeU : ∀ u : Lˣ, ((Uσ u : Lˣ) : L) = σ (u : L) := fun u => rfl
  have hfg : ordHom L = (ordHom L).comp Uσ.toMonoidHom := by
    apply monoidHom_int_eq
    · exact ordHom_surjective
    · exact ordHom_surjective.comp Uσ.surjective
    · intro u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [ordHom_eq_one_iff_val, ordHom_eq_one_iff_val, hcoeU]
      exact (hisEquiv.eq_one_iff_eq_one (x := (u : L))).symm
    · intro u
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [ordHom_le_one_iff, ordHom_le_one_iff, hcoeU]
      exact (hpres (u : L)).symm
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hu : ordHom L (Units.mk0 x hx) = ordHom L (Uσ (Units.mk0 x hx)) :=
      DFunLike.congr_fun hfg (Units.mk0 x hx)
    have := valuation_eq_of_ordHom_eq hu
    rw [hcoeU] at this
    simpa using this.symm

/-! ## CP5-1 器: Galois 作用と Rep packaging -/

/-- **`Gal(L/k)` の `𝒪[L]` への環作用**（`σ` の付値環保存の実体化）。 -/
instance galMulSemiringAction : MulSemiringAction (L ≃ₐ[k] L) 𝒪[L] :=
  mulSemiringActionOfStable 𝒪[L] (fun σ _ hx ↦ algEquiv_mem_integer σ hx)

/-- 整数環上の Galois 作用を `L` へ coercion すると自己同型の適用に一致する。 -/
@[simp]
theorem coe_galSMul (σ : L ≃ₐ[k] L) (a : 𝒪[L]) : ((σ • a : 𝒪[L]) : L) = σ (a : L) := rfl

/-- 単数への `MulDistribMulAction`（環作用 → 単数群・`Units.mulDistribMulActionRight`）。
mathlib の generic は local instance ゆえ明示装着（field 用 `SMulCommClass` 経路は subring 非可換で
不発＝R2 の実体）。`𝒪[L]ˣ` 専用ゆえ `Lˣ`（`ofAlgebraAutOnUnits`）と diamond なし。 -/
instance galMulDistribMulActionUnits : MulDistribMulAction (L ≃ₐ[k] L) 𝒪[L]ˣ :=
  Units.mulDistribMulActionRight

variable (k L) in
/-- **`galIntegerUnits`**: `Rep ℤ Gal(L/k)`（台加群 `Additive 𝒪[L]ˣ`）。 -/
abbrev galIntegerUnits : Rep ℤ (L ≃ₐ[k] L) := Rep.ofMulDistribMulAction (L ≃ₐ[k] L) 𝒪[L]ˣ

variable (k L) in
/-- **`galUnits`**: `Rep ℤ Gal(L/k)`（台加群 `Additive Lˣ`・mathlib 正準形 `ofAlgebraAutOnUnits`）。 -/
abbrev galUnits : Rep ℤ (L ≃ₐ[k] L) := Rep.ofAlgebraAutOnUnits k L

end CanonicalContext

section GalUnitsGeneral

/-- 整数係数の線形写像を `ULift ℤ` 係数の線形写像として読み替える。
`ULift.module` のスカラー倍は `ULift.down` 経由ゆえ、写像そのものは変わらない。 -/
private def uliftIntLinearMap {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) : M →ₗ[ULift.{u} ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := f.map_smul r.down x

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

/-- **`galUnitsGeneral`**: `galUnits` の任意宇宙版。

Tate コホモロジーは係数環・群・台加群を同一宇宙に強制するので、`Rep ℤ Gal(L/k)` の Tate
コホモロジーは `k`, `L` が `Type 0` のときしか取れない。係数を `ULift ℤ` に取り替えると、
台加群も作用も `galUnits` と同一のまま、任意宇宙の基礎体に対して Tate コホモロジーが使える。 -/
abbrev galUnitsGeneral : Rep (ULift.{u} ℤ) (L ≃ₐ[k] L) :=
  Rep.of (X := Additive Lˣ)
    { toFun := fun σ =>
        uliftIntLinearMap (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) Lˣ σ)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }

variable {k L}

/-- `galUnitsGeneral` の作用は `galUnits` の作用と同じ乗法的 Galois 作用である。 -/
theorem galUnitsGeneral_ρ_apply (σ : L ≃ₐ[k] L) (x : Additive Lˣ) :
    (galUnitsGeneral k L).ρ σ x = Additive.ofMul (σ • x.toMul) := rfl

end GalUnitsGeneral

section Hilbert90

/- 仮定の階段: Hilbert 90 は付値・局所体構造を要しない＝有限拡大のみの最小束。 -/

/-- **Tate 版 Hilbert 90（係数環非依存版）**: 台加法群が `Additive Lˣ` へ Galois 同変に
加法同型な表現は、係数環と宇宙を問わず `Ĥ¹ = 0` を満たす。

Noether の Hilbert 90（`isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`・任意宇宙）から
`H¹` の消滅を直接構成し、正次数の Tate コホモロジーとの比較同型で移送する。mathlib の
`H1ofAutOnUnitsUnique` は `Type 0` 固定なので経由しない。 -/
theorem tate_one_units_isZero_of_addEquiv {R k L : Type u} [CommRing R]
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    (A : Rep R (L ≃ₐ[k] L)) (e : A ≃+ Additive Lˣ)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : A), (e (A.ρ σ x)).toMul = σ • (e x).toMul) :
    Limits.IsZero (tateCohomology A 1) := by
  have hzero : ∀ x : groupCohomology.H1 A, x = 0 := by
    intro x
    induction x using groupCohomology.H1_induction_on with
    | h c =>
      refine (groupCohomology.H1π_eq_zero_iff c).2 ?_
      have hcocycle : groupCohomology.IsMulCocycle₁ (fun g => (e (c g)).toMul) := by
        intro g h
        have hc := (groupCohomology.mem_cocycles₁_iff (A := A) c).1 c.2 g h
        have := congrArg (fun y => (e y).toMul) hc
        simpa only [map_add, toMul_add, he g (c h)] using this
      obtain ⟨β, hβ⟩ :=
        groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hcocycle
      refine ⟨e.symm (Additive.ofMul β), funext fun g => ?_⟩
      apply e.injective
      have hea : e (e.symm (Additive.ofMul β)) = Additive.ofMul β := e.apply_symm_apply _
      have hg := hβ g
      apply Additive.toMul.injective
      rw [groupCohomology.d₀₁_hom_apply, map_sub, toMul_sub, he g, hea, toMul_ofMul]
      exact hg
  have hH1 : Limits.IsZero (groupCohomology A 1) :=
    ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact hH1.of_iso
    ((TateCohomology.isoGroupCohomology (R := R) (G := L ≃ₐ[k] L) 1).app A)

/-- **Tate 版 Hilbert 90（任意宇宙版）**: 任意宇宙の有限拡大 `L/k` で
`Ĥ¹(Aut_k(L), Lˣ) = 0`（`ULift ℤ` 係数）。 -/
theorem tate_one_units_isZeroGeneral {k L : Type u}
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] :
    Limits.IsZero (tateCohomology (galUnitsGeneral k L) 1) :=
  tate_one_units_isZero_of_addEquiv _ (AddEquiv.refl (Additive Lˣ)) (fun _ _ => rfl)

/-- **Tate 版 Hilbert 90**: 有限拡大 `L/k`（特に分岐を許す有限 Galois 拡大）で
`Ĥ¹(Aut_k(L), Lˣ) = 0`。通常群コホモロジーの Hilbert 90 を、正次数の Tate コホモロジー
との比較同型で移送する。 -/
theorem tate_one_units_isZero {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] :
    Limits.IsZero (tateCohomology (galUnits k L) 1) :=
  tate_one_units_isZero_of_addEquiv (galUnits k L) (AddEquiv.refl (Additive Lˣ))
    (fun _ _ => rfl)

end Hilbert90

section UnitsCoercion

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]

/-- `Lˣ` 上の Galois 作用を `L` へ coercion すると自己同型の適用に一致する。 -/
@[simp]
theorem coe_galSMulUnits (σ : L ≃ₐ[k] L) (u : Lˣ) : ((σ • u : Lˣ) : L) = σ (u : L) := rfl
end UnitsCoercion

/-! ## Galois descent for the unit representation -/

section GalUnitsDescent

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L]

/-- **Galois-fixed units are the units of the fixed field**.  An invariant ambient unit is
restricted, together with its inverse, to `IntermediateField.fixedField N`; conversely a unit of
the fixed field is mapped into `Lˣ` and equipped with its defining `N`-invariance. -/
noncomputable def units_fixedPoints_eq_fixedField_units
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal] :
    Multiplicative (Representation.invariants ((galUnits k L).ρ.comp N.subtype)) ≃*
      (IntermediateField.fixedField N)ˣ where
  toFun x :=
    let u : Lˣ := Additive.toMul (show Additive Lˣ from x.toAdd.val)
    { val :=
        ⟨u.val, by
          rw [IntermediateField.mem_fixedField_iff]
          intro f hf
          have hfix := x.toAdd.property ⟨f, hf⟩
          exact congrArg (fun a : Additive Lˣ => (a.toMul : L)) hfix⟩
      inv :=
        ⟨u.inv, by
          rw [IntermediateField.mem_fixedField_iff]
          intro f hf
          have hfix := x.toAdd.property ⟨f, hf⟩
          have hunit := congrArg (fun a : Additive Lˣ => a.toMul) hfix
          exact congrArg Units.val (congrArg Inv.inv hunit)⟩
      val_inv := Subtype.ext u.val_inv
      inv_val := Subtype.ext u.inv_val }
  invFun u :=
    Multiplicative.ofAdd
      ⟨Additive.ofMul (Units.map (IntermediateField.fixedField N).val.toMonoidHom u), by
        intro n
        change Additive.ofMul
            (n.1 • Units.map (IntermediateField.fixedField N).val.toMonoidHom u) = _
        apply Additive.toMul.injective
        apply Units.ext
        exact u.val.property n⟩
  left_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  right_inv u := by
    apply Units.ext
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Units.ext
    apply Subtype.ext
    rfl

/-- **Transport of the quotient action to fixed-field units**.  Under
`IsGalois.normalAutEquivQuotient N`, the quotient action on the `N`-fixed vectors of `galUnits`
agrees with the natural Galois action on the units of `IntermediateField.fixedField N`. -/
noncomputable def galUnits_quotientAction_transport
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal] :
    (galUnits k L).quotientToInvariants N ≅
      Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnits k (IntermediateField.fixedField N)) := by
  let eMul := units_fixedPoints_eq_fixedField_units (k := k) N
  let eAdd : Representation.invariants ((galUnits k L).ρ.comp N.subtype) ≃+
      Additive (IntermediateField.fixedField N)ˣ :=
    { toFun := fun x => Additive.ofMul (eMul (Multiplicative.ofAdd x))
      invFun := fun u => (eMul.symm u.toMul).toAdd
      left_inv := fun x =>
        congrArg Multiplicative.toAdd (eMul.left_inv (Multiplicative.ofAdd x))
      right_inv := fun u => congrArg Additive.ofMul (eMul.right_inv u.toMul)
      map_add' := fun x y => by
        apply (show Function.Injective (fun a :
          Additive (IntermediateField.fixedField N)ˣ => a.toMul) from
            Additive.toMul.injective)
        exact eMul.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
  let eLin : (galUnits k L).quotientToInvariants N ≃ₗ[ℤ]
      Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnits k (IntermediateField.fixedField N)) :=
    eAdd.toIntLinearEquiv
      (modM := (Representation.invariants ((galUnits k L).ρ.comp N.subtype)).module)
      (modM₂ := (galUnits k (IntermediateField.fixedField N)).hV2)
  have eLin_apply (x : Representation.invariants ((galUnits k L).ρ.comp N.subtype)) :
      eLin x = eAdd x := rfl
  have eAdd_apply (x : Representation.invariants ((galUnits k L).ρ.comp N.subtype)) :
      eAdd x = Additive.ofMul (eMul (Multiplicative.ofAdd x)) := rfl
  exact Rep.mkIso <| Representation.Equiv.mk eLin (by
    intro q
    apply LinearMap.ext
    intro x
    induction q using QuotientGroup.induction_on with
    | _ g =>
        let σ := IsGalois.normalAutEquivQuotient N (g : (L ≃ₐ[k] L) ⧸ N)
        have hcore :
            eAdd (((galUnits k L).ρ.toInvariants N) g x) =
              (galUnits k (IntermediateField.fixedField N)).ρ σ (eAdd x) := by
          rw [eAdd_apply, eAdd_apply]
          apply (show Function.Injective (fun a :
            Additive (IntermediateField.fixedField N)ˣ => a.toMul) from
              Additive.toMul.injective)
          apply Units.ext
          apply Subtype.ext
          dsimp [σ]
          rw [IsGalois.normalAutEquivQuotient_apply]
          let u : Lˣ := Additive.toMul (show Additive Lˣ from x.val)
          let v : (IntermediateField.fixedField N)ˣ := eMul (Multiplicative.ofAdd x)
          change ((g • u : Lˣ) : L) =
            ((((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) g) • v :
              (IntermediateField.fixedField N)ˣ) : IntermediateField.fixedField N)
          simp [u, v, eMul, units_fixedPoints_eq_fixedField_units,
            AlgEquiv.restrictNormalHom_apply]
        exact (eLin_apply _).trans <| hcore.trans <|
          congrArg (fun y => (galUnits k (IntermediateField.fixedField N)).ρ σ y)
            (eLin_apply x).symm)

/-- **Quotient-to-invariants representation as fixed-field units**.  This is the fixed-field
identification furnished by `galUnits_quotientAction_transport`, exposed under the parent name used
by the inflation--restriction layer. -/
noncomputable def galUnits_quotientToInvariantsIso_fixedField
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal] :
    (galUnits k L).quotientToInvariants N ≅
      Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnits k (IntermediateField.fixedField N)) :=
  galUnits_quotientAction_transport N

end GalUnitsDescent

section CanonicalContext

variable {k : Type u} {L : Type v}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-! ## ordHom の Gal 不変性（SES の同変性） -/

/-- **`ordHom` は Gal 不変**（trivial rep への同変性の実体）。本丸から即従。 -/
theorem ordHom_algEquiv_smul (σ : L ≃ₐ[k] L) (u : Lˣ) : ordHom L (σ • u) = ordHom L u := by
  apply ordHom_eq_of_valuation_eq
  rw [coe_galSMulUnits]
  exact valuation_algEquiv_apply σ (u : L)

/-! ## 付値 SES: `1 → 𝒪[L]ˣ → Lˣ → ℤ → 0`（加法 Rep 世界） -/

variable (k L) in
/-- **f = valInclHom**: `galIntegerUnits ⟶ galUnits`（包含の Rep hom）。 -/
def valInclHom : galIntegerUnits k L ⟶ galUnits k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galIntegerUnits k L).ρ (galUnits k L).ρ integerUnitsAddHom.toIntLinearMap
    (by
      intro g a
      simp only [integerUnitsAddHom, Rep.ofMulDistribMulAction_ρ_apply_apply]
      rfl)

variable (k L) in
/-- **g = valOrdHom**: `galUnits ⟶ Rep.trivial ℤ G (ULift ℤ)`（`ordHom` の Rep hom・Gal 不変）。 -/
def valOrdHom : galUnits k L ⟶ Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{v} ℤ) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galUnits k L).ρ (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{v} ℤ)).ρ ordAddHom.toIntLinearMap
    (fun g a => congrArg ULift.up
      (congrArg Multiplicative.toAdd (ordHom_algEquiv_smul g (Additive.toMul a))))

variable (k L) in
/-- 付値短完全列 `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0`（の `ShortComplex`）。 -/
def valShortComplex : ShortComplex (Rep ℤ (L ≃ₐ[k] L)) :=
  ShortComplex.mk (valInclHom k L) (valOrdHom k L) (by
    ext a
    change Multiplicative.toAdd (ordHom L (integerUnitsHom L a.toMul)) = (0 : ℤ)
    rw [integerUnits_mem_ker_ord]; simp)

variable (k L) in
/-- SES 中間項の完全性（核判定）を `Additive Lˣ` 上で明示型付けした補助 -/
theorem valShortComplex_exact_hyp :
    ∀ a : Additive Lˣ, valOrdHom k L a = 0 →
      ∃ y : Additive 𝒪[L]ˣ, valInclHom k L y = a := by
  intro a ha
  have h1 : ordHom L (Additive.toMul a) = 1 := by
    have hd : Multiplicative.toAdd (ordHom L (Additive.toMul a)) = 0 := congrArg ULift.down ha
    exact Multiplicative.toAdd.injective (by simpa using hd)
  obtain ⟨w, hw⟩ := (ordHom_eq_one_iff (Additive.toMul a)).mp h1
  exact ⟨Additive.ofMul w, Additive.toMul.injective hw⟩

variable (k L) in
/-- **付値 SES は短完全**: mono（包含単射）・epi（`ordHom` 全射）・middle 完全（核判定）。 -/
theorem valShortComplex_shortExact : (valShortComplex k L).ShortExact where
  exact := rep_shortComplex_exact (valShortComplex k L) (valShortComplex_exact_hyp k L)
  mono_f := by
    rw [Rep.mono_iff_injective]
    have hinj : Function.Injective (integerUnitsHom L) :=
      Units.map_injective (f := (𝒪[L]).subtype.toMonoidHom) Subtype.val_injective
    intro a b hab
    exact Additive.toMul.injective (hinj hab)
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro n
    obtain ⟨u, hu⟩ := ordHom_surjective (L := L) (Multiplicative.ofAdd n.down)
    refine ⟨Additive.ofMul u, ?_⟩
    apply ULift.ext
    change Multiplicative.toAdd (ordHom L u) = n.down
    rw [hu, toAdd_ofAdd]

end CanonicalContext

end LocalFieldBasics

end
