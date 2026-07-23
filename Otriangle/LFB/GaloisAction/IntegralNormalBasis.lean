import Otriangle.LFB.GaloisAction.UnramifiedExtension
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# WP5 整基底（integral normal basis）

有限**不分岐** Galois 局所拡大 `L/k`（`k, L` はともに非アルキメデス局所体・p-進スコープでなくてもよい）
に対し、整数環 `𝒪[L]` が群環 `𝒪[k][Gal(L/k)]` 上 **free**（integral normal basis）であることを構成する。

## 主結果（namespace `LocalFieldBasics.IntegralNormalBasis`）

* `integralNormalBasis`（`h : IsUnramifiedLocalExt k L`）：`Module.Basis Gal(L/k) 𝒪[k] 𝒪[L]`。
  生成元 θ は剰余正規基底 `IsGalois.normalBasis 𝓀[k] 𝓀[L]` の生成元 θ̄ の任意の lift。
  構成：`{σ • θ}` を `𝒪[L] ⧸ 𝓂[k]·𝒪[L]` 上で 1 次独立（剰余正規基底の引き戻し・Nakayama）＋濃度＝
  `finrank 𝒪[k] 𝒪[L]`（`Algebra.IsAlgebraic.finrank_of_isFractionRing`）で `basisOfLinearIndependent…`、
  持ち上げ `IsLocalRing.quotient_span_eq_top_iff_span_eq_top` ＋ `basisOfTopLeSpanOfCardEqFinrank`。
* `intAddRep` / `intAddRepIso`: 整数環加法群の表現と、整基底による左正則表現との同型。

## 実装ノート（residue field diamond）

`IsLocalRing.ResidueField 𝒪[k]` は `𝒪[k] ⧸ 𝓂[k]` の plain `def`（defeq だが instance 非共有）。
mathlib の Nakayama/finrank 補助（`quotient_span_eq_top_iff_span_eq_top`・`finrank_quotient_map`）は
raw quotient `𝒪[k] ⧸ 𝓂[k]` scalar で立つため、本ファイルは剰余体側でも **raw quotient** で統一し
（`residueFactor` の codomain も `𝒪[L] ⧸ 𝓂[L]`）、正規基底の値（`𝓀[L]`-typed）は defeq で受け取る。
`algebraQuotientOfLEComap` の scalar 作用は `Quotient.lift₂ (⟦·•·⟧)`＝`rfl` 可約なので map_smul は defeq で閉じる。
-/

open ValuativeRel CategoryTheory IsLocalRing
open CategoryTheory.Limits
open scoped ValuativeRel Pointwise

noncomputable section

namespace LocalFieldBasics.IntegralNormalBasis

/-! ## 文脈：有限不分岐 Galois 局所拡大 -/

universe u
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [IsGalois k L] [ValuativeExtension k L]

local notation "pS" => Ideal.map (algebraMap 𝒪[k] 𝒪[L]) (maximalIdeal 𝒪[k])

attribute [local instance] Ideal.Quotient.field

/-! ## 剰余への 𝓀[k]=(𝒪[k]⧸𝓂[k])-線形 factor 写像 -/

/-- `Rk`-線形 factor 写像 `𝒪[L]⧸pS → 𝒪[L]⧸𝓂[L]`（= 剰余体 `𝓀[L]`）。
`Rk = 𝒪[k]⧸𝓂[k]` 上の scalar 作用は `algebraQuotientOfLEComap` の `lift₂`＝defeq。 -/
def residueFactor :
    (𝒪[L] ⧸ pS) →ₗ[𝒪[k] ⧸ maximalIdeal 𝒪[k]] (𝒪[L] ⧸ maximalIdeal 𝒪[L]) where
  toFun := Ideal.Quotient.factor (IsLocalRing.map_maximalIdeal_le (algebraMap 𝒪[k] 𝒪[L]))
  map_add' := map_add _
  map_smul' := by
    intro c x
    induction x using Quotient.inductionOn' with | _ y =>
    induction c using Quotient.inductionOn' with | _ d =>
    show Ideal.Quotient.factor _ ((Ideal.Quotient.mk _ d) • (Ideal.Quotient.mk pS y))
      = (Ideal.Quotient.mk _ d) • Ideal.Quotient.factor _ (Ideal.Quotient.mk pS y)
    have e1 : (Ideal.Quotient.mk (maximalIdeal 𝒪[k]) d) • (Ideal.Quotient.mk pS y)
        = Ideal.Quotient.mk pS (d • y) := rfl
    have e2 : (Ideal.Quotient.mk (maximalIdeal 𝒪[k]) d)
          • Ideal.Quotient.factor
              (IsLocalRing.map_maximalIdeal_le (algebraMap 𝒪[k] 𝒪[L])) (Ideal.Quotient.mk pS y)
        = Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (d • y) := by
      rw [Ideal.Quotient.factor_mk]; rfl
    rw [e1, e2, Ideal.Quotient.factor_mk]

/-- `residueFactor` は `𝒪[L]` の剰余類をその標準剰余類へ送る。 -/
theorem residueFactor_mk (x : 𝒪[L]) :
    residueFactor (k := k) (L := L) (Ideal.Quotient.mk pS x)
      = Ideal.Quotient.mk (maximalIdeal 𝒪[L]) x :=
  Ideal.Quotient.factor_mk (IsLocalRing.map_maximalIdeal_le (algebraMap 𝒪[k] 𝒪[L])) x

variable [FiniteDimensional k L]

/-! ## 整基底 `𝒪[L] ≅ 𝒪[k][Gal]`（free） -/

/-- 整基底の生成元 θ：剰余正規基底 `IsGalois.normalBasis 𝓀[k] 𝓀[L]` の生成元 θ̄ の任意の lift。 -/
def normalBasisGen : 𝒪[L] :=
  Classical.choose <| Ideal.Quotient.mk_surjective (I := maximalIdeal 𝒪[L])
    ((IsGalois.normalBasis 𝓀[k] 𝓀[L]) 1)

/-- 選択した `normalBasisGen` の剰余は剰余拡大の normal basis generator である。 -/
theorem residue_normalBasisGen :
    Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (normalBasisGen (k := k) (L := L))
      = (IsGalois.normalBasis 𝓀[k] 𝓀[L]) 1 :=
  Classical.choose_spec <| Ideal.Quotient.mk_surjective (I := maximalIdeal 𝒪[L])
    ((IsGalois.normalBasis 𝓀[k] 𝓀[L]) 1)

/-- 整基底の候補 family `σ ↦ σ • θ`。 -/
def normalBasisFun (σ : L ≃ₐ[k] L) : 𝒪[L] := σ • normalBasisGen (k := k) (L := L)

/-- `residueFactor (mk_pS (σ • θ)) = normalBasis (residueGalHom σ)`（引き戻し先が剰余正規基底）。 -/
theorem residueFactor_normalBasisFun (σ : L ≃ₐ[k] L) :
    residueFactor (k := k) (L := L)
        (Ideal.Quotient.mk pS (normalBasisFun (k := k) (L := L) σ))
      = (IsGalois.normalBasis 𝓀[k] 𝓀[L]) (residueGalHom k L σ) := by
  rw [normalBasisFun, residueFactor_mk]
  rw [show Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (σ • normalBasisGen (k := k) (L := L))
      = residueGalHom k L σ (Ideal.Quotient.mk (maximalIdeal 𝒪[L]) (normalBasisGen (k := k) (L := L)))
        from rfl, residue_normalBasisGen]
  exact (IsGalois.normalBasis_apply (residueGalHom k L σ)).symm

variable (k L)

/-- **整基底** `Module.Basis Gal(L/k) 𝒪[k] 𝒪[L]`（integral normal basis・不分岐）。 -/
def integralNormalBasis (h : IsUnramifiedLocalExt k L) :
    Module.Basis (L ≃ₐ[k] L) 𝒪[k] 𝒪[L] := by
  classical
  refine basisOfTopLeSpanOfCardEqFinrank (normalBasisFun (k := k) (L := L)) ?_ ?_
  · -- span = ⊤：Nakayama を剰余で通す
    rw [top_le_iff,
      ← IsLocalRing.quotient_span_eq_top_iff_span_eq_top (R := 𝒪[k]) (S := 𝒪[L])
        (Set.range (normalBasisFun (k := k) (L := L)))]
    set v : (L ≃ₐ[k] L) → (𝒪[L] ⧸ pS) :=
      fun σ => Ideal.Quotient.mk pS (normalBasisFun (k := k) (L := L) σ) with hv
    have himg : (Ideal.Quotient.mk pS) '' Set.range (normalBasisFun (k := k) (L := L))
        = Set.range v := by rw [← Set.range_comp]; rfl
    rw [himg]
    have hli : LinearIndependent (𝒪[k] ⧸ maximalIdeal 𝒪[k]) v := by
      apply LinearIndependent.of_comp (residueFactor (k := k) (L := L))
      have hfv : (residueFactor (k := k) (L := L)) ∘ v =
          fun σ => (IsGalois.normalBasis 𝓀[k] 𝓀[L]) (residueGalHom k L σ) :=
        funext (residueFactor_normalBasisFun (k := k) (L := L))
      rw [hfv]
      exact ((IsGalois.normalBasis 𝓀[k] 𝓀[L]).linearIndependent).comp _
        (residueGalHom_injective_of_unramified h)
    have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank (𝒪[k] ⧸ maximalIdeal 𝒪[k]) (𝒪[L] ⧸ pS) := by
      rw [IsLocalRing.finrank_quotient_map (R := 𝒪[k]) (S := 𝒪[L]),
        ← Algebra.IsAlgebraic.finrank_of_isFractionRing 𝒪[k] k 𝒪[L] L,
        ← IsGalois.card_aut_eq_finrank k L, Nat.card_eq_fintype_card]
    have hspan := (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hspan
  · -- card = finrank 𝒪[k] 𝒪[L]
    rw [← Algebra.IsAlgebraic.finrank_of_isFractionRing 𝒪[k] k 𝒪[L] L,
      ← IsGalois.card_aut_eq_finrank k L, Nat.card_eq_fintype_card]

/-- integral normal basis は各 Galois 元を `normalBasisGen` の共役へ送る。 -/
theorem integralNormalBasis_apply (h : IsUnramifiedLocalExt k L) (σ : L ≃ₐ[k] L) :
    integralNormalBasis k L h σ = σ • normalBasisGen (k := k) (L := L) := by
  classical
  rw [integralNormalBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  rfl

/-! ## 加法群 `𝒪[L]⁺` の `Rep 𝒪[k] Gal` 化 -/

open Rep Additive

/-- 整数環の加法群を `Gal(L/k)`-表現として（`𝒪[k]` 上・`σ • a = σ a`）。 -/
abbrev intAddRep : Rep 𝒪[k] (L ≃ₐ[k] L) :=
  Rep.ofDistribMulAction 𝒪[k] (L ≃ₐ[k] L) 𝒪[L]

variable {k L}

/-- **整基底による Rep 同変同型** `leftRegular ≅ intAddRep`。 -/
def intAddRepEquiv (h : IsUnramifiedLocalExt k L) :
    Representation.Equiv (Representation.leftRegular 𝒪[k] (L ≃ₐ[k] L)) (intAddRep k L).ρ :=
  Representation.Equiv.mk
    ((MonoidAlgebra.basis (L ≃ₐ[k] L) 𝒪[k]).equiv (integralNormalBasis k L h)
      (Equiv.refl _)) <| by
    intro τ
    refine (MonoidAlgebra.basis (L ≃ₐ[k] L) 𝒪[k]).ext fun σ => ?_
    have hstep : (Representation.leftRegular 𝒪[k] (L ≃ₐ[k] L)) τ
        (MonoidAlgebra.basis (L ≃ₐ[k] L) 𝒪[k] σ)
        = MonoidAlgebra.basis (L ≃ₐ[k] L) 𝒪[k] (τ • σ) := by
      rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single, MonoidAlgebra.basis_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hstep]
    simp only [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
    show integralNormalBasis k L h (τ • σ)
      = (intAddRep k L).ρ τ (integralNormalBasis k L h σ)
    rw [integralNormalBasis_apply k L h (τ • σ), integralNormalBasis_apply k L h σ,
      Rep.ofDistribMulAction_ρ_apply_apply]
    exact mul_smul τ σ (normalBasisGen (k := k) (L := L))

/-- Rep 同型 `leftRegular ≅ intAddRep`。 -/
def intAddRepIso (h : IsUnramifiedLocalExt k L) :
    Rep.leftRegular 𝒪[k] (L ≃ₐ[k] L) ≅ intAddRep k L :=
  Rep.mkIso (intAddRepEquiv h)

end LocalFieldBasics.IntegralNormalBasis

end
