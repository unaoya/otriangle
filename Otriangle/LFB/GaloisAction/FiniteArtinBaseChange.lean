import Otriangle.LFB.GaloisAction.FiniteAbelianBaseChange
import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.Extension.CompositumLocalPackage
import Otriangle.LFB.GaloisAction.FundamentalClassRestriction
import Otriangle.LFB.GaloisAction.FiniteArtinCrossBase
import Otriangle.LFB.GaloisAction.FiniteArtinCone

/-!
# Cross-base norm compatibility of finite Artin maps — endpoints

Step 1 of the N0 programme (see `mailbox/refactor/v3-f2-n0-design.md`): the cross-base
norm quotient map `Lˣ/N_{EL/L} →* kˣ/N_{E/k}` induced by `N_{L/k}`.  Well-definedness
follows from the two norm towers `N_{L/k} ∘ N_{EL/L} = N_{EL/k} = N_{E/k} ∘ N_{EL/E}`,
the second along the transported inclusion `layerInclusionHom`.  Compare Serre,
*Local Fields*, XIII §3.

## Main results

* `LocalFieldBasics.fieldNormUnits_baseChange_mem_range`: the norm-tower factorisation.
* `LocalFieldBasics.normBaseChangeQuotient`: the induced quotient homomorphism.
* `LocalFieldBasics.fundamentalClassGeneral_layerBaseChange_restrict`: step 2 core — the
  cross-base restriction of the transported-layer fundamental class is the relative-degree
  multiple of the base-changed-layer fundamental class.
* `LocalFieldBasics.finiteArtin_baseNorm_restrict`: the N0 capstone — restriction after the
  base-changed finite Artin map agrees with the finite Artin map after the field norm.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

open IntermediateField

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))


/-- Norms out of the base-changed carrier factor through the layer: the `k`-norm of an
`N_{EL/L}`-norm lies in the range of `N_{E/k}`. -/
theorem fieldNormUnits_baseChange_mem_range
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (y : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)ˣ) :
    fieldNormUnits (k := k) (L := L)
        (fieldNormUnits (k := L)
          (L := (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) y) ∈
      (fieldNormUnits (k := k) (L := E.1.1)).range := by
  -- E acts on EL through the transported inclusion
  letI : Algebra E.1.1 (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
    ((layerInclusionHom (k := k) (L := L) ι E) :
      E.1.1 →ₐ[k] (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)).toAlgebra
  haveI : IsScalarTower k E.1.1
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      ((layerInclusionHom (k := k) (L := L) ι E).commutes x).symm
  refine ⟨Units.map (Algebra.norm E.1.1) y, ?_⟩
  apply Units.ext
  show (Algebra.norm k) ((Algebra.norm E.1.1)
      ((y : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)ˣ) :
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))) =
    (Algebra.norm k) ((Algebra.norm L)
      ((y : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)ˣ) :
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)))
  rw [Algebra.norm_norm, Algebra.norm_norm]

/-- **N0 step 1 — the cross-base norm quotient map** `Lˣ/N_{EL/L} →* kˣ/N_{E/k}`,
induced by `N_{L/k}`. -/
noncomputable def normBaseChangeQuotient
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    Lˣ ⧸ (fieldNormUnits (k := L)
        (L := (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))).range →*
      kˣ ⧸ (fieldNormUnits (k := k) (L := E.1.1)).range :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' _).comp (fieldNormUnits (k := k) (L := L)))
    (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact fieldNormUnits_baseChange_mem_range (k := k) (L := L) (E := E) ι y)

/-- Coset-level formula for the norm-induced base-change quotient map. -/
@[simp]
theorem normBaseChangeQuotient_mk
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) (x : Lˣ) :
    normBaseChangeQuotient (k := k) (L := L) (E := E) ι
        (QuotientGroup.mk' _ x) =
      QuotientGroup.mk' _ (fieldNormUnits (k := k) (L := L) x) :=
  rfl


section CompositumIdentification

variable (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
variable (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))


/-- The layer is `k`-isomorphic to its transported image. -/
noncomputable def layerBaseChangeImageEquiv :
    E.1.1 ≃ₐ[k] (layerBaseChangeImage (k := k) (L := L) ι E) :=
  IntermediateField.equivMap E.1.1
    (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L)

instance layerBaseChangeImage_normal :
    Normal k (layerBaseChangeImage (k := k) (L := L) ι E) :=
  Normal.of_algEquiv (layerBaseChangeImageEquiv (k := k) (L := L) ι E)

instance layerBaseChangeImage_finiteDimensional :
    FiniteDimensional k (layerBaseChangeImage (k := k) (L := L) ι E) :=
  LinearEquiv.finiteDimensional
    (layerBaseChangeImageEquiv (k := k) (L := L) ι E).toLinearEquiv

instance layerBaseChangeImage_isGalois :
    IsGalois k (layerBaseChangeImage (k := k) (L := L) ι E) :=
  (AlgEquiv.transfer_galois
    (layerBaseChangeImageEquiv (k := k) (L := L) ι E)).mp inferInstance

/-- The transported image sits below the carrier in the `k`-lattice. -/
theorem layerBaseChangeImage_le_restrictScalars :
    layerBaseChangeImage (k := k) (L := L) ι E ≤
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).restrictScalars k :=
  fun _ hx => layerBaseChangeImage_le_carrier (k := k) (L := L) ι E hx

noncomputable instance layerBaseChangeImage_algebra :
    Algebra (layerBaseChangeImage (k := k) (L := L) ι E)
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
  (IntermediateField.inclusion
    (layerBaseChangeImage_le_restrictScalars (k := k) (L := L) ι E)).toAlgebra

instance layerBaseChangeImage_tower :
    IsScalarTower k (layerBaseChangeImage (k := k) (L := L) ι E)
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    ((IntermediateField.inclusion
      (layerBaseChangeImage_le_restrictScalars (k := k) (L := L) ι E)).commutes x).symm

/-- Ambient compatibility of the compositum restriction. -/
theorem compositumRestrictionHom_val (τ :
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))
    (u : (layerBaseChangeImage (k := k) (L := L) ι E)) :
    algebraMap (layerBaseChangeImage (k := k) (L := L) ι E)
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
        ((compositumRestrictionHom (k := k) (L := L)
          (U := (layerBaseChangeImage (k := k) (L := L) ι E))
          (M := (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) τ) u) =
      τ (algebraMap _ _ u) :=
  (MulSemiringAction.toAlgEquiv k
    (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) τ).restrictNormal_commutes
    (layerBaseChangeImage (k := k) (L := L) ι E) u

/-- **N0 step 2(a) — compositum identification of the restriction homomorphism.** -/
theorem finiteAbelianLayerRestrictionHom_eq_compositum (τ :
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) :
    finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E τ =
      (AlgEquiv.autCongr (layerBaseChangeImageEquiv (k := k) (L := L) ι E).symm)
        (compositumRestrictionHom (k := k) (L := L)
          (U := (layerBaseChangeImage (k := k) (L := L) ι E))
          (M := (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) τ) := by
  have hval : ∀ u : (layerBaseChangeImage (k := k) (L := L) ι E),
      E.1.1.val ((layerBaseChangeImageEquiv (k := k) (L := L) ι E).symm u) =
        ι ((layerBaseChangeImage (k := k) (L := L) ι E).val u) := by
    intro u
    have h := congrArg (fun w => (ι ((layerBaseChangeImage (k := k) (L := L)
        ι E).val w)))
      ((layerBaseChangeImageEquiv (k := k) (L := L) ι E).apply_symm_apply u)
    calc E.1.1.val ((layerBaseChangeImageEquiv (k := k) (L := L) ι E).symm u)
        = ι (ι.symm (E.1.1.val
            ((layerBaseChangeImageEquiv (k := k) (L := L) ι E).symm u))) :=
          (ι.apply_symm_apply _).symm
      _ = ι ((layerBaseChangeImage (k := k) (L := L) ι E).val
            ((layerBaseChangeImageEquiv (k := k) (L := L) ι E)
              ((layerBaseChangeImageEquiv (k := k) (L := L) ι E).symm u))) := rfl
      _ = ι ((layerBaseChangeImage (k := k) (L := L) ι E).val u) := h
  ext x
  show ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
      (τ ⟨ι.symm (E.1.1.val x), symm_mem_carrier (k := k) (L := L) ι E x.2⟩)) = _
  have harg : (⟨ι.symm (E.1.1.val x),
      symm_mem_carrier (k := k) (L := L) ι E x.2⟩ :
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) =
      algebraMap (layerBaseChangeImage (k := k) (L := L) ι E) _
        ((layerBaseChangeImageEquiv (k := k) (L := L) ι E) x) := Subtype.ext rfl
  rw [harg]
  have hc := congrArg
    ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val)
    (compositumRestrictionHom_val (k := k) (L := L) ι E τ
      ((layerBaseChangeImageEquiv (k := k) (L := L) ι E) x))
  rw [← hc]
  exact (hval ((compositumRestrictionHom (k := k) (L := L)
    (U := _) (M := _) τ) ((layerBaseChangeImageEquiv (k := k) (L := L) ι E) x))).symm


end CompositumIdentification


section LayerRestriction

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]

/-- **N0 手順 2 核心 — 基本類の層 base-change 制限**: 輸送層 `E₀` の基本類の cross-base
制限は、base-change 層 `EL` の基本類の相対次数 `[EL:E₀]` 倍。 -/
theorem fundamentalClassGeneral_layerBaseChange_restrict
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    let E₀ : Type := ↥(layerBaseChangeImage (k := k) (L := L) ι E)
    let W : Type := ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
    letI : CharZero k :=
      charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    let P₀ := finiteExtensionLocalPackage k E₀
    let PW := finiteExtensionLocalPackage L W
    letI : ValuativeRel E₀ := P₀.valuativeRelE
    letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
    letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
    letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
    letI : ValuativeRel W := PW.valuativeRelE
    letI : TopologicalSpace W := PW.topologicalSpaceE
    letI : IsNonarchimedeanLocalField W := PW.localFieldE
    letI : ValuativeExtension L W := PW.valuativeExtensionKE
    letI : IsGalois L W :=
      ((finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2).toIsGalois
    letI : ValuativeExtension k W :=
      valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
    letI : FiniteDimensional k W := FiniteDimensional.trans k L W
    letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
    letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
    letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
    letI : ValuativeExtension ℚ_[p] E₀ :=
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
    letI : ValuativeExtension ℚ_[p] W :=
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
    compositumTateRes (k := k) (L := L) (U := E₀) (W := W)
        (fundamentalClassGeneral (k := k) (L := E₀) p) =
      (Module.finrank E₀ W : ℤ) •
        fundamentalClassGeneral (k := L) (L := W) p := by
  intro E₀ W
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  intro P₀ PW
  letI : ValuativeRel E₀ := P₀.valuativeRelE
  letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
  letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : IsGalois L W :=
    ((finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2).toIsGalois
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
  letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
  letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
  letI : ValuativeExtension ℚ_[p] E₀ :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
  letI : ValuativeExtension ℚ_[p] W :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
  exact fundamentalClassGeneral_compositumTateRes_crossBase
    (k := k) (L := L) (U := E₀) (W := W) p

end LayerRestriction

section BaseNormRestrict

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]

/-- **N0 — cross-base の有限 Artin ノルム両立性（blueprint 形）**: 有限アーベル層 `E/k` の
base change `EL/L` について、制限準同型と有限 Artin 写像の合成はノルムと有限 Artin 写像の
合成に一致する。 -/
theorem finiteArtin_baseNorm_restrict
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteAbelianLayerRestriction (k := k) (L := L) ι E).comp
        (finiteLayerArtinHom (k := L) p
          (finiteAbelianLayerBaseChange (k := k) (L := L) ι E)) =
      (finiteLayerArtinHom (k := k) p E).comp
        (fieldNormUnits (k := k) (L := L)) := by
  classical
  -- E 側の層 instance（finiteLayerArtinHom の letI パックと同一）
  let PE := finiteExtensionLocalPackage k ↥E.1
  letI : ValuativeRel ↥E.1 := PE.valuativeRelE
  letI : TopologicalSpace ↥E.1 := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField ↥E.1 := PE.localFieldE
  letI : ValuativeExtension k ↥E.1 := PE.valuativeExtensionKE
  letI : IsAbelianGalois k ↥E.1 := E.2
  letI : FiniteDimensional ℚ_[p] ↥E.1 := FiniteDimensional.trans ℚ_[p] k ↥E.1
  letI : ValuativeExtension ℚ_[p] ↥E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := ↥E.1)
  -- EL 側の層 instance
  let W : Type := ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
  let PW := finiteExtensionLocalPackage L W
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : IsAbelianGalois L W :=
    (finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
  letI : ValuativeExtension ℚ_[p] W :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
  -- 輸送層 E₀ の instance
  let E₀ : Type := ↥(layerBaseChangeImage (k := k) (L := L) ι E)
  let e₀ := layerBaseChangeImageEquiv (k := k) (L := L) ι E
  let P₀ := finiteExtensionLocalPackage k E₀
  letI : ValuativeRel E₀ := P₀.valuativeRelE
  letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
  letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
  letI : IsMulCommutative (E₀ ≃ₐ[k] E₀) := by
    constructor
    constructor
    intro a b
    apply (AlgEquiv.autCongr e₀).symm.injective
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  letI : IsAbelianGalois k E₀ := {}
  letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
  letI : ValuativeExtension ℚ_[p] E₀ :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
  letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
  -- (k,k)-適用のための instance
  letI : ValuativeExtension k k := by
    constructor
    intro a b
    rfl
  letI : Algebra ↥E.1 E₀ := e₀.toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower k ↥E.1 E₀ := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E₀ x = e₀ (algebraMap k ↥E.1 x)
    exact (e₀.commutes x).symm
  letI : FiniteDimensional ↥E.1 E₀ :=
    FiniteDimensional.right k ↥E.1 E₀
  -- 2 回の cross 適用
  apply MonoidHom.ext
  intro x
  have h₁ := DFunLike.congr_fun
    (finiteArtin_cross_restrict (K := k) (L := L) (U := E₀) (W := W) p) x
  have h₂ := DFunLike.congr_fun
    (finiteArtin_cross_restrict (K := k) (L := k) (U := ↥E.1) (W := E₀) p)
    (fieldNormUnits (k := k) (L := L) x)
  simp only [MonoidHom.comp_apply] at h₁ h₂
  have hid : fieldNormUnits (k := k) (L := k)
      (fieldNormUnits (k := k) (L := L) x) =
      fieldNormUnits (k := k) (L := L) x := by
    apply Units.ext
    show Algebra.norm k ((fieldNormUnits (k := k) (L := L) x : kˣ) : k) = _
    rw [Algebra.norm_self]
    rfl
  rw [hid] at h₂
  -- 目標を抽象 Art 語彙に変換
  show finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E
      (finiteArtinHom (K := L) (E := W) p x) =
    finiteArtinHom (K := k) (E := ↥E.1) p
      (fieldNormUnits (k := k) (L := L) x)
  -- 手順 2(a) で compositum 語彙へ
  rw [finiteAbelianLayerRestrictionHom_eq_compositum (k := k) (L := L) ι E]
  rw [h₁]
  -- 上位同型の橋: autCongr e₀.symm = compositumRestrictionHom (k,k,E,E₀)
  have hbridge : ∀ σ : E₀ ≃ₐ[k] E₀,
      (AlgEquiv.autCongr e₀.symm) σ =
        compositumRestrictionHom (k := k) (L := k) (U := ↥E.1) (M := E₀) σ := by
    intro σ
    apply AlgEquiv.ext
    intro z
    apply e₀.injective
    have hcomm := compositumRestrictionHom_commutes
      (k := k) (L := k) (U := ↥E.1) (W := E₀) σ z
    calc
      e₀ ((AlgEquiv.autCongr e₀.symm) σ z) =
          e₀ (e₀.symm (σ (e₀ z))) := rfl
      _ = σ (e₀ z) := e₀.apply_symm_apply _
      _ = σ (algebraMap ↥E.1 E₀ z) := rfl
      _ = algebraMap ↥E.1 E₀
          (compositumRestrictionHom (k := k) (L := k)
            (U := ↥E.1) (M := E₀) σ z) := hcomm.symm
      _ = e₀ (compositumRestrictionHom (k := k) (L := k)
          (U := ↥E.1) (M := E₀) σ z) := rfl
  rw [hbridge]
  exact h₂

end BaseNormRestrict

/-! ## Base-change compatibility over an arbitrary integer coefficient ring

The two statements above pin the base field to `Type 0` through `tateCohomology`.  The companions
below carry the same compatibility over an arbitrary `IsIntegerCoeffRing`, and hence for a base
field in any universe.  The p-adic packaging is retained, so separability of `L/k` still comes
free from characteristic zero.
-/

section LayerRestrictionOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]

/-- **N0 手順 2 核心（任意の整数係数環上）**: 輸送層 `E₀` の基本類の cross-base 制限は、
base-change 層 `EL` の基本類の相対次数 `[EL:E₀]` 倍。これは
`fundamentalClassGeneral_layerBaseChange_restrict` の任意宇宙版。 -/
theorem fundamentalClassGeneralOfCoeff_layerBaseChange_restrict
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    let E₀ : Type u := ↥(layerBaseChangeImage (k := k) (L := L) ι E)
    let W : Type u := ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
    letI : CharZero k :=
      charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    let P₀ := finiteExtensionLocalPackage k E₀
    let PW := finiteExtensionLocalPackage L W
    letI : ValuativeRel E₀ := P₀.valuativeRelE
    letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
    letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
    letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
    letI : ValuativeRel W := PW.valuativeRelE
    letI : TopologicalSpace W := PW.topologicalSpaceE
    letI : IsNonarchimedeanLocalField W := PW.localFieldE
    letI : ValuativeExtension L W := PW.valuativeExtensionKE
    letI : IsGalois L W :=
      ((finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2).toIsGalois
    letI : ValuativeExtension k W :=
      valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
    letI : FiniteDimensional k W := FiniteDimensional.trans k L W
    letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
    letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
    letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
    letI : ValuativeExtension ℚ_[p] E₀ :=
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
    letI : ValuativeExtension ℚ_[p] W :=
      valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
    compositumTateResOfCoeff R (k := k) (L := L) (U := E₀) (W := W)
        (fundamentalClassGeneralOfCoeff_of_localField R k E₀) =
      (Module.finrank E₀ W : ℤ) •
        fundamentalClassGeneralOfCoeff_of_localField R L W := by
  intro E₀ W
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  intro P₀ PW
  letI : ValuativeRel E₀ := P₀.valuativeRelE
  letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
  letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : IsGalois L W :=
    ((finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2).toIsGalois
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
  letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
  letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
  letI : ValuativeExtension ℚ_[p] E₀ :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
  letI : ValuativeExtension ℚ_[p] W :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
  exact fundamentalClassGeneralOfCoeff_compositumTateRes_crossBase R
    (k := k) (L := L) (U := E₀) (W := W)

end LayerRestrictionOfCoeff

section BaseNormRestrictOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]

/-- **N0（任意の整数係数環上）**: 有限アーベル層 `E/k` の base change `EL/L` について、
制限準同型と有限 Artin 写像の合成はノルムと有限 Artin 写像の合成に一致する。これは
`finiteArtin_baseNorm_restrict` の任意宇宙版。 -/
theorem finiteArtinOfCoeff_baseNorm_restrict
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteAbelianLayerRestriction (k := k) (L := L) ι E).comp
        (finiteLayerArtinHomOfCoeff R (k := L) p
          (finiteAbelianLayerBaseChange (k := k) (L := L) ι E)) =
      (finiteLayerArtinHomOfCoeff R (k := k) p E).comp
        (fieldNormUnits (k := k) (L := L)) := by
  classical
  let PE := finiteExtensionLocalPackage k ↥E.1
  letI : ValuativeRel ↥E.1 := PE.valuativeRelE
  letI : TopologicalSpace ↥E.1 := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField ↥E.1 := PE.localFieldE
  letI : ValuativeExtension k ↥E.1 := PE.valuativeExtensionKE
  letI : IsAbelianGalois k ↥E.1 := E.2
  letI : FiniteDimensional ℚ_[p] ↥E.1 := FiniteDimensional.trans ℚ_[p] k ↥E.1
  letI : ValuativeExtension ℚ_[p] ↥E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := ↥E.1)
  let W : Type u := ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
  let PW := finiteExtensionLocalPackage L W
  letI : ValuativeRel W := PW.valuativeRelE
  letI : TopologicalSpace W := PW.topologicalSpaceE
  letI : IsNonarchimedeanLocalField W := PW.localFieldE
  letI : ValuativeExtension L W := PW.valuativeExtensionKE
  letI : IsAbelianGalois L W :=
    (finiteAbelianLayerBaseChange (k := k) (L := L) ι E).2
  letI : ValuativeExtension k W :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := W)
  letI : FiniteDimensional k W := FiniteDimensional.trans k L W
  letI : FiniteDimensional ℚ_[p] W := FiniteDimensional.trans ℚ_[p] L W
  letI : ValuativeExtension ℚ_[p] W :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := W)
  let E₀ : Type u := ↥(layerBaseChangeImage (k := k) (L := L) ι E)
  let e₀ := layerBaseChangeImageEquiv (k := k) (L := L) ι E
  let P₀ := finiteExtensionLocalPackage k E₀
  letI : ValuativeRel E₀ := P₀.valuativeRelE
  letI : TopologicalSpace E₀ := P₀.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E₀ := P₀.localFieldE
  letI : ValuativeExtension k E₀ := P₀.valuativeExtensionKE
  letI : IsMulCommutative (E₀ ≃ₐ[k] E₀) := by
    constructor
    constructor
    intro a b
    apply (AlgEquiv.autCongr e₀).symm.injective
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  letI : IsAbelianGalois k E₀ := {}
  letI : FiniteDimensional ℚ_[p] E₀ := FiniteDimensional.trans ℚ_[p] k E₀
  letI : ValuativeExtension ℚ_[p] E₀ :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E₀)
  letI : FiniteDimensional E₀ W := FiniteDimensional.right k E₀ W
  letI : ValuativeExtension k k := by
    constructor
    intro a b
    rfl
  letI : Algebra ↥E.1 E₀ := e₀.toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower k ↥E.1 E₀ := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E₀ x = e₀ (algebraMap k ↥E.1 x)
    exact (e₀.commutes x).symm
  letI : FiniteDimensional ↥E.1 E₀ :=
    FiniteDimensional.right k ↥E.1 E₀
  apply MonoidHom.ext
  intro x
  have h₁ := DFunLike.congr_fun
    (finiteArtinOfCoeff_cross_restrict R (K := k) (L := L) (U := E₀) (W := W) p) x
  have h₂ := DFunLike.congr_fun
    (finiteArtinOfCoeff_cross_restrict R (K := k) (L := k) (U := ↥E.1) (W := E₀) p)
    (fieldNormUnits (k := k) (L := L) x)
  simp only [MonoidHom.comp_apply] at h₁ h₂
  have hid : fieldNormUnits (k := k) (L := k)
      (fieldNormUnits (k := k) (L := L) x) =
      fieldNormUnits (k := k) (L := L) x := by
    apply Units.ext
    change Algebra.norm k ((fieldNormUnits (k := k) (L := L) x : kˣ) : k) = _
    rw [Algebra.norm_self]
    rfl
  rw [hid] at h₂
  change finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E
      (finiteArtinHomOfCoeff R (K := L) (E := W) p x) =
    finiteArtinHomOfCoeff R (K := k) (E := ↥E.1) p
      (fieldNormUnits (k := k) (L := L) x)
  rw [finiteAbelianLayerRestrictionHom_eq_compositum (k := k) (L := L) ι E]
  rw [h₁]
  have hbridge : ∀ σ : E₀ ≃ₐ[k] E₀,
      (AlgEquiv.autCongr e₀.symm) σ =
        compositumRestrictionHom (k := k) (L := k) (U := ↥E.1) (M := E₀) σ := by
    intro σ
    apply AlgEquiv.ext
    intro z
    apply e₀.injective
    have hcomm := compositumRestrictionHom_commutes
      (k := k) (L := k) (U := ↥E.1) (W := E₀) σ z
    calc
      e₀ ((AlgEquiv.autCongr e₀.symm) σ z) =
          e₀ (e₀.symm (σ (e₀ z))) := rfl
      _ = σ (e₀ z) := e₀.apply_symm_apply _
      _ = σ (algebraMap ↥E.1 E₀ z) := rfl
      _ = algebraMap ↥E.1 E₀
          (compositumRestrictionHom (k := k) (L := k)
            (U := ↥E.1) (M := E₀) σ z) := hcomm.symm
      _ = e₀ (compositumRestrictionHom (k := k) (L := k)
          (U := ↥E.1) (M := E₀) σ z) := rfl
  rw [hbridge]
  exact h₂

end BaseNormRestrictOfCoeff

end LocalFieldBasics
