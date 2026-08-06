import Otriangle.LFB.GaloisAction.FundamentalClassNakayamaCorestriction
import Otriangle.LFB.GaloisAction.FundamentalClassNakayamaNaturality
import Otriangle.LFB.GaloisAction.FiniteArtinNaturalityEndpoints
import Mathlib.FieldTheory.Normal.Closure

/-!
# Cross-base Nakayama square

The cross-base restriction-side Nakayama square: for Galois legs `U/K` and `W/L` with
`K ⊆ L ⊆ W` and `K ⊆ U ⊆ W`, pushing degree-minus-two Tate classes forward along the
restriction homomorphism `Gal(W/L) →* Gal(U/K)` and applying the Nakayama map of `u_{U/K}`
agrees with the Nakayama map of `u_{W/L}` followed by the norm-induced cross-base
corestriction on degree-zero Tate cohomology.  No compositum hypothesis is required.

The proof glues five squares on the normal-closure roof `R` of `W/K`: the roof restriction
square, two same-base tower naturality squares, the group-theoretic compatibility of the two
restriction paths, and the norm-quotient compatibility of the degree-zero endpoints; the
gluing is along the surjectivity of the degree-minus-two pushforward of `Gal(R/L) ↠ Gal(W/L)`.

## Main results

* `LocalFieldBasics.tateMinusTwoTrivialMap_comp` / `_surjective`: functoriality and
  surjectivity of the degree-minus-two endpoint.
* `LocalFieldBasics.crossNormQuotientCores` / `tateZeroUnitsCrossCores`: the cross-base
  degree-zero endpoint in norm-quotient coordinates.
* `LocalFieldBasics.fundamentalClassGeneral_nakayamaMap_crossCores`: the cross-base
  Nakayama square.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Ĥ⁻² 端点の関手性 -/

section MinusTwo

variable {G G' G'' : Type} [Group G] [Group G'] [Group G'']
  [Fintype G] [Fintype G'] [Fintype G'']

/-- Ĥ⁻² 端点写像は合成と両立する。 -/
theorem tateMinusTwoTrivialMap_comp (f : G →* G') (g : G' →* G'') :
    tateMinusTwoTrivialMap (g.comp f) =
      tateMinusTwoTrivialMap f ≫ tateMinusTwoTrivialMap g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply tateMinusTwoTrivialIsoAbelianization.injective
  rw [tateMinusTwoTrivialIsoAbelianization_map]
  change _ = tateMinusTwoTrivialIsoAbelianization
    (tateMinusTwoTrivialMap g (tateMinusTwoTrivialMap f x))
  rw [tateMinusTwoTrivialIsoAbelianization_map,
    tateMinusTwoTrivialIsoAbelianization_map]
  show (Abelianization.map (g.comp f)).toAdditive
      (tateMinusTwoTrivialIsoAbelianization x) = _
  rw [← Abelianization.map_comp]
  rfl

/-- 全射準同型の Ĥ⁻² 端点写像は全射。 -/
theorem tateMinusTwoTrivialMap_surjective {f : G →* G'}
    (hf : Function.Surjective f) :
    Function.Surjective (tateMinusTwoTrivialMap f) := by
  intro y
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective
    ((tateMinusTwoTrivialIsoAbelianization y).toMul)
  obtain ⟨g, rfl⟩ := hf h
  refine ⟨tateMinusTwoTrivialIsoAbelianization.symm
    (Additive.ofMul (Abelianization.of g)), ?_⟩
  apply tateMinusTwoTrivialIsoAbelianization.injective
  rw [tateMinusTwoTrivialIsoAbelianization_map, AddEquiv.apply_symm_apply]
  show (Abelianization.map f).toAdditive
      (Additive.ofMul (Abelianization.of g)) = _
  have hmap : (Abelianization.map f) (Abelianization.of g) =
      Abelianization.of (f g) := Abelianization.map_of f g
  calc
    (Abelianization.map f).toAdditive (Additive.ofMul (Abelianization.of g)) =
        Additive.ofMul (Abelianization.of (f g)) := congrArg Additive.ofMul hmap
    _ = Additive.ofMul ((tateMinusTwoTrivialIsoAbelianization y).toMul) :=
      congrArg Additive.ofMul hh
    _ = tateMinusTwoTrivialIsoAbelianization y := rfl

end MinusTwo

/-! ## Ĥ⁻² 端点の関手性（任意の整数係数環上） -/

section MinusTwoGeneral

variable {R G G' G'' : Type u} [CommRing R] [IsIntegerRing R]
  [Group G] [Group G'] [Group G'']
  [Fintype G] [Fintype G'] [Fintype G'']

/-- Ĥ⁻² 端点写像は合成と両立する（任意の整数係数環上）。 -/
theorem tateMinusTwoTrivialMapGeneral_comp (f : G →* G') (g : G' →* G'') :
    tateMinusTwoTrivialMapGeneral (R := R) (g.comp f) =
      tateMinusTwoTrivialMapGeneral (R := R) f ≫
        tateMinusTwoTrivialMapGeneral (R := R) g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply tateMinusTwoTrivialIsoAbelianizationGeneral.injective
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_map]
  change _ = tateMinusTwoTrivialIsoAbelianizationGeneral
    (tateMinusTwoTrivialMapGeneral (R := R) g
      (tateMinusTwoTrivialMapGeneral (R := R) f x))
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_map,
    tateMinusTwoTrivialIsoAbelianizationGeneral_map]
  rw [← Abelianization.map_comp]
  rfl

/-- 全射準同型の Ĥ⁻² 端点写像は全射（任意の整数係数環上）。 -/
theorem tateMinusTwoTrivialMapGeneral_surjective {f : G →* G'}
    (hf : Function.Surjective f) :
    Function.Surjective (tateMinusTwoTrivialMapGeneral (R := R) f) := by
  intro y
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (α := Abelianization G')
      (tateMinusTwoTrivialIsoAbelianizationGeneral y))
  obtain ⟨g, rfl⟩ := hf h
  refine ⟨tateMinusTwoTrivialIsoAbelianizationGeneral.symm
    (Additive.ofMul (Abelianization.of g)), ?_⟩
  apply tateMinusTwoTrivialIsoAbelianizationGeneral.injective
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_map, AddEquiv.apply_symm_apply]
  have hmap : (Abelianization.map f) (Abelianization.of g) =
      Abelianization.of (f g) := Abelianization.map_of f g
  calc
    (Abelianization.map f).toAdditive (Additive.ofMul (Abelianization.of g)) =
        Additive.ofMul (Abelianization.of (f g)) := congrArg Additive.ofMul hmap
    _ = Additive.ofMul (Additive.toMul (α := Abelianization G')
        (tateMinusTwoTrivialIsoAbelianizationGeneral y)) :=
      congrArg Additive.ofMul hh
    _ = tateMinusTwoTrivialIsoAbelianizationGeneral y := rfl

end MinusTwoGeneral

/-! ## cross-base の度 0 端点 -/

section CrossEndpoints

variable {K L U W : Type u} [Field K] [Field L] [Field U] [Field W]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K U] [FiniteDimensional K U]
  [Algebra K W] [FiniteDimensional K W]
  [Algebra L W] [FiniteDimensional L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

omit [FiniteDimensional K W] in
/-- 二本のノルム塔: `N_{L/K}(N_{W/L}(y)) = N_{U/K}(N_{W/U}(y))`。 -/
theorem fieldNormUnits_cross_mem_range (y : Wˣ) :
    fieldNormUnits (k := K) (L := L) (fieldNormUnits (k := L) (L := W) y) ∈
      (fieldNormUnits (k := K) (L := U)).range := by
  refine ⟨fieldNormUnits (k := U) (L := W) y, ?_⟩
  apply Units.ext
  show (Algebra.norm K) ((Algebra.norm U) ((y : Wˣ) : W)) =
    (Algebra.norm K) ((Algebra.norm L) ((y : Wˣ) : W))
  rw [Algebra.norm_norm, Algebra.norm_norm]

/-- cross-base のノルム商 corestriction `Lˣ/N_{W/L} →* Kˣ/N_{U/K}`。 -/
noncomputable def crossNormQuotientCores :
    (Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range) →*
      (Kˣ ⧸ (fieldNormUnits (k := K) (L := U)).range) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' _).comp (fieldNormUnits (k := K) (L := L)))
    (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact fieldNormUnits_cross_mem_range (K := K) (L := L) (U := U) (W := W) y)

omit [FiniteDimensional K W] in
/-- コセットレベルの公式。 -/
@[simp] theorem crossNormQuotientCores_mk (x : Lˣ) :
    crossNormQuotientCores (K := K) (L := L) (U := U) (W := W)
        ((QuotientGroup.mk' (fieldNormUnits (k := L) (L := W)).range) x) =
      (QuotientGroup.mk' (fieldNormUnits (k := K) (L := U)).range)
        (fieldNormUnits (k := K) (L := L) x) :=
  rfl

/-- cross-base corestriction の整線形化。 -/
noncomputable def crossNormQuotientCoresModule :
    ModuleCat.of ℤ
        (Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range)) ⟶
      ModuleCat.of ℤ
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := U)).range)) := by
  let q := crossNormQuotientCores (K := K) (L := L) (U := U) (W := W)
  exact ModuleCat.ofHom {
    toFun := fun x => Additive.ofMul (q x.toMul)
    map_add' := by
      intro x y
      change Additive.ofMul (q (x.toMul * y.toMul)) =
        Additive.ofMul (q x.toMul * q y.toMul)
      rw [map_mul]
    map_smul' := by
      intro n x
      change Additive.ofMul (q (x.toMul ^ n)) =
        Additive.ofMul ((q x.toMul) ^ n)
      rw [map_zpow] }

end CrossEndpoints

section CrossTateEndpoints

variable {K L U W : Type} [Field K] [Field L] [Field U] [Field W]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K U] [FiniteDimensional K U]
  [Algebra K W] [FiniteDimensional K W]
  [Algebra L W] [FiniteDimensional L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

/-- **cross-base の度 0 Tate corestriction**（norm-quotient 座標）。 -/
noncomputable def tateZeroUnitsCrossCores
    [IsGalois K U] [IsGalois L W] :
    tateCohomology (galUnits L W) 0 ⟶
      tateCohomology (galUnits K U) 0 :=
  (tate_zero_units_iso_normQuotient (k := L) (L := W)).hom ≫
    crossNormQuotientCoresModule (K := K) (L := L) (U := U) (W := W) ≫
    (tate_zero_units_iso_normQuotient (k := K) (L := U)).inv

omit [FiniteDimensional K W] in
/-- norm-quotient 座標での表示。 -/
@[simp] theorem tateZeroUnitsCrossCores_normQuotient
    [IsGalois K U] [IsGalois L W]
    (x : tateCohomology (galUnits L W) 0) :
    (tate_zero_units_iso_normQuotient (k := K) (L := U)).hom
        (tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W) x) =
      crossNormQuotientCoresModule (K := K) (L := L) (U := U) (W := W)
        ((tate_zero_units_iso_normQuotient (k := L) (L := W)).hom x) := by
  let eW := tate_zero_units_iso_normQuotient (k := L) (L := W)
  let eU := tate_zero_units_iso_normQuotient (k := K) (L := U)
  change eU.hom (eU.inv
    (crossNormQuotientCoresModule (K := K) (L := L) (U := U) (W := W)
      (eW.hom x))) = _
  exact eU.inv_hom_id_apply _

end CrossTateEndpoints

/-! ## cross-base の度 0 端点（任意の整数係数環上） -/

section CrossEndpointsOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K L U W : Type u} [Field K] [Field L] [Field U] [Field W]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K U] [FiniteDimensional K U]
  [Algebra K W] [FiniteDimensional K W]
  [Algebra L W] [FiniteDimensional L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

/-- cross-base corestriction の `R`-線形化。 -/
noncomputable def crossNormQuotientCoresModuleOfCoeff :
    ModuleCat.of R
        (Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range)) ⟶
      ModuleCat.of R
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := U)).range)) :=
  ModuleCat.ofHom (coeffAddLinearMap
    (M := Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := W)).range))
    (N := Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := U)).range))
    (MonoidHom.toAdditive
      (crossNormQuotientCores (K := K) (L := L) (U := U) (W := W))))

/-- **cross-base の度 0 Tate corestriction**（任意の整数係数環上・norm-quotient 座標）。 -/
noncomputable def tateZeroUnitsCrossCoresOfCoeff
    [IsGalois K U] [IsGalois L W] :
    tateCohomology (galUnitsOfCoeff R L W) 0 ⟶
      tateCohomology (galUnitsOfCoeff R K U) 0 :=
  (tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := W)).hom ≫
    crossNormQuotientCoresModuleOfCoeff R (K := K) (L := L) (U := U) (W := W) ≫
    (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := U)).inv

omit [FiniteDimensional K W] in
/-- norm-quotient 座標での表示。 -/
@[simp] theorem tateZeroUnitsCrossCoresOfCoeff_normQuotient
    [IsGalois K U] [IsGalois L W]
    (x : tateCohomology (galUnitsOfCoeff R L W) 0) :
    (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := U)).hom
        (tateZeroUnitsCrossCoresOfCoeff R (K := K) (L := L) (U := U) (W := W) x) =
      crossNormQuotientCoresModuleOfCoeff R (K := K) (L := L) (U := U) (W := W)
        ((tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := W)).hom x) := by
  let eW := tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := W)
  let eU := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := U)
  change eU.hom (eU.inv
    (crossNormQuotientCoresModuleOfCoeff R (K := K) (L := L) (U := U) (W := W)
      (eW.hom x))) = _
  exact eU.inv_hom_id_apply _

end CrossEndpointsOfCoeff

/-! ## cross-base 版 Nakayama 正方形（層降下の抽象形） -/

section CrossSquare

variable {K L U W : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K U] [FiniteDimensional K U] [IsGalois K U] [ValuativeExtension K U]
  [Algebra K W] [FiniteDimensional K W] [ValuativeExtension K W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **cross-base 版 Nakayama 正方形**: 制限準同型に沿った `Ĥ⁻²` の押し出しと `u_{U/K}` の
Nakayama 写像の合成は、`u_{W/L}` の Nakayama 写像と cross-base corestriction の合成に一致する。
compositum 条件は不要。（注: 本宣言のみ heartbeats 引き上げ。屋根の letI 束が大きいため。） -/
theorem fundamentalClassGeneral_nakayamaMap_crossCores
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] U] [Algebra ℚ_[p] W]
    [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K U] [IsScalarTower ℚ_[p] L W]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] U]
    [FiniteDimensional ℚ_[p] W]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] U]
    [ValuativeExtension ℚ_[p] W] :
    tateMinusTwoTrivialMap
        (compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)) ≫
      nakayamaMap (galUnits K U) (fundamentalClassGeneral (k := K) (L := U) p) =
    nakayamaMap (galUnits L W) (fundamentalClassGeneral (k := L) (L := W) p) ≫
      tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W) := by
  classical
  -- K 上の ℚ_[p] 構造
  letI : FiniteDimensional ℚ_[p] K := FiniteDimensional.left ℚ_[p] K U
  letI : ValuativeExtension ℚ_[p] K := by
    constructor
    intro a b
    rw [← ValuativeExtension.vle_iff_vle (A := K) (B := U)]
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] K U,
      ← IsScalarTower.algebraMap_apply ℚ_[p] K U]
    exact ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := U) a b
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  -- 屋根 R := W の K 上正規閉包
  letI : Algebra.IsAlgebraic K W := Algebra.IsAlgebraic.of_finite K W
  letI : Algebra.IsAlgebraic K (AlgebraicClosure W) :=
    Algebra.IsAlgebraic.trans K (AlgebraicClosure W) (S := W)
  letI : IsAlgClosure K (AlgebraicClosure W) :=
    ⟨inferInstance, inferInstance⟩
  let R : Type := ↥(IntermediateField.normalClosure K W (AlgebraicClosure W))
  letI : IsGalois K R := inferInstance
  letI : Algebra L R := ((algebraMap W R).comp (algebraMap L W)).toAlgebra
  letI : IsScalarTower L W R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K R x = algebraMap W R (algebraMap L W (algebraMap K L x))
    rw [← IsScalarTower.algebraMap_apply K L W,
      ← IsScalarTower.algebraMap_apply K W R]
  letI : Algebra U R := ((algebraMap W R).comp (algebraMap U W)).toAlgebra
  letI : IsScalarTower U W R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K U R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K R x = algebraMap W R (algebraMap U W (algebraMap K U x))
    rw [← IsScalarTower.algebraMap_apply K U W,
      ← IsScalarTower.algebraMap_apply K W R]
  letI : FiniteDimensional L R := FiniteDimensional.right K L R
  letI : FiniteDimensional U R := FiniteDimensional.right K U R
  letI : FiniteDimensional W R := FiniteDimensional.right K W R
  letI : IsGalois L R := IsGalois.tower_top_of_isGalois K L R
  letI : IsGalois U R := IsGalois.tower_top_of_isGalois K U R
  letI : IsGalois W R := IsGalois.tower_top_of_isGalois K W R
  let PR := finiteExtensionLocalPackage K R
  letI : ValuativeRel R := PR.valuativeRelE
  letI : TopologicalSpace R := PR.topologicalSpaceE
  letI : IsNonarchimedeanLocalField R := PR.localFieldE
  letI : ValuativeExtension K R := PR.valuativeExtensionKE
  letI : ValuativeExtension W R :=
    valuativeExtension_of_local_tower_general (K := K) (E := W) (M := R)
  letI : ValuativeExtension L R :=
    valuativeExtension_trans_of_tower (A := L) (K := W) (E := R)
  letI : Algebra ℚ_[p] R := ((algebraMap K R).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℚ_[p] L R := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K R (algebraMap ℚ_[p] K x) =
      algebraMap L R (algebraMap ℚ_[p] L x)
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K L,
      ← IsScalarTower.algebraMap_apply K L R]
  letI : FiniteDimensional ℚ_[p] R := FiniteDimensional.trans ℚ_[p] K R
  letI : ValuativeExtension ℚ_[p] R :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := K) (E := R)
  -- 記号
  let φUW := compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)
  let φR := compositumRestrictionHom (k := K) (L := L) (U := R) (M := R)
  let twU := towerAutHom (IsScalarTower.toAlgHom K U R)
  let twW := towerAutHom (IsScalarTower.toAlgHom L W R)
  -- 群論的可換: 屋根から U への 2 経路
  have hgroup : twU.comp φR = φUW.comp twW := by
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro u
    apply (algebraMap U R).injective
    have hL : algebraMap U R (twU (φR σ) u) = (φR σ) (algebraMap U R u) :=
      towerAutHom_commutes (IsScalarTower.toAlgHom K U R) (φR σ) u
    have hφR : ∀ z : R, φR σ z = σ z := fun z =>
      compositumRestrictionHom_commutes (k := K) (L := L) (U := R) (W := R) σ z
    have hφUW : algebraMap U W (φUW (twW σ) u) = (twW σ) (algebraMap U W u) :=
      compositumRestrictionHom_commutes (k := K) (L := L) (U := U) (W := W)
        (twW σ) u
    have htwW : algebraMap W R ((twW σ) (algebraMap U W u)) =
        σ (algebraMap W R (algebraMap U W u)) :=
      towerAutHom_commutes (IsScalarTower.toAlgHom L W R) σ (algebraMap U W u)
    calc
      algebraMap U R ((twU.comp φR) σ u) = (φR σ) (algebraMap U R u) := hL
      _ = σ (algebraMap U R u) := hφR _
      _ = σ (algebraMap W R (algebraMap U W u)) := by
        rw [IsScalarTower.algebraMap_apply U W R]
      _ = algebraMap W R ((twW σ) (algebraMap U W u)) := htwW.symm
      _ = algebraMap W R (algebraMap U W (φUW (twW σ) u)) := by rw [hφUW]
      _ = algebraMap U R ((φUW.comp twW) σ u) := by
        rw [← IsScalarTower.algebraMap_apply U W R]
        rfl
  -- ノルム側可換: 商レベル
  have hnorm : tateZeroUnitsCorestriction (K := K) (L := L) (N := R) ≫
      tateZeroUnitsDeflation (K := K) (E := U) (M := R) =
    tateZeroUnitsDeflation (K := L) (E := W) (M := R) ≫
      tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W) := by
    have hq : ∀ t : Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := R)).range),
        normQuotientTransitionModule (K := K) (E := U) (M := R)
            (normQuotientCorestrictionModule (K := K) (L := L) (N := R) t) =
          crossNormQuotientCoresModule (K := K) (L := L) (U := U) (W := W)
            (normQuotientTransitionModule (K := L) (E := W) (M := R) t) := by
      intro t
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective t.toMul
      have ht : t = Additive.ofMul
          ((QuotientGroup.mk' (fieldNormUnits (k := L) (L := R)).range) x) := by
        rw [QuotientGroup.mk'_apply, hx]
        rfl
      rw [ht]
      rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    show tateZeroUnitsDeflation (K := K) (E := U) (M := R)
        (tateZeroUnitsCorestriction (K := K) (L := L) (N := R) z) =
      tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W)
        (tateZeroUnitsDeflation (K := L) (E := W) (M := R) z)
    apply (ModuleCat.mono_iff_injective
      (tate_zero_units_iso_normQuotient (k := K) (L := U)).hom).mp inferInstance
    rw [tateZeroUnitsDeflation_normQuotient,
      tateZeroUnitsCorestriction_normQuotient,
      tateZeroUnitsCrossCores_normQuotient,
      tateZeroUnitsDeflation_normQuotient]
    exact hq ((tate_zero_units_iso_normQuotient (k := L) (L := R)).hom z)
  -- Ĥ⁻² 全射で貼り合わせ
  have hsurj : Function.Surjective twW := by
    show Function.Surjective (towerAutHom (IsScalarTower.toAlgHom L W R))
    rw [towerAutHom_scalarTower_eq_restrictNormalHom]
    exact AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := W) (E := R)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y₀
  obtain ⟨y, rfl⟩ := tateMinusTwoTrivialMap_surjective hsurj y₀
  -- 5 枚の正方形の要素ごとの貼り合わせ
  have h1 := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaMap_corestriction
      (K := K) (L := L) (N := R) p) y
  have h2 := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaMap_tower (K := K) (E := U) (M := R) p)
    (tateMinusTwoTrivialMap φR y)
  have h3 := ConcreteCategory.congr_hom
    (fundamentalClassGeneral_nakayamaMap_tower (K := L) (E := W) (M := R) p) y
  have hnormE := ConcreteCategory.congr_hom hnorm
    (nakayamaMap (galUnits L R)
      (fundamentalClassGeneral (k := L) (L := R) p) y)
  have hcomp1 := ConcreteCategory.congr_hom
    (tateMinusTwoTrivialMap_comp twW φUW) y
  have hcomp2 := ConcreteCategory.congr_hom
    (tateMinusTwoTrivialMap_comp φR twU) y
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    at h1 h2 h3 hnormE hcomp1 hcomp2
  have hgroupT : tateMinusTwoTrivialMap (φUW.comp twW) y =
      tateMinusTwoTrivialMap (twU.comp φR) y := by
    rw [hgroup]
  calc
    nakayamaMap (galUnits K U) (fundamentalClassGeneral (k := K) (L := U) p)
        (tateMinusTwoTrivialMap φUW (tateMinusTwoTrivialMap twW y)) =
      nakayamaMap (galUnits K U) (fundamentalClassGeneral (k := K) (L := U) p)
        (tateMinusTwoTrivialMap (φUW.comp twW) y) := by rw [hcomp1]
    _ = nakayamaMap (galUnits K U) (fundamentalClassGeneral (k := K) (L := U) p)
        (tateMinusTwoTrivialMap twU (tateMinusTwoTrivialMap φR y)) := by
      rw [hgroupT, hcomp2]
    _ = tateZeroUnitsDeflation (K := K) (E := U) (M := R)
        (nakayamaMap (galUnits K R)
          (fundamentalClassGeneral (k := K) (L := R) p)
          (tateMinusTwoTrivialMap φR y)) := h2
    _ = tateZeroUnitsDeflation (K := K) (E := U) (M := R)
        (tateZeroUnitsCorestriction (K := K) (L := L) (N := R)
          (nakayamaMap (galUnits L R)
            (fundamentalClassGeneral (k := L) (L := R) p) y)) := by
      rw [h1]
    _ = tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W)
        (tateZeroUnitsDeflation (K := L) (E := W) (M := R)
          (nakayamaMap (galUnits L R)
            (fundamentalClassGeneral (k := L) (L := R) p) y)) := hnormE
    _ = tateZeroUnitsCrossCores (K := K) (L := L) (U := U) (W := W)
        (nakayamaMap (galUnits L W)
          (fundamentalClassGeneral (k := L) (L := W) p)
          (tateMinusTwoTrivialMap twW y)) := by
      rw [← h3]

end CrossSquare

/-! ## cross-base 版 Nakayama 正方形（任意の整数係数環上） -/

section CrossSquareOfCoeff

variable (Rc : Type u) [CommRing Rc] [IsIntegerCoeffRing Rc]
variable {K L U W : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K U] [FiniteDimensional K U] [IsGalois K U] [ValuativeExtension K U]
  [Algebra K W] [FiniteDimensional K W] [ValuativeExtension K W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower K L W] [IsScalarTower K U W]

set_option maxHeartbeats 1600000 in
-- 屋根の letI 束が大きいため既定値では elaborate しきれない。
set_option synthInstance.maxHeartbeats 400000 in
/-- **cross-base 版 Nakayama 正方形（任意の整数係数環上）**: 制限準同型に沿った `Ĥ⁻²` の
押し出しと `u_{U/K}` の Nakayama 写像の合成は、`u_{W/L}` の Nakayama 写像と cross-base
corestriction の合成に一致する。compositum 条件も p 進パッケージも不要。p 進パッケージを外すと
正標数も射程に入るため、`L/K` の分離性のみ明示的に仮定する。 -/
theorem fundamentalClassGeneralOfCoeff_nakayamaMap_crossCores
    [Algebra.IsSeparable K L] :
    tateMinusTwoTrivialMapGeneral (R := Rc)
        (compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)) ≫
      nakayamaMapGeneral (galUnitsOfCoeff Rc K U)
        (fundamentalClassGeneralOfCoeff_of_localField Rc K U) =
    nakayamaMapGeneral (galUnitsOfCoeff Rc L W)
        (fundamentalClassGeneralOfCoeff_of_localField Rc L W) ≫
      tateZeroUnitsCrossCoresOfCoeff Rc (K := K) (L := L) (U := U) (W := W) := by
  classical
  letI : Algebra.IsSeparable K W := Algebra.IsSeparable.trans K L W
  -- 屋根 Ro := W の K 上正規閉包
  letI : Algebra.IsAlgebraic K W := Algebra.IsAlgebraic.of_finite K W
  letI : Algebra.IsAlgebraic K (AlgebraicClosure W) :=
    Algebra.IsAlgebraic.trans K (AlgebraicClosure W) (S := W)
  letI : IsAlgClosure K (AlgebraicClosure W) :=
    ⟨inferInstance, inferInstance⟩
  let Ro : Type u := ↥(IntermediateField.normalClosure K W (AlgebraicClosure W))
  have hsepRo : IntermediateField.normalClosure K W (AlgebraicClosure W) ≤
      separableClosure K (AlgebraicClosure W) :=
    normalClosure_le_iff.2 fun i =>
      have : Algebra.IsSeparable K i.fieldRange :=
        AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField i)
      le_separableClosure K (AlgebraicClosure W) _
  letI : Algebra.IsSeparable K Ro :=
    (le_separableClosure_iff K (AlgebraicClosure W) _).1 hsepRo
  letI : IsGalois K Ro := ⟨⟩
  letI : Algebra L Ro := ((algebraMap W Ro).comp (algebraMap L W)).toAlgebra
  letI : IsScalarTower L W Ro := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K L Ro := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K Ro x = algebraMap W Ro (algebraMap L W (algebraMap K L x))
    rw [← IsScalarTower.algebraMap_apply K L W,
      ← IsScalarTower.algebraMap_apply K W Ro]
  letI : Algebra U Ro := ((algebraMap W Ro).comp (algebraMap U W)).toAlgebra
  letI : IsScalarTower U W Ro := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K U Ro := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K Ro x = algebraMap W Ro (algebraMap U W (algebraMap K U x))
    rw [← IsScalarTower.algebraMap_apply K U W,
      ← IsScalarTower.algebraMap_apply K W Ro]
  letI : FiniteDimensional L Ro := FiniteDimensional.right K L Ro
  letI : FiniteDimensional U Ro := FiniteDimensional.right K U Ro
  letI : FiniteDimensional W Ro := FiniteDimensional.right K W Ro
  letI : IsGalois L Ro := IsGalois.tower_top_of_isGalois K L Ro
  letI : IsGalois U Ro := IsGalois.tower_top_of_isGalois K U Ro
  letI : IsGalois W Ro := IsGalois.tower_top_of_isGalois K W Ro
  let PR := finiteExtensionLocalPackage K Ro
  letI : ValuativeRel Ro := PR.valuativeRelE
  letI : TopologicalSpace Ro := PR.topologicalSpaceE
  letI : IsNonarchimedeanLocalField Ro := PR.localFieldE
  letI : ValuativeExtension K Ro := PR.valuativeExtensionKE
  letI : ValuativeExtension W Ro :=
    valuativeExtension_of_local_tower_general (K := K) (E := W) (M := Ro)
  letI : ValuativeExtension L Ro :=
    valuativeExtension_trans_of_tower (A := L) (K := W) (E := Ro)
  -- 記号
  let φUW := compositumRestrictionHom (k := K) (L := L) (U := U) (M := W)
  let φR := compositumRestrictionHom (k := K) (L := L) (U := Ro) (M := Ro)
  let twU := towerAutHom (IsScalarTower.toAlgHom K U Ro)
  let twW := towerAutHom (IsScalarTower.toAlgHom L W Ro)
  -- 群論的可換: 屋根から U への 2 経路
  have hgroup : twU.comp φR = φUW.comp twW := by
    apply MonoidHom.ext
    intro σ
    apply AlgEquiv.ext
    intro w
    apply (algebraMap U Ro).injective
    have hL : algebraMap U Ro (twU (φR σ) w) = (φR σ) (algebraMap U Ro w) :=
      towerAutHom_commutes (IsScalarTower.toAlgHom K U Ro) (φR σ) w
    have hφR : ∀ z : Ro, φR σ z = σ z := fun z =>
      compositumRestrictionHom_commutes (k := K) (L := L) (U := Ro) (W := Ro) σ z
    have hφUW : algebraMap U W (φUW (twW σ) w) = (twW σ) (algebraMap U W w) :=
      compositumRestrictionHom_commutes (k := K) (L := L) (U := U) (W := W)
        (twW σ) w
    have htwW : algebraMap W Ro ((twW σ) (algebraMap U W w)) =
        σ (algebraMap W Ro (algebraMap U W w)) :=
      towerAutHom_commutes (IsScalarTower.toAlgHom L W Ro) σ (algebraMap U W w)
    calc
      algebraMap U Ro ((twU.comp φR) σ w) = (φR σ) (algebraMap U Ro w) := hL
      _ = σ (algebraMap U Ro w) := hφR _
      _ = σ (algebraMap W Ro (algebraMap U W w)) := by
        rw [IsScalarTower.algebraMap_apply U W Ro]
      _ = algebraMap W Ro ((twW σ) (algebraMap U W w)) := htwW.symm
      _ = algebraMap W Ro (algebraMap U W (φUW (twW σ) w)) := by rw [hφUW]
      _ = algebraMap U Ro ((φUW.comp twW) σ w) := by
        rw [← IsScalarTower.algebraMap_apply U W Ro]
        rfl
  -- ノルム側可換: 商レベル
  have hnorm : tateZeroUnitsCorestrictionOfCoeff Rc (K := K) (L := L) (N := Ro) ≫
      tateZeroUnitsDeflationOfCoeff Rc (K := K) (E := U) (M := Ro) =
    tateZeroUnitsDeflationOfCoeff Rc (K := L) (E := W) (M := Ro) ≫
      tateZeroUnitsCrossCoresOfCoeff Rc (K := K) (L := L) (U := U) (W := W) := by
    have hq : ∀ t : Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := Ro)).range),
        normQuotientTransitionModuleOfCoeff Rc (K := K) (E := U) (M := Ro)
            (normQuotientCorestrictionModuleOfCoeff Rc (K := K) (L := L) (N := Ro) t) =
          crossNormQuotientCoresModuleOfCoeff Rc (K := K) (L := L) (U := U) (W := W)
            (normQuotientTransitionModuleOfCoeff Rc (K := L) (E := W) (M := Ro) t) := by
      intro t
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective
        (Additive.toMul (α := Lˣ ⧸ (fieldNormUnits (k := L) (L := Ro)).range) t)
      have ht : t = Additive.ofMul
          ((QuotientGroup.mk' (fieldNormUnits (k := L) (L := Ro)).range) x) := by
        rw [QuotientGroup.mk'_apply, hx]
        rfl
      rw [ht]
      rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change tateZeroUnitsDeflationOfCoeff Rc (K := K) (E := U) (M := Ro)
        (tateZeroUnitsCorestrictionOfCoeff Rc (K := K) (L := L) (N := Ro) z) =
      tateZeroUnitsCrossCoresOfCoeff Rc (K := K) (L := L) (U := U) (W := W)
        (tateZeroUnitsDeflationOfCoeff Rc (K := L) (E := W) (M := Ro) z)
    apply (ModuleCat.mono_iff_injective
      (tate_zero_units_iso_normQuotientOfCoeff Rc (k := K) (L := U)).hom).mp inferInstance
    rw [tateZeroUnitsDeflationOfCoeff_normQuotient,
      tateZeroUnitsCorestrictionOfCoeff_normQuotient,
      tateZeroUnitsCrossCoresOfCoeff_normQuotient,
      tateZeroUnitsDeflationOfCoeff_normQuotient]
    exact hq ((tate_zero_units_iso_normQuotientOfCoeff Rc (k := L) (L := Ro)).hom z)
  -- Ĥ⁻² 全射で貼り合わせ
  have hsurj : Function.Surjective twW := by
    change Function.Surjective (towerAutHom (IsScalarTower.toAlgHom L W Ro))
    rw [towerAutHom_scalarTower_eq_restrictNormalHom]
    exact AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := W) (E := Ro)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y₀
  obtain ⟨y, rfl⟩ := tateMinusTwoTrivialMapGeneral_surjective (R := Rc) hsurj y₀
  -- 5 枚の正方形の要素ごとの貼り合わせ
  have h1 := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaMap_corestriction Rc
      (K := K) (L := L) (N := Ro)) y
  have h2 := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaMap_tower Rc (K := K) (E := U) (M := Ro))
    (tateMinusTwoTrivialMapGeneral (R := Rc) φR y)
  have h3 := ConcreteCategory.congr_hom
    (fundamentalClassGeneralOfCoeff_nakayamaMap_tower Rc (K := L) (E := W) (M := Ro)) y
  have hnormE := ConcreteCategory.congr_hom hnorm
    (nakayamaMapGeneral (galUnitsOfCoeff Rc L Ro)
      (fundamentalClassGeneralOfCoeff_of_localField Rc L Ro) y)
  have hcomp1 := ConcreteCategory.congr_hom
    (tateMinusTwoTrivialMapGeneral_comp (R := Rc) twW φUW) y
  have hcomp2 := ConcreteCategory.congr_hom
    (tateMinusTwoTrivialMapGeneral_comp (R := Rc) φR twU) y
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    at h1 h2 h3 hnormE hcomp1 hcomp2
  have hgroupT : tateMinusTwoTrivialMapGeneral (R := Rc) (φUW.comp twW) y =
      tateMinusTwoTrivialMapGeneral (R := Rc) (twU.comp φR) y := by
    rw [hgroup]
  calc
    nakayamaMapGeneral (galUnitsOfCoeff Rc K U)
        (fundamentalClassGeneralOfCoeff_of_localField Rc K U)
        (tateMinusTwoTrivialMapGeneral (R := Rc) φUW
          (tateMinusTwoTrivialMapGeneral (R := Rc) twW y)) =
      nakayamaMapGeneral (galUnitsOfCoeff Rc K U)
        (fundamentalClassGeneralOfCoeff_of_localField Rc K U)
        (tateMinusTwoTrivialMapGeneral (R := Rc) (φUW.comp twW) y) := by rw [hcomp1]
    _ = nakayamaMapGeneral (galUnitsOfCoeff Rc K U)
        (fundamentalClassGeneralOfCoeff_of_localField Rc K U)
        (tateMinusTwoTrivialMapGeneral (R := Rc) twU
          (tateMinusTwoTrivialMapGeneral (R := Rc) φR y)) := by
      rw [hgroupT, hcomp2]
    _ = tateZeroUnitsDeflationOfCoeff Rc (K := K) (E := U) (M := Ro)
        (nakayamaMapGeneral (galUnitsOfCoeff Rc K Ro)
          (fundamentalClassGeneralOfCoeff_of_localField Rc K Ro)
          (tateMinusTwoTrivialMapGeneral (R := Rc) φR y)) := h2
    _ = tateZeroUnitsDeflationOfCoeff Rc (K := K) (E := U) (M := Ro)
        (tateZeroUnitsCorestrictionOfCoeff Rc (K := K) (L := L) (N := Ro)
          (nakayamaMapGeneral (galUnitsOfCoeff Rc L Ro)
            (fundamentalClassGeneralOfCoeff_of_localField Rc L Ro) y)) := by
      rw [h1]
    _ = tateZeroUnitsCrossCoresOfCoeff Rc (K := K) (L := L) (U := U) (W := W)
        (tateZeroUnitsDeflationOfCoeff Rc (K := L) (E := W) (M := Ro)
          (nakayamaMapGeneral (galUnitsOfCoeff Rc L Ro)
            (fundamentalClassGeneralOfCoeff_of_localField Rc L Ro) y)) := hnormE
    _ = tateZeroUnitsCrossCoresOfCoeff Rc (K := K) (L := L) (U := U) (W := W)
        (nakayamaMapGeneral (galUnitsOfCoeff Rc L W)
          (fundamentalClassGeneralOfCoeff_of_localField Rc L W)
          (tateMinusTwoTrivialMapGeneral (R := Rc) twW y)) := by
      rw [← h3]

end CrossSquareOfCoeff

end LocalFieldBasics
