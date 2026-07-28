import Otriangle.LFB.GaloisAction.GaloisDeepUnits
import Otriangle.LFB.GaloisAction.UnramifiedUnitsOrdIso
import Otriangle.LFB.GaloisAction.UnramifiedUniformizer
import Otriangle.LFB.Tate.Corestriction
import Otriangle.LFB.Extension.UnramifiedLayer
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The common compositum for general local invariants

Two finite Galois extensions of the same local field can be embedded into one algebraic closure.
The supremum of their images is a finite Galois compositum.  This file packages that compositum and
the two genuine degree-two Tate inflation maps obtained from its fixing subgroups.  Restriction of
inflation to a subgroup is expressed through the quotient by the intersection with the inflation
kernel; this gives the functorial half of the comparison diagram.

## Main definitions

* `LocalFieldBasics.SameDegreeUnramifiedCompositumFieldData`: the field-theoretic half of a common
  finite Galois overfield, available in any universe.
* `LocalFieldBasics.sameDegreeUnramifiedCompositumFieldData`: that overfield constructed inside an
  algebraic closure.
* `LocalFieldBasics.SameDegreeUnramifiedCompositumData`: a common finite Galois overfield and its
  two inflation legs.
* `LocalFieldBasics.sameDegreeUnramifiedCompositum`: the compositum constructed inside an
  algebraic closure.
* `LocalFieldBasics.unramifiedTateInf` / `unramifiedOrdInf`: genuine inflation maps in an
  unramified tower, transported from the field range of the given embedding.
* `LocalFieldBasics.unramifiedTateRes` / `unramifiedOrdRes`: genuine restriction maps transported
  from the fixing subgroup to the relative Galois group.
* `LocalFieldBasics.tateTwo_res_inf_interchange`: restriction--inflation base change through the
  common compositum.
* `LocalFieldBasics.tateTwo_inf_range_eq_ker_res`: the unramified inflation image as a restriction
  kernel.
* `LocalFieldBasics.IsIntegerCoeffRing` / `galUnitsOfCoeff`: an integer coefficient ring in an
  arbitrary universe together with the unit representation it defines.
* `LocalFieldBasics.tateH2InfRes_unitsOfCoeff`: degree-two inflation--restriction for units over
  such a coefficient ring.
* The `…OfCoeff` counterpart of every item above, valid for a base field in any universe.

## 宇宙

`Rep R G` は係数環と群を別々の宇宙に置けるが、`tateCohomology`/`groupCohomology` は係数環・群・
台加群を同一宇宙に強制する。したがって `tateCohomology (galUnits k U) 2` を含む言明は係数環
`ℤ : Type 0` により基礎体まで `Type 0` に固定される。

対策は二段である。第一に、共通合成体のデータを分割し、体論的な内容（上体・塔インスタンス・生成
条件）は任意宇宙の `SameDegreeUnramifiedCompositumFieldData` に置き、
`SameDegreeUnramifiedCompositumData` はそれを `extends` して二本の Tate inflation 脚だけを追加
する。第二に、係数環そのものを `IsIntegerCoeffRing R`（`ℤ` との環同型と、任意の体の単数群への
誘導加群構造をもつ環）でパラメータ化し、単数表現を `galUnitsOfCoeff R k L` として与える。意図する
インスタンスは `ℤ` と `ULift.{u} ℤ` の二つだけであり、`galUnitsOfCoeff ℤ k L` は `galUnits k L`
と定義的に等しい。

したがって本ファイルの全内容は `…OfCoeff` 版として任意宇宙で利用でき、既存の `ℤ` 版は
`R := ℤ` を取った薄いラッパとして一字一句そのまま残る。既存の射影 `D.M`・`D.fieldM` なども
そのまま使えるので、下流の消費側に変更は要らない。
-/

open CategoryTheory Rep Rep.TateLowDegree
open ValuativeRel

noncomputable section

universe u

namespace LocalFieldBasics

/-! ## The unit representation over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier module into one universe,
so `galUnits k L : Rep ℤ (L ≃ₐ[k] L)` pins the base field to `Type 0`.  The remedy used throughout
this file is to carry the coefficient ring as a parameter `R`, subject only to `IsIntegerCoeffRing`:
an `IsIntegerRing` that supplies the induced module structure on the unit group of every field in
the ambient universe.  The two intended instances are `ℤ` itself and `ULift.{u} ℤ`.

Every construction of the file is stated over such an `R` with the suffix `OfCoeff`, and the
original `ℤ`-coefficient declaration is kept verbatim, recovered by taking `R := ℤ`: the
representations `galUnitsOfCoeff ℤ k L` and `galUnits k L` are definitionally equal, so the
instantiation is a thin wrapper. -/

section CoefficientUnits

/-- **An integer coefficient ring for unit representations.**  This is an `IsIntegerRing`
together with the module structure it induces on the additive unit group of every field in the
ambient universe.  Both intended instances, `ℤ` and `ULift.{u} ℤ`, obtain that structure from the
canonical integral one; the class exists only because a universe-polymorphic family of module
structures cannot be produced from `IsIntegerRing` alone.

The units of a field form one commutative group among several that the unramified vanishing
chain has to represent — integer units, higher units and residue units are the others — so the
recorded family is the one indexed by an arbitrary commutative group in the ambient universe.
Two further families, on the lifted integers and on the finite cyclic groups `ZMod n`, are
recorded as well: those two carriers live in fixed universes and therefore cannot be reached by
the ambient-universe family. -/
class IsIntegerCoeffRing (R : Type u) [CommRing R] extends IsIntegerRing R where
  /-- The induced module structure on the additive group of a commutative group. -/
  additiveModule : ∀ (M : Type u) [CommGroup M], Module R (Additive M)
  /-- The induced module structure on the lifted integers. -/
  uliftIntModule : Module R (ULift.{u} ℤ)
  /-- The induced module structure on a finite cyclic group of integers. -/
  zmodModule : ∀ n : ℕ, Module R (ZMod n)

instance : IsIntegerCoeffRing ℤ where
  additiveModule _ _ := inferInstance
  uliftIntModule := inferInstance
  zmodModule _ := inferInstance

instance : IsIntegerCoeffRing (ULift.{u} ℤ) where
  additiveModule _ _ := inferInstance
  uliftIntModule := inferInstance
  zmodModule _ := inferInstance

/-- The induced module structure on the additive unit group of a field.  This is the
commutative-group family of `IsIntegerCoeffRing` evaluated at the unit group. -/
@[reducible] def IsIntegerCoeffRing.unitsModule {R : Type u} [CommRing R] [IsIntegerCoeffRing R]
    (L : Type u) [Field L] : Module R (Additive Lˣ) :=
  IsIntegerCoeffRing.additiveModule Lˣ

/-- The module structure of an integer coefficient ring on the additive group of a commutative
group.  The priority is low so that the canonical integral module structure keeps precedence
for `ℤ`. -/
instance (priority := low) integerCoeffAdditiveModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (M : Type u) [CommGroup M] : Module R (Additive M) :=
  IsIntegerCoeffRing.additiveModule M

/-- The module structure of an integer coefficient ring on the lifted integers.  The priority is
low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffULiftIntModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] : Module R (ULift.{u} ℤ) :=
  IsIntegerCoeffRing.uliftIntModule

/-- The module structure of an integer coefficient ring on a finite cyclic group of integers.
The priority is low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffZModModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (n : ℕ) : Module R (ZMod n) :=
  IsIntegerCoeffRing.zmodModule n

/-- The module structure of an integer coefficient ring on the additive unit group of a field.
The priority is low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffUnitsModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (L : Type u) [Field L] : Module R (Additive Lˣ) :=
  IsIntegerCoeffRing.unitsModule L

/-- Read an integral linear map as a linear map over an integer coefficient ring.  Scalar
multiplication over such a ring is the integral one transported along the chosen isomorphism, so
the underlying map is unchanged. -/
def coeffIntLinearMap {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[ℤ] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact f.map_smul _ x

/-- Read an integral linear equivalence as a linear equivalence over an integer coefficient
ring. -/
def coeffIntLinearEquiv {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[ℤ] N) : M ≃ₗ[R] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact e.map_smul _ x

/-- **The Galois representation on units over an arbitrary integer coefficient ring.**  The
carrier and the action are those of `galUnits`; only the coefficient ring is a parameter, so that
Tate cohomology may be formed for a base field in any universe. -/
abbrev galUnitsOfCoeff (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Rep R (L ≃ₐ[k] L) :=
  Rep.of (X := Additive Lˣ)
    { toFun := fun σ =>
        coeffIntLinearMap (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) Lˣ σ)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }

/-- The action of `galUnitsOfCoeff` is the multiplicative Galois action on units. -/
theorem galUnitsOfCoeff_ρ_apply {R : Type u} [CommRing R] [IsIntegerCoeffRing R]
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) (x : Additive Lˣ) :
    (galUnitsOfCoeff R k L).ρ σ x = Additive.ofMul (σ • x.toMul) := rfl

/-- Read an additive map as a linear map over an integer coefficient ring. -/
def coeffAddLinearMap {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →+ N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact map_zsmul f _ x

/-- Read an additive equivalence as a linear equivalence over an integer coefficient ring. -/
def coeffAddLinearEquiv {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃+ N) : M ≃ₗ[R] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact map_zsmul e _ x

/-- At integral coefficients the parametrized unit representation is the original one. -/
theorem galUnitsOfCoeff_int (k L : Type) [Field k] [Field L] [Algebra k L] :
    galUnitsOfCoeff ℤ k L = galUnits k L := rfl

/-- At lifted integral coefficients the parametrized unit representation is the one prepared in
`GaloisLocalExtension`. -/
theorem galUnitsOfCoeff_ulift (k L : Type u) [Field k] [Field L] [Algebra k L] :
    galUnitsOfCoeff (ULift.{u} ℤ) k L = galUnitsGeneral k L := rfl

/-- **Quotient-to-invariants as fixed-field units, over general coefficients.**  This is the
`GaloisLocalExtension` identification `galUnits_quotientToInvariantsIso_fixedField`, rebuilt over
an arbitrary integer coefficient ring; the carrier and the transported action are unchanged. -/
noncomputable def galUnitsOfCoeff_quotientToInvariantsIso_fixedField
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k L : Type u}
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal] :
    (galUnitsOfCoeff R k L).quotientToInvariants N ≅
      Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnitsOfCoeff R k (IntermediateField.fixedField N)) := by
  let eMul := units_fixedPoints_eq_fixedField_units (k := k) N
  let eAdd : Representation.invariants ((galUnitsOfCoeff R k L).ρ.comp N.subtype) ≃+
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
  let eLin : (galUnitsOfCoeff R k L).quotientToInvariants N ≃ₗ[R]
      Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnitsOfCoeff R k (IntermediateField.fixedField N)) :=
    coeffAddLinearEquiv eAdd
  have eLin_apply (x : Representation.invariants ((galUnitsOfCoeff R k L).ρ.comp N.subtype)) :
      eLin x = eAdd x := rfl
  have eAdd_apply (x : Representation.invariants ((galUnitsOfCoeff R k L).ρ.comp N.subtype)) :
      eAdd x = Additive.ofMul (eMul (Multiplicative.ofAdd x)) := rfl
  exact Rep.mkIso <| Representation.Equiv.mk eLin (by
    intro q
    apply LinearMap.ext
    intro x
    induction q using QuotientGroup.induction_on with
    | _ g =>
        let σ := IsGalois.normalAutEquivQuotient N (g : (L ≃ₐ[k] L) ⧸ N)
        have hcore :
            eAdd (((galUnitsOfCoeff R k L).ρ.toInvariants N) g x) =
              (galUnitsOfCoeff R k (IntermediateField.fixedField N)).ρ σ (eAdd x) := by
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
          congrArg (fun y => (galUnitsOfCoeff R k (IntermediateField.fixedField N)).ρ σ y)
            (eLin_apply x).symm)

end CoefficientUnits

/-- **Degree-two inflation--restriction for units, over general coefficients.**  This is
`tateH2InfRes_units` rebuilt over an arbitrary integer coefficient ring: inflation from the
quotient is injective and its image is the kernel of restriction to the normal subgroup.

The degree-one vanishing over the subgroup fixed field is supplied by the coefficient-free Tate
Hilbert 90 `tate_one_units_isZero_of_addEquiv`, so nothing here is tied to `Type 0`. -/
theorem tateH2InfRes_unitsOfCoeff (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal]
    [Fintype N] [Fintype ((L ≃ₐ[k] L) ⧸ N)] :
    Function.Injective (tateInfH2 (galUnitsOfCoeff R k L) N) ∧
      Function.Exact (tateInfH2 (galUnitsOfCoeff R k L) N)
        (tateResH2 (galUnitsOfCoeff R k L) N) := by
  let K := IntermediateField.fixedField N
  let eH1 :
      groupCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 1 ≅
        groupCohomology (galUnitsOfCoeff R K L) 1 :=
    groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv N)
      (LinearEquiv.refl R (Additive Lˣ)) (by intro g; rfl) 1
  have hTate : Limits.IsZero (tateCohomology (galUnitsOfCoeff R K L) 1) :=
    tate_one_units_isZero_of_addEquiv _ (AddEquiv.refl (Additive Lˣ)) (fun _ _ => rfl)
  have hOrdTop : Limits.IsZero (groupCohomology (galUnitsOfCoeff R K L) 1) :=
    ((TateCohomology.isoGroupCohomology 1).app (galUnitsOfCoeff R K L)).isZero_iff.mp hTate
  have h1 : Limits.IsZero
      (groupCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 1) :=
    eH1.isZero_iff.mpr hOrdTop
  have hInf := infH2_mono_of_H1IsZero (galUnitsOfCoeff R k L) N h1
  have hExact := infRes_exact_of_H1IsZero (galUnitsOfCoeff R k L) N h1
  let eQ : tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2 ≅
      (Rep.quotientToInvariantsFunctor R N ⋙
        groupCohomology.functor R ((L ≃ₐ[k] L) ⧸ N) 2).obj (galUnitsOfCoeff R k L) :=
    (TateCohomology.isoGroupCohomology 2).app
        ((galUnitsOfCoeff R k L).quotientToInvariants N) ≪≫ eqToIso (by rfl)
  let eG := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k L)
  let eN : tateCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 2 ≅
      (Rep.resFunctor N.subtype ⋙ groupCohomology.functor R N 2).obj
        (galUnitsOfCoeff R k L) :=
    (TateCohomology.isoGroupCohomology 2).app
        (Rep.res N.subtype (galUnitsOfCoeff R k L)) ≪≫ eqToIso (by rfl)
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
        ((groupCohomology.infNatTrans R N 2).app (galUnitsOfCoeff R k L) (eQ.hom x)) =
      eG.inv
        ((groupCohomology.infNatTrans R N 2).app (galUnitsOfCoeff R k L) (eQ.hom y)) at hxy
    exact hxy
  · have h₁₂ :
        (tateInfH2 (galUnitsOfCoeff R k L) N).hom ∘ₗ eQ.symm.toLinearEquiv =
          eG.symm.toLinearEquiv ∘ₗ
            ((groupCohomology.infNatTrans R N 2).app (galUnitsOfCoeff R k L)).hom := by
      apply LinearMap.ext
      intro x
      change eG.inv
          ((groupCohomology.infNatTrans R N 2).app (galUnitsOfCoeff R k L)
            (eQ.hom (eQ.inv x))) =
        eG.inv ((groupCohomology.infNatTrans R N 2).app (galUnitsOfCoeff R k L) x)
      rw [eQ.inv_hom_id_apply]
    have h₂₃ :
        (tateResH2 (galUnitsOfCoeff R k L) N).hom ∘ₗ eG.symm.toLinearEquiv =
          eN.symm.toLinearEquiv ∘ₗ
            ((groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k L)).hom := by
      apply LinearMap.ext
      intro x
      change eN.inv
          ((groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k L)
            (eG.hom (eG.inv x))) =
        eN.inv ((groupCohomology.resNatTrans R N.subtype 2).app (galUnitsOfCoeff R k L) x)
      rw [eG.inv_hom_id_apply]
    exact Function.Exact.of_ladder_linearEquiv_of_exact h₁₂ h₂₃ hExact


/-! ## P-adic structure on the canonical unramified layers -/

/-- The p-adic structures on a literal canonical unramified layer.  This extends the landed
local-field package by recording the composite p-adic algebra and its compatibility data. -/
structure CanonicalUnramifiedLayerPadicPackage
    (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    (n : CanonicalUnramifiedDegree)
    extends CanonicalUnramifiedLayerPackage k n where
  /-- The p-adic algebra structure on the canonical layer. -/
  [algebraQp : Algebra ℚ_[p]
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- Compatibility of `ℚ_[p] ⊆ k` with the canonical-layer inclusion. -/
  [scalarTowerQp : IsScalarTower ℚ_[p] k
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- Finite-dimensionality of the canonical layer over `ℚ_[p]`. -/
  [finiteDimensionalQp : FiniteDimensional ℚ_[p]
    ↥(canonicalUnramifiedLayer (k := k) n.val)]
  /-- The canonical-layer valuation extends the p-adic valuation. -/
  [valuativeExtensionQp : ValuativeExtension ℚ_[p]
    ↥(canonicalUnramifiedLayer (k := k) n.val)]

/-- Enrich the canonical unramified-layer package with the p-adic tower data inherited through
the base local field. -/
noncomputable def canonicalUnramifiedLayerPadicPackage
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : CanonicalUnramifiedDegree) :
    CanonicalUnramifiedLayerPadicPackage p k n := by
  let P := canonicalUnramifiedLayer_package (k := k) n
  let U := ↥(canonicalUnramifiedLayer (k := k) n.val)
  letI : ValuativeRel U := P.valuativeRel
  letI : TopologicalSpace U := P.topologicalSpace
  letI : IsNonarchimedeanLocalField U := P.localField
  letI : FiniteDimensional k U := P.finiteDimensional
  letI : IsGalois k U := P.isGalois
  letI : ValuativeExtension k U := P.valuativeExtension
  letI : Algebra ℚ_[p] U :=
    ((algebraMap k U).comp (algebraMap ℚ_[p] k)).toAlgebra
  letI : IsScalarTower ℚ_[p] k U :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional ℚ_[p] U := FiniteDimensional.trans ℚ_[p] k U
  letI : ValuativeExtension ℚ_[p] U := by
    constructor
    intro a b
    rw [IsScalarTower.algebraMap_apply ℚ_[p] k U,
      IsScalarTower.algebraMap_apply ℚ_[p] k U]
    exact (ValuativeExtension.vle_iff_vle (A := k) (B := U)
      (algebraMap ℚ_[p] k a) (algebraMap ℚ_[p] k b)).trans
      (ValuativeExtension.vle_iff_vle (A := ℚ_[p]) (B := k) a b)
  exact
    { toCanonicalUnramifiedLayerPackage := P
      algebraQp := inferInstance
      scalarTowerQp := inferInstance
      finiteDimensionalQp := inferInstance
      valuativeExtensionQp := inferInstance }

/-- An ordinary group-cohomology map with its source and target fixed as literal functor
objects. -/
private noncomputable def groupCohomologyMapLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    (f : G →* H) (φ : Rep.res f A ⟶ B) (n : ℕ) :
    (groupCohomology.functor R H n).obj A ⟶
      (groupCohomology.functor R G n).obj B := by
  change groupCohomology A n ⟶ groupCohomology B n
  exact groupCohomology.map f φ n

/-- Literal functoriality for composition of ordinary group-cohomology maps. -/
private theorem groupCohomologyMapLiteral_comp
    {R G H K : Type u} [CommRing R] [Group G] [Group H] [Group K]
    {A : Rep R K} {B : Rep R H} {C : Rep R G}
    (f : H →* K) (g : G →* H)
    (φ : Rep.res f A ⟶ B) (ψ : Rep.res g B ⟶ C) (n : ℕ) :
    groupCohomologyMapLiteral (f.comp g)
        ((Rep.resFunctor g).map φ ≫ ψ) n =
      groupCohomologyMapLiteral f φ n ≫
        groupCohomologyMapLiteral g ψ n := by
  change groupCohomology.map (f.comp g)
      ((Rep.resFunctor g).map φ ≫ ψ) n =
    groupCohomology.map f φ n ≫ groupCohomology.map g ψ n
  exact groupCohomology.map_comp f g φ ψ n

/-- Literal congruence for ordinary group-cohomology maps. -/
private theorem groupCohomologyMapLiteral_congr
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    {f g : G →* H} {φ : Rep.res f A ⟶ B} {ψ : Rep.res g A ⟶ B}
    (hfg : f = g) (hφψ : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℕ) :
    groupCohomologyMapLiteral f φ n =
      groupCohomologyMapLiteral g ψ n := by
  change groupCohomology.map f φ n = groupCohomology.map g ψ n
  exact groupCohomology.map_congr hfg hφψ n

/-- A group-cohomology map isomorphism with literal functor-object endpoints. -/
private noncomputable def groupCohomologyMapIsoLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    (e : G ≃* H) (e' : B.V ≃ₗ[R] A.V)
    (he : ∀ g, e'.toLinearMap ∘ₗ B.ρ g =
      A.ρ (e g) ∘ₗ e'.toLinearMap) (n : ℕ) :
    (groupCohomology.functor R G n).obj B ≅
      (groupCohomology.functor R H n).obj A := by
  change groupCohomology B n ≅ groupCohomology A n
  exact groupCohomology.mapIso e e' he n

/-- The canonical cohomology isomorphism for a representation restricted along a group
equivalence. -/
private noncomputable def groupCohomologyResEquivIsoLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    (e : G ≃* H) (A : Rep R H) (n : ℕ) :
    (groupCohomology.functor R G n).obj
        (Rep.res e.toMonoidHom A) ≅
      (groupCohomology.functor R H n).obj A :=
  groupCohomologyMapIsoLiteral e
    (LinearEquiv.refl R (Rep.res e.toMonoidHom A).V)
    (by intro g; rfl) n

/-- The inverse of the canonical restricted-representation isomorphism is the literal
identity-coefficient cohomology map. -/
private theorem groupCohomologyResEquivIsoLiteral_inv
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    (e : G ≃* H) (A : Rep R H) (n : ℕ) :
    (groupCohomologyResEquivIsoLiteral e A n).inv =
      groupCohomologyMapLiteral e.toMonoidHom
        (𝟙 (Rep.res e.toMonoidHom A)) n := by
  change (groupCohomology.mapIso e
      (LinearEquiv.refl R (Rep.res e.toMonoidHom A).V)
      (by intro g; rfl) n).inv =
    groupCohomology.map e.toMonoidHom
      (𝟙 (Rep.res e.toMonoidHom A)) n
  rw [groupCohomology.mapIso_inv]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  rfl

/-- Ordinary group-cohomology inflation with literal quotient and ambient functor-object
endpoints. -/
private noncomputable def groupCohomologyInfAppLiteral
    {R G : Type u} [CommRing R] [Group G]
    (A : Rep R G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    (groupCohomology.functor R (G ⧸ N) n).obj
        (A.quotientToInvariants N) ⟶
      (groupCohomology.functor R G n).obj A := by
  change groupCohomology (A.quotientToInvariants N) n ⟶
    groupCohomology A n
  exact (groupCohomology.infNatTrans R N n).app A

/-- A representation-functor map is the literal ordinary cohomology map for the identity group
homomorphism. -/
private theorem groupCohomologyFunctorMap_eq_literal
    {R G : Type u} [CommRing R] [Group G]
    {A B : Rep R G} (φ : A ⟶ B) (n : ℕ) :
    (groupCohomology.functor R G n).map φ =
      groupCohomologyMapLiteral (MonoidHom.id G) φ n := by
  rfl

/-- Ordinary inflation is the literal cohomology map induced by the quotient homomorphism. -/
private theorem groupCohomologyInfAppLiteral_eq_mapLiteral
    {R G : Type u} [CommRing R] [Group G]
    (A : Rep R G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    groupCohomologyInfAppLiteral A N n =
      groupCohomologyMapLiteral (QuotientGroup.mk' N)
        (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by
  rfl

/-- The unit-coefficient linear equivalence attached to a field equivalence, built directly on
the carriers owned by the two Galois representations. -/
private noncomputable def unitsCarrierLinearEquiv
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) :
    (galUnitsOfCoeff R k E).V ≃ₗ[R] (galUnitsOfCoeff R k F).V := by
  let fA : Additive Eˣ →+ Additive Fˣ :=
    MonoidHom.toAdditive (Units.map e.toMonoidHom)
  let gA : Additive Fˣ →+ Additive Eˣ :=
    MonoidHom.toAdditive (Units.map e.symm.toMonoidHom)
  let fL : (galUnitsOfCoeff R k E).V →ₗ[R] (galUnitsOfCoeff R k F).V :=
    coeffIntLinearMap fA.toIntLinearMap
  let gL : (galUnitsOfCoeff R k F).V →ₗ[R] (galUnitsOfCoeff R k E).V :=
    coeffIntLinearMap gA.toIntLinearMap
  exact
    { toFun := fL
      invFun := gL
      left_inv := by
        intro x
        apply Additive.toMul.injective
        apply Units.ext
        exact e.symm_apply_apply _
      right_inv := by
        intro x
        apply Additive.toMul.injective
        apply Units.ext
        exact e.apply_symm_apply _
      map_add' := fL.map_add
      map_smul' := fL.map_smul }

/-- The representation-owned unit-carrier equivalence intertwines the conjugate Galois
actions. -/
private theorem unitsCarrierLinearEquiv_intertwines
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) (g : E ≃ₐ[k] E) :
    (unitsCarrierLinearEquiv (R := R) e).toLinearMap.comp ((galUnitsOfCoeff R k E).ρ g) =
      ((galUnitsOfCoeff R k F).ρ ((AlgEquiv.autCongr e) g)).comp
        (unitsCarrierLinearEquiv (R := R) e).toLinearMap := by
  apply LinearMap.ext
  intro x
  change (unitsCarrierLinearEquiv (R := R) e) (((galUnitsOfCoeff R k E).ρ g) x) =
    (galUnitsOfCoeff R k F).ρ ((AlgEquiv.autCongr e) g) (unitsCarrierLinearEquiv (R := R) e x)
  apply Additive.toMul.injective
  apply Units.ext
  change e (g (((show Additive Eˣ from x).toMul : Eˣ) : E)) =
    e (g (e.symm (e (((show Additive Eˣ from x).toMul : Eˣ) : E))))
  rw [e.symm_apply_apply]

/-- The ordinary degree-two cohomology isomorphism induced by an algebra equivalence, with its
coefficient equivalence built on representation-owned carriers. -/
private noncomputable def unitsGroupIsoLiteral
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) (n : ℕ) :
    groupCohomology (galUnitsOfCoeff R k E) n ≅ groupCohomology (galUnitsOfCoeff R k F) n :=
  groupCohomology.mapIso (AlgEquiv.autCongr e)
    (unitsCarrierLinearEquiv (R := R) e)
    (unitsCarrierLinearEquiv_intertwines e) n

/-- The coefficient morphism underlying transport of unit representations across an algebra
equivalence. -/
private noncomputable def unitsCarrierHom
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) :
    Rep.res (AlgEquiv.autCongr e).symm.toMonoidHom (galUnitsOfCoeff R k E) ⟶
      galUnitsOfCoeff R k F :=
  Rep.ofHom
    { toLinearMap := (unitsCarrierLinearEquiv (R := R) e).toLinearMap
      isIntertwining' := by
        intro g
        have h := unitsCarrierLinearEquiv_intertwines (R := R) e
          ((AlgEquiv.autCongr e).symm g)
        rw [(AlgEquiv.autCongr e).apply_symm_apply g] at h
        exact h }

/-- The forward ordinary cohomology isomorphism across a field equivalence is its literal
representation-owned cohomology map. -/
private theorem unitsGroupIsoLiteral_hom
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) (n : ℕ) :
    (unitsGroupIsoLiteral (R := R) e n).hom =
      groupCohomology.map
        (AlgEquiv.autCongr e).symm.toMonoidHom (unitsCarrierHom (R := R) e) n := by
  dsimp only [unitsGroupIsoLiteral]
  rw [groupCohomology.mapIso_hom]
  apply groupCohomology.map_congr rfl
  rfl

/-- Transport unit-valued degree-two Tate cohomology across an algebra equivalence. -/
private noncomputable def tateTwoUnitsCongr
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) :
    tateCohomology (galUnitsOfCoeff R k E) 2 ≅ tateCohomology (galUnitsOfCoeff R k F) 2 :=
  (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k E) ≪≫
    unitsGroupIsoLiteral e 2 ≪≫
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k F)).symm

/-- Algebra-equivalence transport followed by the positive-degree comparison is the literal
ordinary group-cohomology isomorphism. -/
private theorem tateTwoUnitsCongr_toGroup
    {R : Type u} [CommRing R] [IsIntegerCoeffRing R] {k E F : Type u}
    [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [FiniteDimensional k E] [FiniteDimensional k F]
    (e : E ≃ₐ[k] F) :
    (tateTwoUnitsCongr (R := R) e).hom ≫
        ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k F)).hom =
      ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k E)).hom ≫
        (unitsGroupIsoLiteral e 2).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k F)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k F)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- An intermediate field bundled with the instances determining its finite Galois cohomology
objects. -/
private structure GaloisIntermediateFieldData
    (k M : Type u) [Field k] [Field M] [Algebra k M] where
  E : IntermediateField k M
  finiteDimensional : FiniteDimensional k E
  isGalois : IsGalois k E

/-- The Tate-cohomology object of a bundled finite Galois intermediate field. -/
private noncomputable def packagedTateObject
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    (P : GaloisIntermediateFieldData k M) : ModuleCat R := by
  letI : FiniteDimensional k P.E := P.finiteDimensional
  letI : IsGalois k P.E := P.isGalois
  exact tateCohomology (galUnitsOfCoeff R k P.E) 2

/-- The ordinary group-cohomology object of a bundled finite Galois intermediate field. -/
private noncomputable def packagedGroupObject
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    (P : GaloisIntermediateFieldData k M) : ModuleCat R := by
  letI : FiniteDimensional k P.E := P.finiteDimensional
  letI : IsGalois k P.E := P.isGalois
  exact (groupCohomology.functor R (P.E ≃ₐ[k] P.E) 2).obj (galUnitsOfCoeff R k P.E)

/-- The positive-degree comparison of a bundled finite Galois intermediate field. -/
private noncomputable def packagedComparison
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    (P : GaloisIntermediateFieldData k M) :
    packagedTateObject R P ⟶ packagedGroupObject R P := by
  letI : FiniteDimensional k P.E := P.finiteDimensional
  letI : IsGalois k P.E := P.isGalois
  exact ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k P.E)).hom

/-- The positive-degree comparison commutes with dependent transport of the bundled field and
its finite Galois instances. -/
private theorem packagedDependentTateComparison
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    (P Q : GaloisIntermediateFieldData k M) (h : P = Q) :
    (eqToIso (congrArg (packagedTateObject R) h)).inv ≫ packagedComparison R P =
      packagedComparison R Q ≫
        (eqToIso (congrArg (packagedGroupObject R) h)).inv := by
  subst Q
  simp

/-- Equality of intermediate fields lifts to the bundled finite Galois data; its proof-valued
instance fields are irrelevant. -/
private theorem galoisIntermediateFieldData_eq
    {k M : Type u} [Field k] [Field M] [Algebra k M]
    (F E : IntermediateField k M)
    [FiniteDimensional k F] [IsGalois k F]
    [FiniteDimensional k E] [IsGalois k E]
    (h : F = E) :
    ({ E := F
       finiteDimensional := (inferInstance : FiniteDimensional k F)
       isGalois := (inferInstance : IsGalois k F) } :
      GaloisIntermediateFieldData k M) =
    { E := E
      finiteDimensional := (inferInstance : FiniteDimensional k E)
      isGalois := (inferInstance : IsGalois k E) } := by
  subst E
  congr

/-- The inverse comparison, a representation isomorphism, and the forward comparison collapse
to the corresponding ordinary group-cohomology map. -/
private theorem tateComparison_inv_map_hom
    {R G : Type u} [CommRing R] [Group G] [Fintype G] {A B : Rep R G} (e : A ≅ B) :
    ((TateCohomology.isoGroupCohomology 2).app B).inv ≫
        (tateCohomologyFunctor 2).map e.inv ≫
        ((TateCohomology.isoGroupCohomology 2).app A).hom =
      (groupCohomology.functor R G 2).map e.inv := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((TateCohomology.isoGroupCohomology 2).app A).hom
      ((tateCohomologyFunctor 2).map e.inv
        (((TateCohomology.isoGroupCohomology 2).app B).inv x)) =
    (groupCohomology.functor R G 2).map e.inv x
  calc
    _ = (groupCohomology.functor R G 2).map e.inv
        (((TateCohomology.isoGroupCohomology 2).app B).hom
          (((TateCohomology.isoGroupCohomology 2).app B).inv x)) :=
      ConcreteCategory.congr_hom
        ((TateCohomology.isoGroupCohomology 2).hom.naturality e.inv)
        (((TateCohomology.isoGroupCohomology 2).app B).inv x)
    _ = _ := by rw [Iso.inv_hom_id_apply]

/-- Extension of fixed-field units to the top field, equivariant for normal restriction. -/
private noncomputable def fixedFieldUnitsHom
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (E : IntermediateField k M) [FiniteDimensional k E] [IsGalois k E] :
    Rep.res (AlgEquiv.restrictNormalHom E) (galUnitsOfCoeff R k E) ⟶
      galUnitsOfCoeff R k M := by
  let fA : Additive Eˣ →+ Additive Mˣ :=
    MonoidHom.toAdditive (Units.map E.val.toMonoidHom)
  let fL : (galUnitsOfCoeff R k E).V →ₗ[R] (galUnitsOfCoeff R k M).V := coeffAddLinearMap fA
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  change ((AlgEquiv.restrictNormalHom E) g)
      (((show Additive Eˣ from x).toMul : Eˣ) : E) =
    g (((show Additive Eˣ from x).toMul : Eˣ) : E)
  exact AlgEquiv.restrictNormalHom_apply E g _

/-- The literal ordinary cohomology map extending units from a bundled intermediate field to
the ambient finite Galois field. -/
private noncomputable def packagedFixedFieldMap
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (P : GaloisIntermediateFieldData k M) :
    packagedGroupObject R P ⟶
      (groupCohomology.functor R (M ≃ₐ[k] M) 2).obj (galUnitsOfCoeff R k M) := by
  letI : FiniteDimensional k P.E := P.finiteDimensional
  letI : IsGalois k P.E := P.isGalois
  exact groupCohomologyMapLiteral (AlgEquiv.restrictNormalHom P.E)
    (fixedFieldUnitsHom R P.E) 2

/-- The comparison followed by extension of fixed-field units commutes with dependent transport
of the bundled intermediate field and its finite Galois instances. -/
private theorem packagedDependentTateComparison_map
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (P Q : GaloisIntermediateFieldData k M) (h : P = Q) :
    (eqToIso (congrArg (packagedTateObject R) h)).inv ≫
        packagedComparison R P ≫ packagedFixedFieldMap R P =
      packagedComparison R Q ≫ packagedFixedFieldMap R Q := by
  subst Q
  simp

/-- The normal-quotient cohomology composite is the literal map induced by restriction of
automorphisms and extension of fixed-field units. -/
private theorem normalQuotientInflationComposite
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (N : Subgroup (M ≃ₐ[k] M)) [N.Normal]
    [Fintype N] [Fintype ((M ≃ₐ[k] M) ⧸ N)] :
    let F := IntermediateField.fixedField N
    let A := galUnitsOfCoeff R k M
    let AF := galUnitsOfCoeff R k F
    let eG := IsGalois.normalAutEquivQuotient N
    let AR := Rep.res eG.toMonoidHom AF
    let normalIso := groupCohomologyResEquivIsoLiteral eG AF 2
    let fixedIso : A.quotientToInvariants N ≅ AR :=
      galUnitsOfCoeff_quotientToInvariantsIso_fixedField N
    normalIso.inv ≫
        (groupCohomology.functor R ((M ≃ₐ[k] M) ⧸ N) 2).map fixedIso.inv ≫
        groupCohomologyInfAppLiteral A N 2 =
      groupCohomologyMapLiteral (AlgEquiv.restrictNormalHom F)
        (fixedFieldUnitsHom R F) 2 := by
  dsimp only
  rw [groupCohomologyResEquivIsoLiteral_inv]
  rw [groupCohomologyFunctorMap_eq_literal]
  rw [groupCohomologyInfAppLiteral_eq_mapLiteral]
  rw [← groupCohomologyMapLiteral_comp,
    ← groupCohomologyMapLiteral_comp]
  apply groupCohomologyMapLiteral_congr
  · apply MonoidHom.ext
    intro g
    exact IsGalois.normalAutEquivQuotient_apply N g
  · apply LinearMap.ext
    intro x
    rfl

/-- Identify quotient-action Tate cohomology with fixed-field unit cohomology. -/
private noncomputable def tateTwoQuotientFixedFieldIso
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (N : Subgroup (M ≃ₐ[k] M)) [N.Normal]
    [Fintype N] [Fintype ((M ≃ₐ[k] M) ⧸ N)] :
    tateCohomology ((galUnitsOfCoeff R k M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k (IntermediateField.fixedField N)) 2 := by
  let F := IntermediateField.fixedField N
  let eG := IsGalois.normalAutEquivQuotient N
  let AF := galUnitsOfCoeff R k F
  let AR := Rep.res eG.toMonoidHom AF
  let normalIso := groupCohomologyResEquivIsoLiteral eG AF 2
  let fixedIso : (galUnitsOfCoeff R k M).quotientToInvariants N ≅ AR :=
    galUnitsOfCoeff_quotientToInvariantsIso_fixedField N
  exact
    (tateCohomologyFunctor (R := R) (G := (M ≃ₐ[k] M) ⧸ N) 2).mapIso fixedIso ≪≫
      (TateCohomology.isoGroupCohomology 2).app AR ≪≫
      normalIso ≪≫
      ((TateCohomology.isoGroupCohomology 2).app AF).symm

/-- The inverse quotient-to-fixed-field Tate isomorphism followed by the comparison is the
literal normal group isomorphism followed by the quotient-coefficient map. -/
private theorem tateTwoQuotientFixedFieldIso_inv_comparison
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (N : Subgroup (M ≃ₐ[k] M)) [N.Normal]
    [Fintype N] [Fintype ((M ≃ₐ[k] M) ⧸ N)] :
    let AF := galUnitsOfCoeff R k (IntermediateField.fixedField N)
    let eG := IsGalois.normalAutEquivQuotient N
    let repIso := galUnitsOfCoeff_quotientToInvariantsIso_fixedField (R := R) N
    (tateTwoQuotientFixedFieldIso R N).inv ≫
        ((TateCohomology.isoGroupCohomology 2).app
          ((galUnitsOfCoeff R k M).quotientToInvariants N)).hom =
      ((TateCohomology.isoGroupCohomology 2).app AF).hom ≫
        (groupCohomologyResEquivIsoLiteral eG AF 2).inv ≫
        (groupCohomology.functor R ((M ≃ₐ[k] M) ⧸ N) 2).map repIso.inv := by
  simp only [tateTwoQuotientFixedFieldIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Category.assoc]
  rw [tateComparison_inv_map_hom]

/-- The inverse quotient-to-fixed-field transport followed by ordinary inflation is the
fixed-field unit-extension map after the positive-degree comparison. -/
private theorem tateTwoQuotientFixedFieldIso_inv_inf_toGroup
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (N : Subgroup (M ≃ₐ[k] M)) [N.Normal]
    [Fintype N] [Fintype ((M ≃ₐ[k] M) ⧸ N)] :
    let F := IntermediateField.fixedField N
    let A := galUnitsOfCoeff R k M
    let AF := galUnitsOfCoeff R k F
    (tateTwoQuotientFixedFieldIso R N).inv ≫
        ((TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N)).hom ≫
        groupCohomologyInfAppLiteral A N 2 =
      ((TateCohomology.isoGroupCohomology 2).app AF).hom ≫
        groupCohomologyMapLiteral (AlgEquiv.restrictNormalHom F)
          (fixedFieldUnitsHom R F) 2 := by
  dsimp only
  rw [← Category.assoc, tateTwoQuotientFixedFieldIso_inv_comparison]
  simp only [Category.assoc]
  rw [normalQuotientInflationComposite]

/-- Inflate degree-two unit cohomology from an intermediate field to a finite Galois overfield. -/
private noncomputable def tateInfH2IntermediateField
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (E : IntermediateField k M) [FiniteDimensional k E] [IsGalois k E] :
    ↥(tateCohomology (galUnitsOfCoeff R k E) 2) →+
      ↥(tateCohomology (galUnitsOfCoeff R k M) 2) := by
  let N := E.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((M ≃ₐ[k] M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = E :=
    IsGalois.fixedField_fixingSubgroup E
  let fixedData : GaloisIntermediateFieldData k M :=
    { E := IntermediateField.fixedField N
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let fieldData : GaloisIntermediateFieldData k M :=
    { E := E
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  have hData : fixedData = fieldData :=
    galoisIntermediateFieldData_eq _ _ hfixed
  let hT := congrArg (packagedTateObject R) hData
  let eQ : tateCohomology ((galUnitsOfCoeff R k M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k E) 2 :=
    tateTwoQuotientFixedFieldIso R N ≪≫ eqToIso hT
  exact (eQ.inv ≫ tateInfH2 (galUnitsOfCoeff R k M) N).hom.toAddMonoidHom

/-- Identify the quotient invariants of a trivial integral representation with the corresponding
trivial representation after changing the quotient group by an equivalence. -/
private noncomputable def tateTwoTrivialQuotientIso
    {R G Q : Type u} [CommRing R] [Group G] [Group Q] [Fintype G] [Fintype Q]
    (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (eG : (G ⧸ N) ≃* Q) :
    tateCohomology ((Rep.trivial R G Mo).quotientToInvariants N) 2 ≅
      tateCohomology (Rep.trivial R Q Mo) 2 :=
  let eA : ((Rep.trivial R G Mo).quotientToInvariants N) ≃ₗ[R]
      (Rep.trivial R Q Mo) :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, by intro g; rfl⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (TateCohomology.isoGroupCohomology 2).app
      ((Rep.trivial R G Mo).quotientToInvariants N) ≪≫
    groupCohomology.mapIso eG eA
      (by intro g; refine QuotientGroup.induction_on g fun g => ?_; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R Q Mo)).symm

/-- Degree-two inflation for trivial integral coefficients along a finite Galois embedding. -/
private noncomputable def tateTwoTrivialInf
    {R : Type u} [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U]
    [FiniteDimensional k V] [IsGalois k U] [IsGalois k V]
    (i : U →ₐ[k] V) :
    ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) Mo) 2) →+
      ↥(tateCohomology (Rep.trivial R (V ≃ₐ[k] V) Mo) 2) := by
  let E := i.fieldRange
  let e : U ≃ₐ[k] E := i.equivFieldRange
  letI : FiniteDimensional k E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois k E := IsGalois.of_algEquiv e
  let N := E.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((V ≃ₐ[k] V) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = E :=
    IsGalois.fixedField_fixingSubgroup E
  let eFix :
      (IntermediateField.fixedField N ≃ₐ[k] IntermediateField.fixedField N) ≃*
        (E ≃ₐ[k] E) := by
    rw [hfixed]
  let eG : ((V ≃ₐ[k] V) ⧸ N) ≃* (U ≃ₐ[k] U) :=
    (IsGalois.normalAutEquivQuotient N).trans
      (eFix.trans (AlgEquiv.autCongr e.symm))
  let eQ := tateTwoTrivialQuotientIso (R := R) Mo N eG
  exact (eQ.inv ≫ tateInfH2
    (Rep.trivial R (V ≃ₐ[k] V) Mo) N).hom.toAddMonoidHom

/-- The fixing subgroup of the image of `U` in `V` is canonically the relative Galois group
`Gal(V/U)`. -/
private noncomputable def relativeAutEquiv
    {k U V : Type*} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    (IsScalarTower.toAlgHom k U V).fieldRange.fixingSubgroup ≃* (V ≃ₐ[U] V) where
  toFun σ :=
    { toRingEquiv := σ.1.toRingEquiv
      commutes' := fun u => by
        simpa using σ.property ⟨algebraMap U V u, ⟨u, rfl⟩⟩ }
  invFun σ :=
    ⟨σ.restrictScalars k, by
      intro x
      obtain ⟨u, hu⟩ := x.property
      change σ (x : V) = x
      rw [← hu]
      exact σ.commutes u⟩
  left_inv σ := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' σ τ := by ext; rfl

/-- A uniformizer has value `-1` for the sign convention of `ordHom`. -/
private theorem ordHom_uniformizer
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : 𝒪[K]} (hπ : Irreducible π) :
    ordHom K (Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  obtain ⟨v, hv⟩ := ordHom_surjective (L := K) (Multiplicative.ofAdd (-1 : ℤ))
  have hvle : valuation K (v : K) ≤ 1 := by
    apply (ordHom_le_one_iff v).mp
    rw [hv]
    exact (show (-1 : ℤ) ≤ 0 by omega)
  let a : 𝒪[K] := ⟨(v : K), (Valuation.mem_integer_iff _ _).mpr hvle⟩
  have ha0 : a ≠ 0 := by
    intro ha
    have : (v : K) = 0 := congrArg Subtype.val ha
    exact Units.ne_zero v this
  obtain ⟨n, w, hw⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  let uπ : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  have hvfactor : v = integerUnitsHom K w * uπ ^ n := by
    apply Units.ext
    change (v : K) = ((w : 𝒪[K]) : K) * (π : K) ^ n
    simpa [a] using congrArg Subtype.val hw
  have hord := congrArg (ordHom K) hvfactor
  rw [map_mul, integerUnits_mem_ker_ord, one_mul, map_pow, hv] at hord
  have hadd := congrArg Multiplicative.toAdd hord
  change (-1 : ℤ) = n • Multiplicative.toAdd (ordHom K uπ) at hadd
  simp only [nsmul_eq_mul] at hadd
  have hn : n = 1 := by
    have hdivZ : (n : ℤ) ∣ (1 : ℤ) := by
      refine ⟨-Multiplicative.toAdd (ordHom K uπ), ?_⟩
      calc
        (1 : ℤ) = -(-1) := by norm_num
        _ = -((n : ℤ) * Multiplicative.toAdd (ordHom K uπ)) :=
          congrArg Neg.neg hadd
        _ = (n : ℤ) * -Multiplicative.toAdd (ordHom K uπ) := by ring
    apply Nat.eq_one_of_dvd_one
    exact Int.ofNat_dvd.mp (by simpa using hdivZ)
  subst n
  apply Multiplicative.toAdd.injective
  simpa [uπ] using hadd.symm

/-- In an unramified tower, the normalized order map commutes strictly with scalar extension. -/
private theorem ordHom_algebraMap_of_unramified
    {K E : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
    (h : IsUnramifiedLocalExt K E) :
    (ordHom E).comp (Units.map (algebraMap K E).toMonoidHom) = ordHom K := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let πE : 𝒪[E] := algebraMap 𝒪[K] 𝒪[E] π
  have hπE : Irreducible πE := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer πE).mpr
    exact (map_uniformizer_span_eq h hπ).symm
  let uπ : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  let uπE : Eˣ := Units.mk0 (πE : E) (by exact_mod_cast hπE.ne_zero)
  have hmap_uπ : Units.map (algebraMap K E).toMonoidHom uπ = uπE := by
    apply Units.ext
    rfl
  have huπ : (ordHom E) (Units.map (algebraMap K E).toMonoidHom uπ) =
      Multiplicative.ofAdd (-1 : ℤ) := by
    rw [hmap_uπ]
    exact ordHom_uniformizer hπE
  have hvle (a b : K) :
      valuation E (algebraMap K E a) ≤ valuation E (algebraMap K E b) ↔
        valuation K a ≤ valuation K b := by
    rw [← Valuation.Compatible.vle_iff_le (v := valuation E)
        (algebraMap K E a) (algebraMap K E b),
      ValuativeExtension.vle_iff_vle (A := K) (B := E),
      Valuation.Compatible.vle_iff_le (v := valuation K) a b]
  have hle (x : Kˣ) :
      valuation E ((Units.map (algebraMap K E).toMonoidHom x : Eˣ) : E) ≤ 1 ↔
        valuation K (x : K) ≤ 1 := by
    simpa using hvle (x : K) 1
  have hge (x : Kˣ) :
      1 ≤ valuation E ((Units.map (algebraMap K E).toMonoidHom x : Eˣ) : E) ↔
        1 ≤ valuation K (x : K) := by
    simpa using hvle 1 (x : K)
  apply monoidHom_int_eq
  · intro z
    refine ⟨uπ ^ (-Multiplicative.toAdd z), ?_⟩
    simp only [MonoidHom.comp_apply, map_zpow, huπ]
    apply Multiplicative.toAdd.injective
    simp
  · exact ordHom_surjective
  · intro x
    rw [MonoidHom.comp_apply, ordHom_eq_one_iff_val, ordHom_eq_one_iff_val]
    constructor
    · intro hx
      exact le_antisymm ((hle x).mp (le_of_eq hx)) ((hge x).mp (le_of_eq hx.symm))
    · intro hx
      exact le_antisymm ((hle x).mpr (le_of_eq hx)) ((hge x).mpr (le_of_eq hx.symm))
  · intro x
    rw [MonoidHom.comp_apply, ordHom_le_one_iff, ordHom_le_one_iff]
    exact hle x

/-- The concrete unit-coefficient morphism attached to a field embedding, over an arbitrary
integer coefficient ring. -/
noncomputable def towerUnitsHomOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) :
    Rep.res (towerAutHom i) (galUnitsOfCoeff R k U) ⟶ galUnitsOfCoeff R k V := by
  let E := i.fieldRange
  let e : U ≃ₐ[k] E := i.equivFieldRange
  letI : FiniteDimensional k E :=
    FiniteDimensional.of_injective e.symm.toLinearMap (by
      intro x y h
      exact e.symm.injective h)
  letI : IsGalois k E := IsGalois.of_algEquiv e
  let fA : Additive Uˣ →+ Additive Vˣ :=
    MonoidHom.toAdditive (Units.map i.toMonoidHom)
  let fL : (galUnitsOfCoeff R k U) →ₗ[R] (galUnitsOfCoeff R k V) := coeffAddLinearMap fA
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  change i ((towerAutHom i g) (((show Additive Uˣ from x).toMul : Uˣ) : U)) =
    g (i (((show Additive Uˣ from x).toMul : Uˣ) : U))
  simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.autCongr_apply]
  change ((i.equivFieldRange
      (i.equivFieldRange.symm
        ((AlgEquiv.restrictNormalHom i.fieldRange g)
          (i.equivFieldRange (((show Additive Uˣ from x).toMul : Uˣ) : U)))) :
        i.fieldRange) : V) = _
  rw [i.equivFieldRange.apply_symm_apply]
  exact AlgEquiv.restrictNormalHom_apply i.fieldRange g
    (i.equivFieldRange (((show Additive Uˣ from x).toMul : Uˣ) : U))

/-- The concrete unit-coefficient morphism attached to a field embedding. -/
noncomputable def towerUnitsHom
    {k U V : Type} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) :
    Rep.res (towerAutHom i) (galUnits k U) ⟶ galUnits k V :=
  towerUnitsHomOfCoeff ℤ i

/-- Transport across an embedding's field range followed by fixed-field inflation is the
ordinary cohomology map attached directly to the embedding. -/
private theorem fieldRangeInflationMap_eq_towerMap
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U M : Type u} [Field k] [Field U] [Field M]
    [Algebra k U] [Algebra k M]
    [FiniteDimensional k U] [IsGalois k U]
    [FiniteDimensional k M] [IsGalois k M]
    (i : U →ₐ[k] M) :
    let E := i.fieldRange
    let e : U ≃ₐ[k] E := i.equivFieldRange
    letI : FiniteDimensional k E :=
      FiniteDimensional.of_injective e.symm.toLinearMap (by
        intro x y h
        exact e.symm.injective h)
    letI : IsGalois k E := IsGalois.of_algEquiv e
    (unitsGroupIsoLiteral (R := R) e 2).hom ≫
        groupCohomology.map (AlgEquiv.restrictNormalHom E)
          (fixedFieldUnitsHom R E) 2 =
      groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2 := by
  dsimp only
  rw [unitsGroupIsoLiteral_hom]
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro g
    rfl
  · apply LinearMap.ext
    intro x
    rfl

/-- The concrete trivial-integral coefficient morphism attached to a field embedding. -/
private noncomputable def towerOrdHomOfCoeff
    {R : Type u} [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) :
    Rep.res (towerAutHom i) (Rep.trivial R (U ≃ₐ[k] U) Mo) ⟶
      Rep.trivial R (V ≃ₐ[k] V) Mo := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- The concrete trivial-integral coefficient morphism attached to a field embedding. -/
private noncomputable def towerOrdHom
    {k U V : Type} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [FiniteDimensional k U] [IsGalois k U]
    (i : U →ₐ[k] V) :
    Rep.res (towerAutHom i)
        (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ) :=
  towerOrdHomOfCoeff (R := ℤ) (ULift.{0} ℤ) i

/-- Inclusion of the relative Galois group into the base Galois group. -/
private def relativeInclusionHom
    {k U V : Type*} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    (V ≃ₐ[U] V) →* (V ≃ₐ[k] V) :=
  MonoidHom.mk' (fun σ => σ.restrictScalars k) (by intro σ τ; ext; rfl)

/-- Identity on `Vˣ`, viewed as the coefficient morphism for relative restriction. -/
private noncomputable def relativeUnitsHomOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    Rep.res (relativeInclusionHom (k := k) (U := U) (V := V)) (galUnitsOfCoeff R k V) ⟶
      galUnitsOfCoeff R U V := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Identity on `Vˣ`, viewed as the coefficient morphism for relative restriction. -/
private noncomputable def relativeUnitsHom
    {k U V : Type} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    Rep.res (relativeInclusionHom (k := k) (U := U) (V := V)) (galUnits k V) ⟶
      galUnits U V :=
  relativeUnitsHomOfCoeff ℤ (k := k) (U := U) (V := V)

/-- Identity on `ℤ`, viewed as the coefficient morphism for relative restriction. -/
private noncomputable def relativeOrdHomOfCoeff
    {R : Type u} [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    Rep.res (relativeInclusionHom (k := k) (U := U) (V := V))
        (Rep.trivial R (V ≃ₐ[k] V) Mo) ⟶
      Rep.trivial R (V ≃ₐ[U] V) Mo := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Identity on `ℤ`, viewed as the coefficient morphism for relative restriction. -/
private noncomputable def relativeOrdHom
    {k U V : Type} [Field k] [Field U] [Field V]
    [Algebra k U] [Algebra k V] [Algebra U V] [IsScalarTower k U V] :
    Rep.res (relativeInclusionHom (k := k) (U := U) (V := V))
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ) :=
  relativeOrdHomOfCoeff (R := ℤ) (ULift.{0} ℤ) (k := k) (U := U) (V := V)

/-- **Unit-valued inflation in a finite Galois tower.**  This is the concrete positive-degree
group-cohomology map induced by restriction of automorphisms and extension of units. -/
noncomputable def unramifiedTateInfOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) :
    ↥(tateCohomology (galUnitsOfCoeff R k U) 2) →+
      ↥(tateCohomology (galUnitsOfCoeff R k V) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom ≫
    groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k V)).inv).hom.toAddMonoidHom

/-- **Unit-valued inflation in a finite Galois tower.**  This is the concrete positive-degree
group-cohomology map induced by restriction of automorphisms and extension of units. -/
noncomputable def unramifiedTateInf
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) :
    ↥(tateCohomology (galUnits k U) 2) →+
      ↥(tateCohomology (galUnits k V) 2) :=
  unramifiedTateInfOfCoeff ℤ i

/-- **Integral-coefficient inflation in a finite Galois tower.** -/
noncomputable def unramifiedOrdInfOfCoeff
    (R : Type u) [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) :
    ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) Mo) 2) →+
      ↥(tateCohomology (Rep.trivial R (V ≃ₐ[k] V) Mo) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (U ≃ₐ[k] U) Mo)).hom ≫
    groupCohomology.map (towerAutHom i) (towerOrdHomOfCoeff Mo i) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (V ≃ₐ[k] V) Mo)).inv).hom.toAddMonoidHom

/-- **Integral-coefficient inflation in a finite Galois tower.** -/
noncomputable def unramifiedOrdInf
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) :
    ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ)) 2) :=
  unramifiedOrdInfOfCoeff ℤ (ULift.{0} ℤ) i

/-- **Unit-valued restriction in a finite Galois tower.**  This is the concrete positive-degree
group-cohomology map induced by inclusion `Gal(V/U) → Gal(V/k)` and identity on `Vˣ`. -/
noncomputable def unramifiedTateResOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V] :
    ↥(tateCohomology (galUnitsOfCoeff R k V) 2) →+
      ↥(tateCohomology (galUnitsOfCoeff R U V) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)).hom ≫
    groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
      (relativeUnitsHomOfCoeff R (k := k) (U := U) (V := V)) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R U V)).inv).hom.toAddMonoidHom

/-- **Unit-valued restriction in a finite Galois tower.**  This is the concrete positive-degree
group-cohomology map induced by inclusion `Gal(V/U) → Gal(V/k)` and identity on `Vˣ`. -/
noncomputable def unramifiedTateRes
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V] :
    ↥(tateCohomology (galUnits k V) 2) →+
      ↥(tateCohomology (galUnits U V) 2) :=
  unramifiedTateResOfCoeff ℤ (k := k) (U := U) (V := V)

/-- **Integral-coefficient restriction in a finite Galois tower.** -/
noncomputable def unramifiedOrdResOfCoeff
    (R : Type u) [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V] :
    ↥(tateCohomology (Rep.trivial R (V ≃ₐ[k] V) Mo) 2) →+
      ↥(tateCohomology (Rep.trivial R (V ≃ₐ[U] V) Mo) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (V ≃ₐ[k] V) Mo)).hom ≫
    groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
      (relativeOrdHomOfCoeff Mo (k := k) (U := U) (V := V)) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (V ≃ₐ[U] V) Mo)).inv).hom.toAddMonoidHom

/-- **Integral-coefficient restriction in a finite Galois tower.** -/
noncomputable def unramifiedOrdRes
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V] :
    ↥(tateCohomology (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ)) 2) :=
  unramifiedOrdResOfCoeff ℤ (ULift.{0} ℤ) (k := k) (U := U) (V := V)

/-- The chosen dévissage isomorphism has the concrete Tate map induced by `valOrdHom` as its
forward morphism. -/
@[simp]
private theorem tateUnitsOrdIso_hom_eq
    {k L : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    (tateUnitsOrdIso_of_unramified h n).hom =
      (tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[k] L) n).map (valOrdHom k L) := by
  rfl

/-- Naturality of the positive-degree Tate-to-group-cohomology comparison on elements. -/
private theorem tateComparison_naturality_apply
    {R G : Type u} [CommRing R] [Group G] [Fintype G]
    {A B : Rep R G} (φ : A ⟶ B) (x : ↥(tateCohomology A 2)) :
    ((TateCohomology.isoGroupCohomology 2).app B).hom
        ((tateCohomologyFunctor 2).map φ x) =
      (groupCohomology.functor R G 2).map φ
        (((TateCohomology.isoGroupCohomology 2).app A).hom x) := by
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x

/-- Applying the positive-degree comparison after concrete unit inflation gives the corresponding
ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedTateInf_toGroupOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) (x : ↥(tateCohomology (galUnitsOfCoeff R k U) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)).hom
        (unramifiedTateInfOfCoeff R i x) =
      groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying the positive-degree comparison after concrete integral inflation gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedOrdInf_toGroupOfCoeff
    (R : Type u) [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V)
    (x : ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) Mo) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (V ≃ₐ[k] V) Mo)).hom
        (unramifiedOrdInfOfCoeff R Mo i x) =
      groupCohomology.map (towerAutHom i) (towerOrdHomOfCoeff Mo i) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial R (U ≃ₐ[k] U) Mo)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (V ≃ₐ[k] V) Mo)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (V ≃ₐ[k] V) Mo)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying the positive-degree comparison after concrete unit inflation gives the corresponding
ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedTateInf_toGroup
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V) (x : ↥(tateCohomology (galUnits k U) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits k V)).hom
        (unramifiedTateInf i x) =
      groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom x) :=
  unramifiedTateInf_toGroupOfCoeff ℤ i x

/-- Applying the positive-degree comparison after concrete integral inflation gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedOrdInf_toGroup
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V)
    (x : ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom
        (unramifiedOrdInf i x) =
      groupCohomology.map (towerAutHom i) (towerOrdHom i) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom x) :=
  unramifiedOrdInf_toGroupOfCoeff ℤ (ULift.{0} ℤ) i x

/-- The valuation coefficient morphisms commute with unramified tower extension. -/
private theorem tower_val_commutes
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V)
    (hord : (ordHom V).comp (Units.map i.toMonoidHom) = ordHom U) :
    (Rep.resFunctor (towerAutHom i)).map (valOrdHom k U) ≫ towerOrdHom i =
      towerUnitsHom i ≫ valOrdHom k V := by
  ext x
  change Multiplicative.toAdd (ordHom U (show Additive Uˣ from x).toMul) =
    Multiplicative.toAdd (ordHom V
      (Units.map i.toMonoidHom (show Additive Uˣ from x).toMul))
  exact congrArg Multiplicative.toAdd
    (DFunLike.congr_fun hord (show Additive Uˣ from x).toMul).symm

/-- The valuation coefficient morphisms commute with relative restriction. -/
private theorem relative_val_commutes
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V] :
    (Rep.resFunctor (relativeInclusionHom (k := k) (U := U) (V := V))).map
        (valOrdHom k V) ≫ relativeOrdHom (k := k) (U := U) (V := V) =
      relativeUnitsHom (k := k) (U := U) (V := V) ≫ valOrdHom U V := by
  ext x
  rfl

/-- Applying the positive-degree comparison after concrete unit restriction gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedTateRes_toGroupOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (x : ↥(tateCohomology (galUnitsOfCoeff R k V) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R U V)).hom
        (unramifiedTateResOfCoeff R (k := k) (U := U) (V := V) x) =
      groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
        (relativeUnitsHomOfCoeff R (k := k) (U := U) (V := V)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R U V)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R U V)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying the positive-degree comparison after concrete integral restriction gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedOrdRes_toGroupOfCoeff
    (R : Type u) [CommRing R] (Mo : Type u) [AddCommGroup Mo] [Module R Mo]
    {k U V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (x : ↥(tateCohomology (Rep.trivial R (V ≃ₐ[k] V) Mo) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (V ≃ₐ[U] V) Mo)).hom
        (unramifiedOrdResOfCoeff R Mo (k := k) (U := U) (V := V) x) =
      groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
        (relativeOrdHomOfCoeff Mo (k := k) (U := U) (V := V)) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial R (V ≃ₐ[k] V) Mo)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (V ≃ₐ[U] V) Mo)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (V ≃ₐ[U] V) Mo)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying the positive-degree comparison after concrete unit restriction gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedTateRes_toGroup
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (x : ↥(tateCohomology (galUnits k V) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits U V)).hom
        (unramifiedTateRes (k := k) (U := U) (V := V) x) =
      groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
        (relativeUnitsHom (k := k) (U := U) (V := V)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k V)).hom x) :=
  unramifiedTateRes_toGroupOfCoeff ℤ (k := k) (U := U) (V := V) x

/-- Applying the positive-degree comparison after concrete integral restriction gives the
corresponding ordinary group-cohomology map. -/
@[simp]
private theorem unramifiedOrdRes_toGroup
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (x : ↥(tateCohomology
      (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ))).hom
        (unramifiedOrdRes (k := k) (U := U) (V := V) x) =
      groupCohomology.map (relativeInclusionHom (k := k) (U := U) (V := V))
        (relativeOrdHom (k := k) (U := U) (V := V)) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom x) :=
  unramifiedOrdRes_toGroupOfCoeff ℤ (ULift.{0} ℤ) (k := k) (U := U) (V := V) x

/-- **Naturality of the canonical valuation isomorphism.**  In an unramified tower, the
normalized order map commutes strictly with scalar extension; the concrete inflation and
restriction maps therefore intertwine the canonical dévissage isomorphisms. -/
theorem tateUnitsOrdIso_naturality
    {k U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U]
    [ValuativeExtension k U]
    {V : Type}
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U)
    (hV : IsUnramifiedLocalExt k V)
    (hVU : IsUnramifiedLocalExt U V) :
    (tateUnitsOrdIso_of_unramified hV 2).hom.hom.toAddMonoidHom.comp
        (unramifiedTateInf (IsScalarTower.toAlgHom k U V)) =
        (unramifiedOrdInf (IsScalarTower.toAlgHom k U V)).comp
          (tateUnitsOrdIso_of_unramified hU 2).hom.hom.toAddMonoidHom ∧
      (tateUnitsOrdIso_of_unramified (k := U) hVU 2).hom.hom.toAddMonoidHom.comp
          (unramifiedTateRes (k := k) (U := U) (V := V)) =
        (unramifiedOrdRes (k := k) (U := U) (V := V)).comp
          (tateUnitsOrdIso_of_unramified hV 2).hom.hom.toAddMonoidHom := by
  let i := IsScalarTower.toAlgHom k U V
  have hord : (ordHom V).comp (Units.map i.toMonoidHom) = ordHom U := by
    simpa [i] using ordHom_algebraMap_of_unramified hVU
  constructor
  · rw [tateUnitsOrdIso_hom_eq, tateUnitsOrdIso_hom_eq]
    have hmaps :
        groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2 ≫
            groupCohomology.map (MonoidHom.id _) (valOrdHom k V) 2 =
          groupCohomology.map (MonoidHom.id _) (valOrdHom k U) 2 ≫
            groupCohomology.map (towerAutHom i) (towerOrdHom i) 2 := by
      rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
      apply groupCohomology.map_congr
      · ext g
        rfl
      · simpa using congrArg (fun f => f.hom.toLinearMap)
          (tower_val_commutes i hord).symm
    apply AddMonoidHom.ext
    intro x
    apply (ModuleCat.mono_iff_injective ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom).mp inferInstance
    simp only [AddMonoidHom.comp_apply]
    change ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom
          ((tateCohomologyFunctor 2).map (valOrdHom k V)
            (unramifiedTateInf i x)) =
      ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom
          (unramifiedOrdInf i ((tateCohomologyFunctor 2).map (valOrdHom k U) x))
    rw [tateComparison_naturality_apply, unramifiedTateInf_toGroup,
      unramifiedOrdInf_toGroup, tateComparison_naturality_apply]
    exact ConcreteCategory.congr_hom hmaps
      (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom x)
  · rw [tateUnitsOrdIso_hom_eq, tateUnitsOrdIso_hom_eq]
    let f := relativeInclusionHom (k := k) (U := U) (V := V)
    have hmaps :
        groupCohomology.map f (relativeUnitsHom (k := k) (U := U) (V := V)) 2 ≫
            groupCohomology.map (MonoidHom.id _) (valOrdHom U V) 2 =
          groupCohomology.map (MonoidHom.id _) (valOrdHom k V) 2 ≫
            groupCohomology.map f (relativeOrdHom (k := k) (U := U) (V := V)) 2 := by
      rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
      apply groupCohomology.map_congr
      · ext g
        rfl
      · simpa [f] using congrArg (fun g => g.hom.toLinearMap)
          (relative_val_commutes (k := k) (U := U) (V := V)).symm
    apply AddMonoidHom.ext
    intro x
    apply (ModuleCat.mono_iff_injective ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ))).hom).mp inferInstance
    simp only [AddMonoidHom.comp_apply]
    change ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ))).hom
          ((tateCohomologyFunctor 2).map (valOrdHom U V)
            (unramifiedTateRes (k := k) (U := U) (V := V) x)) =
      ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[U] V) (ULift.{0} ℤ))).hom
          (unramifiedOrdRes (k := k) (U := U) (V := V)
            ((tateCohomologyFunctor 2).map (valOrdHom k V) x))
    rw [tateComparison_naturality_apply, unramifiedTateRes_toGroup,
      unramifiedOrdRes_toGroup, tateComparison_naturality_apply]
    exact ConcreteCategory.congr_hom hmaps
      (((TateCohomology.isoGroupCohomology 2).app (galUnits k V)).hom x)

/-- Precomposing the first map in an exact pair with an additive equivalence preserves
exactness. -/
private theorem exact_precomp_addEquiv
    {A B C D : Type*} [AddGroup A] [AddGroup B] [AddGroup C] [AddGroup D]
    (e : A ≃+ B) (f : B →+ C) (g : C →+ D) (h : Function.Exact f g) :
    Function.Exact (f.comp e.toAddMonoidHom) g := by
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := (h y).mp hy
    refine ⟨e.symm z, ?_⟩
    simpa using hz
  · rintro ⟨x, rfl⟩
    exact (h (f (e x))).mpr ⟨e x, rfl⟩

/-- The quotient homomorphism `H / (H ∩ N) → G / N` induced by subgroup inclusion. -/
private def resInfQuotientHom
    {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    H ⧸ N.comap H.subtype →* G ⧸ N :=
  QuotientGroup.map (N.comap H.subtype) N H.subtype (by intro x hx; exact hx)

/-- Inclusion from the `N`-invariants to the `(H ∩ N)`-invariants, equivariant for the
quotient homomorphism induced by `H → G`. -/
private noncomputable def resInfInvariantsHom
    {R G : Type u} [CommRing R] [Group G] (A : Rep R G)
    (N H : Subgroup G) [N.Normal] :
    Rep.res (resInfQuotientHom N H) (A.quotientToInvariants N) ⟶
      (Rep.res H.subtype A).quotientToInvariants (N.comap H.subtype) := by
  let K := N.comap H.subtype
  let AN := A.quotientToInvariants N
  let BH := (Rep.res H.subtype A).quotientToInvariants K
  letI : Module R AN := AN.hV2
  letI : Module R BH := BH.hV2
  refine Rep.ofHom ⟨?_, ?_⟩
  · refine
      { toFun := fun x => ⟨x.1, fun g => x.2 ⟨g.1.1, g.2⟩⟩
        map_add' := ?_
        map_smul' := ?_ }
    · intro x y
      rfl
    · intro c x
      rfl
  · intro g
    refine QuotientGroup.induction_on g fun g => ?_
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- Degree-two Tate restriction--inflation base change for a normal subgroup and an arbitrary
subgroup. -/
private noncomputable def tateResInfBaseChange
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (N H : Subgroup G) [N.Normal] [Fintype H]
    [Fintype (G ⧸ N)] :
    let K := N.comap H.subtype
    letI : K.Normal := inferInstance
    letI : Fintype (H ⧸ K) := Fintype.ofFinite _
    ↥(tateCohomology (A.quotientToInvariants N) 2) →+
      ↥(tateCohomology ((Rep.res H.subtype A).quotientToInvariants K) 2) := by
  let K := N.comap H.subtype
  letI : K.Normal := inferInstance
  letI : Fintype (H ⧸ K) := Fintype.ofFinite _
  exact (((TateCohomology.isoGroupCohomology 2).app
      (A.quotientToInvariants N)).hom ≫
    groupCohomology.map (resInfQuotientHom N H) (resInfInvariantsHom A N H) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      ((Rep.res H.subtype A).quotientToInvariants K)).inv).hom.toAddMonoidHom

/-- Applying the positive-degree comparison after Tate inflation recovers ordinary inflation. -/
private theorem tateInfH2_toGroupCohomology
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (x : ↥(tateCohomology (A.quotientToInvariants N) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app A).hom (tateInfH2 A N x) =
      (groupCohomology.infNatTrans R N 2).app A
        (((TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app A).hom
      (((TateCohomology.isoGroupCohomology 2).app A).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app A).inv_hom_id_apply _

/-- Applying the positive-degree comparison after intermediate-field inflation gives the literal
ordinary map induced by normal restriction and extension of fixed-field units. -/
private theorem tateInfH2IntermediateField_toGroup
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] {k M : Type u}
    [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M]
    (E : IntermediateField k M) [FiniteDimensional k E] [IsGalois k E]
    (x : ↑(tateCohomology (galUnitsOfCoeff R k E) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k M)).hom
        (tateInfH2IntermediateField R E x) =
      groupCohomologyMapLiteral (AlgEquiv.restrictNormalHom E)
        (fixedFieldUnitsHom R E) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k E)).hom x) := by
  let N := E.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((M ≃ₐ[k] M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = E :=
    IsGalois.fixedField_fixingSubgroup E
  let fixedData : GaloisIntermediateFieldData k M :=
    { E := IntermediateField.fixedField N
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let fieldData : GaloisIntermediateFieldData k M :=
    { E := E
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  have hData : fixedData = fieldData :=
    galoisIntermediateFieldData_eq _ _ hfixed
  let hT := congrArg (packagedTateObject R) hData
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k M)).hom
      (tateInfH2 (galUnitsOfCoeff R k M) N
        ((tateTwoQuotientFixedFieldIso R N).inv ((eqToIso hT).inv x))) = _
  rw [tateInfH2_toGroupCohomology]
  change groupCohomologyInfAppLiteral (galUnitsOfCoeff R k M) N 2
      (((TateCohomology.isoGroupCohomology 2).app
        ((galUnitsOfCoeff R k M).quotientToInvariants N)).hom
        ((tateTwoQuotientFixedFieldIso R N).inv ((eqToIso hT).inv x))) = _
  have hnormal := ConcreteCategory.congr_hom
    (tateTwoQuotientFixedFieldIso_inv_inf_toGroup R N) ((eqToIso hT).inv x)
  have hdependent := ConcreteCategory.congr_hom
    (packagedDependentTateComparison_map R fixedData fieldData hData) x
  simp only [ConcreteCategory.comp_apply] at hnormal hdependent
  change _ = groupCohomologyMapLiteral (AlgEquiv.restrictNormalHom E)
      (fixedFieldUnitsHom R E) 2
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k E)).hom x) at hdependent
  exact hnormal.trans hdependent

/-- Applying the positive-degree comparison after Tate restriction recovers ordinary
restriction. -/
private theorem tateResH2_toGroupCohomology
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (H : Subgroup G) [Fintype H]
    (x : ↥(tateCohomology A 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (Rep.res H.subtype A)).hom
        (tateResH2 A H x) =
      (groupCohomology.resNatTrans R H.subtype 2).app A
        (((TateCohomology.isoGroupCohomology 2).app A).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res H.subtype A)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.res H.subtype A)).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app
    (Rep.res H.subtype A)).inv_hom_id_apply _

/-- Applying the positive-degree comparison after Tate base change recovers the corresponding
ordinary cohomology map. -/
private theorem tateResInfBaseChange_toGroupCohomology
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (N H : Subgroup G) [N.Normal] [Fintype H]
    [Fintype (G ⧸ N)]
    (x : ↥(tateCohomology (A.quotientToInvariants N) 2)) :
    let K := N.comap H.subtype
    letI : K.Normal := inferInstance
    letI : Fintype (H ⧸ K) := Fintype.ofFinite _
    ((TateCohomology.isoGroupCohomology 2).app
      ((Rep.res H.subtype A).quotientToInvariants K)).hom
        (tateResInfBaseChange A N H x) =
      groupCohomology.map (resInfQuotientHom N H) (resInfInvariantsHom A N H) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N)).hom x) := by
  let K := N.comap H.subtype
  letI : K.Normal := inferInstance
  letI : Fintype (H ⧸ K) := Fintype.ofFinite _
  change ((TateCohomology.isoGroupCohomology 2).app
      ((Rep.res H.subtype A).quotientToInvariants K)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        ((Rep.res H.subtype A).quotientToInvariants K)).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app
    ((Rep.res H.subtype A).quotientToInvariants K)).inv_hom_id_apply _

/-- Ordinary restriction after inflation is base change followed by inflation from the
intersection subgroup. -/
private theorem resInfBaseChange_groupCohomology_commutes
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (N H : Subgroup G) [N.Normal] [Fintype H]
    [Fintype (G ⧸ N)] :
    let K := N.comap H.subtype
    letI : K.Normal := inferInstance
    letI : Fintype (H ⧸ K) := Fintype.ofFinite _
    (groupCohomology.infNatTrans R N 2).app A ≫
        (groupCohomology.resNatTrans R H.subtype 2).app A =
      groupCohomology.map (resInfQuotientHom N H) (resInfInvariantsHom A N H) 2 ≫
        (groupCohomology.infNatTrans R K 2).app (Rep.res H.subtype A) := by
  let K := N.comap H.subtype
  letI : K.Normal := inferInstance
  letI : Fintype (H ⧸ K) := Fintype.ofFinite _
  let AN := A.quotientToInvariants N
  let AH := Rep.res H.subtype A
  let BK := AH.quotientToInvariants K
  letI : Module R A := A.hV2
  letI : Module R AN := AN.hV2
  letI : Module R AH := AH.hV2
  letI : Module R BK := BK.hV2
  dsimp only
  change groupCohomology.map (QuotientGroup.mk' N)
        (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) 2 ≫
      groupCohomology.map H.subtype (𝟙 _) 2 =
    groupCohomology.map (resInfQuotientHom N H) (resInfInvariantsHom A N H) 2 ≫
      groupCohomology.map (QuotientGroup.mk' K)
        (Rep.ofHom (AH.ρ.quotientToInvariants_lift K)) 2
  rw [← groupCohomology.map_comp]
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext h
    rfl
  · rfl

/-- Tate restriction after inflation is base change followed by inflation from the intersection
subgroup. -/
private theorem tateResInfBaseChange_commutes
    {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G)
    (N H : Subgroup G) [N.Normal] [Fintype H]
    [Fintype (G ⧸ N)] :
    let K := N.comap H.subtype
    letI : K.Normal := inferInstance
    letI : Fintype (H ⧸ K) := Fintype.ofFinite _
    (tateResH2 A H).hom.toAddMonoidHom.comp
        (tateInfH2 A N).hom.toAddMonoidHom =
      (tateInfH2 (Rep.res H.subtype A) K).hom.toAddMonoidHom.comp
        (tateResInfBaseChange A N H) := by
  let K := N.comap H.subtype
  letI : K.Normal := inferInstance
  letI : Fintype (H ⧸ K) := Fintype.ofFinite _
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply]
  change (tateResH2 A H) (tateInfH2 A N x) =
    tateInfH2 (Rep.res H.subtype A) K (tateResInfBaseChange A N H x)
  apply (ModuleCat.mono_iff_injective ((TateCohomology.isoGroupCohomology 2).app
    (Rep.res H.subtype A)).hom).mp inferInstance
  rw [tateResH2_toGroupCohomology, tateInfH2_toGroupCohomology,
    tateInfH2_toGroupCohomology, tateResInfBaseChange_toGroupCohomology]
  exact ConcreteCategory.congr_hom (resInfBaseChange_groupCohomology_commutes A N H)
    (((TateCohomology.isoGroupCohomology 2).app
      (A.quotientToInvariants N)).hom x)

/-- The purely field-theoretic half of a common finite Galois compositum of `L/k` and `U/k`:
the overfield together with its tower instances and the generation condition.  Generation is
recorded by algebraic adjoin, so the package does not identify the separately presented fields
with literal intermediate subfields.

No Tate cohomology occurs here, so the three base fields and the compositum live in an arbitrary
common universe. -/
structure SameDegreeUnramifiedCompositumFieldData (k L U : Type u)
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field U] [Algebra k U] [FiniteDimensional k U] where
  /-- A common finite Galois overfield. -/
  M : Type u
  /-- The field structure on the compositum. -/
  [fieldM : Field M]
  /-- The base-field algebra structure on the compositum. -/
  [algebraKM : Algebra k M]
  /-- The inclusion of `L` into the compositum. -/
  [algebraLM : Algebra L M]
  /-- The inclusion of `U` into the compositum. -/
  [algebraUM : Algebra U M]
  /-- Finiteness over the base. -/
  [finiteDimensionalKM : FiniteDimensional k M]
  /-- Finiteness over `L`. -/
  [finiteDimensionalLM : FiniteDimensional L M]
  /-- Finiteness over `U`. -/
  [finiteDimensionalUM : FiniteDimensional U M]
  /-- Compatibility of the `k ⊆ L ⊆ M` algebra tower. -/
  [scalarTowerKLM : IsScalarTower k L M]
  /-- Compatibility of the `k ⊆ U ⊆ M` algebra tower. -/
  [scalarTowerKUM : IsScalarTower k U M]
  /-- Galoisness of the common overfield. -/
  [isGaloisKM : IsGalois k M]
  /-- The images of `L` and `U` generate the compositum over `k`. -/
  compositum : Algebra.adjoin k
    (Set.range (algebraMap L M) ∪ Set.range (algebraMap U M)) = ⊤

/-- A common finite Galois compositum of `L/k` and `U/k`, together with the two degree-two Tate
inflation maps into the cohomology of the compositum.  Generation is recorded by algebraic adjoin,
so the package does not identify the separately presented fields with literal intermediate
subfields.

The two inflation legs pass through `tateCohomology (galUnits _ _) 2`, which ties the coefficient
ring `ℤ : Type 0`, the Galois group and the unit module into a single universe; the base fields
therefore stay at `Type 0` here.  The universe-free field-theoretic content is the parent
structure `SameDegreeUnramifiedCompositumFieldData`, and the universe-free form of the whole
package is `SameDegreeUnramifiedCompositumDataOfCoeff`. -/
structure SameDegreeUnramifiedCompositumData (k L U : Type)
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field U] [Algebra k U] [FiniteDimensional k U]
    extends SameDegreeUnramifiedCompositumFieldData k L U where
  /-- Inflation from the unramified leg. -/
  infU : ↥(tateCohomology (galUnits k U) 2) →+
    ↥(tateCohomology (galUnits k M) 2)
  /-- Inflation from the general leg. -/
  infL : ↥(tateCohomology (galUnits k L) 2) →+
    ↥(tateCohomology (galUnits k M) 2)

/-- A common finite Galois compositum of `L/k` and `U/k` together with its two degree-two Tate
inflation legs, over an arbitrary integer coefficient ring.  This is the universe-free form of
`SameDegreeUnramifiedCompositumData`: the field-theoretic content is inherited from the parent
structure, and the legs are formed in the Tate cohomology of `galUnitsOfCoeff R`. -/
structure SameDegreeUnramifiedCompositumDataOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R] (k L U : Type u)
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field U] [Algebra k U] [FiniteDimensional k U]
    extends SameDegreeUnramifiedCompositumFieldData k L U where
  /-- Inflation from the unramified leg. -/
  infU : ↥(tateCohomology (galUnitsOfCoeff R k U) 2) →+
    ↥(tateCohomology (galUnitsOfCoeff R k M) 2)
  /-- Inflation from the general leg. -/
  infL : ↥(tateCohomology (galUnitsOfCoeff R k L) 2) →+
    ↥(tateCohomology (galUnitsOfCoeff R k M) 2)

section CompositumFieldData

variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Construct the common compositum inside `AlgebraicClosure k`.  The construction works for
arbitrary finite Galois `L/k` and `U/k` over a base field in any universe; the unramifiedness and
equal-degree hypotheses only specify the downstream comparison situation. -/
noncomputable def sameDegreeUnramifiedCompositumFieldData
    (_hU : IsUnramifiedLocalExt k U)
    (_hdegree : Module.finrank k U = Module.finrank k L) :
    SameDegreeUnramifiedCompositumFieldData k L U := by
  let iL : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let iU : U →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let EL : IntermediateField k (AlgebraicClosure k) := iL.fieldRange
  let EU : IntermediateField k (AlgebraicClosure k) := iU.fieldRange
  let M : IntermediateField k (AlgebraicClosure k) := EL ⊔ EU
  let eL : L ≃ₐ[k] EL := iL.equivFieldRange
  let eU : U ≃ₐ[k] EU := iU.equivFieldRange
  let embL : L →ₐ[k] M := (IntermediateField.inclusion le_sup_left).comp eL.toAlgHom
  let embU : U →ₐ[k] M := (IntermediateField.inclusion le_sup_right).comp eU.toAlgHom
  letI : FiniteDimensional k EL :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : FiniteDimensional k EU :=
    FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
  letI : IsGalois k EL := IsGalois.of_algEquiv eL
  letI : IsGalois k EU := IsGalois.of_algEquiv eU
  letI : Algebra L M := embL.toRingHom.toAlgebra
  letI : Algebra U M := embU.toRingHom.toAlgebra
  letI : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k M x = embL (algebraMap k L x)
    exact (embL.commutes x).symm
  letI : IsScalarTower k U M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k M x = embU (algebraMap k U x)
    exact (embU.commutes x).symm
  letI : FiniteDimensional L M := Module.Finite.right k L M
  letI : FiniteDimensional U M := Module.Finite.right k U M
  letI : IsGalois k M := inferInstance
  let EL' : IntermediateField k M := embL.fieldRange
  let EU' : IntermediateField k M := embU.fieldRange
  have hEL' : EL' ⊔ EU' = ⊤ := by
    apply IntermediateField.map_injective M.val
    rw [IntermediateField.map_sup]
    dsimp only [EL', EU']
    rw [AlgHom.map_fieldRange, AlgHom.map_fieldRange,
      ← AlgHom.fieldRange_eq_map M.val]
    have hcompL : M.val.comp embL = iL := by
      ext x
      rfl
    have hcompU : M.val.comp embU = iU := by
      ext x
      rfl
    rw [hcompL, hcompU, IntermediateField.fieldRange_val]
  have hcomp : Algebra.adjoin k
      (Set.range (algebraMap L M) ∪ Set.range (algebraMap U M)) = ⊤ := by
    rw [Algebra.adjoin_union]
    change Algebra.adjoin k (Set.range embL) ⊔
      Algebra.adjoin k (Set.range embU) = ⊤
    rw [show Algebra.adjoin k (Set.range embL) = EL'.toSubalgebra by
      simpa [EL'] using Algebra.adjoin_eq EL'.toSubalgebra,
      show Algebra.adjoin k (Set.range embU) = EU'.toSubalgebra by
      simpa [EU'] using Algebra.adjoin_eq EU'.toSubalgebra,
      ← IntermediateField.sup_toSubalgebra_of_left EL' EU', hEL']
    rfl
  exact
    { M := M
      compositum := hcomp }

end CompositumFieldData

section CompositumOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Construct the common compositum inside `AlgebraicClosure k` and equip it with the two genuine
inflation maps.  The construction works for arbitrary finite Galois `L/k` and `U/k`; the
unramifiedness and equal-degree hypotheses specify the downstream comparison situation. -/
noncomputable def sameDegreeUnramifiedCompositumOfCoeff
    (_hU : IsUnramifiedLocalExt k U)
    (_hdegree : Module.finrank k U = Module.finrank k L) :
    SameDegreeUnramifiedCompositumDataOfCoeff R k L U := by
  let F := sameDegreeUnramifiedCompositumFieldData _hU _hdegree
  letI : Field F.M := F.fieldM
  letI : Algebra k F.M := F.algebraKM
  letI : Algebra L F.M := F.algebraLM
  letI : Algebra U F.M := F.algebraUM
  letI : FiniteDimensional k F.M := F.finiteDimensionalKM
  letI : IsScalarTower k L F.M := F.scalarTowerKLM
  letI : IsScalarTower k U F.M := F.scalarTowerKUM
  letI : IsGalois k F.M := F.isGaloisKM
  let embL : L →ₐ[k] F.M := IsScalarTower.toAlgHom k L F.M
  let embU : U →ₐ[k] F.M := IsScalarTower.toAlgHom k U F.M
  let EL' : IntermediateField k F.M := embL.fieldRange
  let EU' : IntermediateField k F.M := embU.fieldRange
  letI : IsGalois k EL' := IsGalois.of_algEquiv embL.equivFieldRange
  letI : IsGalois k EU' := IsGalois.of_algEquiv embU.equivFieldRange
  let infL' := tateInfH2IntermediateField R EL'
  let infU' := tateInfH2IntermediateField R EU'
  let eHL := tateTwoUnitsCongr (R := R) embL.equivFieldRange
  let eHU := tateTwoUnitsCongr (R := R) embU.equivFieldRange
  exact
    { toSameDegreeUnramifiedCompositumFieldData := F
      infU := infU'.comp eHU.hom.hom.toAddMonoidHom
      infL := infL'.comp eHL.hom.hom.toAddMonoidHom }

/-- Inflation from the unramified leg of the common compositum agrees, after the positive-degree
comparison, with the ordinary cohomology map induced directly by the field embedding. -/
theorem sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    (x : ↑(tateCohomology (galUnitsOfCoeff R k U) 2)) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (D.infU x) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHomOfCoeff R iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k U)).hom x) := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EU := iU.fieldRange
  let eU : U ≃ₐ[k] EU := iU.equivFieldRange
  letI : FiniteDimensional k EU :=
    FiniteDimensional.of_injective eU.symm.toLinearMap (by
      intro a b h
      exact eU.symm.injective h)
  letI : IsGalois k EU := IsGalois.of_algEquiv eU
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
    (tateInfH2IntermediateField R EU ((tateTwoUnitsCongr (R := R) eU).hom x)) = _
  rw [tateInfH2IntermediateField_toGroup]
  have hsource := ConcreteCategory.congr_hom (tateTwoUnitsCongr_toGroup eU) x
  simp only [ConcreteCategory.comp_apply] at hsource
  rw [hsource]
  exact ConcreteCategory.congr_hom
    (fieldRangeInflationMap_eq_towerMap R iU)
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom x)

/-- Inflation from the general leg of the common compositum agrees, after the positive-degree
comparison, with the ordinary cohomology map induced directly by the field embedding. -/
theorem sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    (x : ↑(tateCohomology (galUnitsOfCoeff R k L) 2)) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    let iL := IsScalarTower.toAlgHom k L D.M
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
        (D.infL x) =
      groupCohomology.map (towerAutHom iL) (towerUnitsHomOfCoeff R iL) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R k L)).hom x) := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsGalois k D.M := D.isGaloisKM
  let iL := IsScalarTower.toAlgHom k L D.M
  let EL := iL.fieldRange
  let eL : L ≃ₐ[k] EL := iL.equivFieldRange
  letI : FiniteDimensional k EL :=
    FiniteDimensional.of_injective eL.symm.toLinearMap (by
      intro a b h
      exact eL.symm.injective h)
  letI : IsGalois k EL := IsGalois.of_algEquiv eL
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k D.M)).hom
    (tateInfH2IntermediateField R EL ((tateTwoUnitsCongr (R := R) eL).hom x)) = _
  rw [tateInfH2IntermediateField_toGroup]
  have hsource := ConcreteCategory.congr_hom (tateTwoUnitsCongr_toGroup eL) x
  simp only [ConcreteCategory.comp_apply] at hsource
  rw [hsource]
  exact ConcreteCategory.congr_hom
    (fieldRangeInflationMap_eq_towerMap R iL)
    (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k L)).hom x)

/-- Inflation from the unramified leg of the common compositum is injective. -/
theorem sameDegreeUnramifiedCompositum_infU_injectiveOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    Function.Injective D.infU := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EU := iU.fieldRange
  let eU : U ≃ₐ[k] EU := iU.equivFieldRange
  letI : FiniteDimensional k EU :=
    FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
  letI : IsGalois k EU := IsGalois.of_algEquiv eU
  let N := EU.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = EU :=
    IsGalois.fixedField_fixingSubgroup EU
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EU) 2 :=
    tateTwoQuotientFixedFieldIso R N ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↑(tateCohomology (galUnitsOfCoeff R k U) 2) ≃+
      ↑(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2) :=
    (tateTwoUnitsCongr (R := R) eU).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfU : D.infU =
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  change Function.Injective D.infU
  rw [hinfU]
  exact (tateH2InfRes_unitsOfCoeff R N).1.comp eSource.injective

/-- Inflation from the general leg of the common compositum is injective. -/
theorem sameDegreeUnramifiedCompositum_infL_injectiveOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    Function.Injective D.infL := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsGalois k D.M := D.isGaloisKM
  let iL := IsScalarTower.toAlgHom k L D.M
  let EL := iL.fieldRange
  let eL : L ≃ₐ[k] EL := iL.equivFieldRange
  letI : FiniteDimensional k EL :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : IsGalois k EL := IsGalois.of_algEquiv eL
  let N := EL.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = EL :=
    IsGalois.fixedField_fixingSubgroup EL
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EL) 2 :=
    tateTwoQuotientFixedFieldIso R N ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↑(tateCohomology (galUnitsOfCoeff R k L) 2) ≃+
      ↑(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2) :=
    (tateTwoUnitsCongr (R := R) eL).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfL : D.infL =
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  change Function.Injective D.infL
  rw [hinfL]
  exact (tateH2InfRes_unitsOfCoeff R N).1.comp eSource.injective

/-! ## Restriction--inflation comparison in the common compositum -/

/-- Restriction of the `L`-inflation to the subgroup fixing `U` factors through inflation from
the intersection with the subgroup fixing `L`.  This is the degree-two Tate transport of the
ordinary restriction--inflation base-change square. -/
theorem tateTwo_res_inf_interchangeOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iL := IsScalarTower.toAlgHom k L D.M
    let EL := iL.fieldRange
    let eL : L ≃ₐ[k] EL := iL.equivFieldRange
    letI : FiniteDimensional k EL :=
      FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
    letI : IsGalois k EL := IsGalois.of_algEquiv eL
    let EU := (IsScalarTower.toAlgHom k U D.M).fieldRange
    let NL := EL.fixingSubgroup
    let H := EU.fixingSubgroup
    let K := NL.comap H.subtype
    letI : NL.Normal := inferInstance
    letI : K.Normal := inferInstance
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
    ∃ baseChangeRes : ↥(tateCohomology (galUnitsOfCoeff R k L) 2) →+
        ↥(tateCohomology
          ((Rep.res H.subtype (galUnitsOfCoeff R k D.M)).quotientToInvariants K) 2),
      (tateResH2 (galUnitsOfCoeff R k D.M) H).hom.toAddMonoidHom.comp D.infL =
        (tateInfH2 (Rep.res H.subtype (galUnitsOfCoeff R k D.M)) K).hom.toAddMonoidHom.comp
          baseChangeRes := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iL := IsScalarTower.toAlgHom k L D.M
  let EL := iL.fieldRange
  let eL : L ≃ₐ[k] EL := iL.equivFieldRange
  letI : FiniteDimensional k EL :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : IsGalois k EL := IsGalois.of_algEquiv eL
  let EU := (IsScalarTower.toAlgHom k U D.M).fieldRange
  let NL := EL.fixingSubgroup
  let H := EU.fixingSubgroup
  let K := NL.comap H.subtype
  letI : NL.Normal := inferInstance
  letI : K.Normal := inferInstance
  letI : Fintype NL := Fintype.ofFinite NL
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ NL) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField NL = EL :=
    IsGalois.fixedField_fixingSubgroup EL
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants NL) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EL) 2 :=
    tateTwoQuotientFixedFieldIso R NL ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≃+
      ↥(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants NL) 2) :=
    (tateTwoUnitsCongr (R := R) eL).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfL : D.infL =
      (tateInfH2 (galUnitsOfCoeff R k D.M) NL).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  refine ⟨(tateResInfBaseChange (galUnitsOfCoeff R k D.M) NL H).comp
    eSource.toAddMonoidHom, ?_⟩
  rw [hinfL]
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply]
  change (tateResH2 (galUnitsOfCoeff R k D.M) H)
      (tateInfH2 (galUnitsOfCoeff R k D.M) NL (eSource x)) =
    tateInfH2 (Rep.res H.subtype (galUnitsOfCoeff R k D.M)) K
      (tateResInfBaseChange (galUnitsOfCoeff R k D.M) NL H (eSource x))
  exact DFunLike.congr_fun
    (tateResInfBaseChange_commutes (galUnitsOfCoeff R k D.M) NL H) (eSource x)

/-- Inflation from the unramified leg of the common compositum has image equal to the kernel of
restriction to the subgroup fixing that leg. -/
theorem tateTwo_inf_range_eq_ker_resOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let EU := (IsScalarTower.toAlgHom k U D.M).fieldRange
    let N := EU.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    Set.range D.infU =
      {y | tateResH2 (galUnitsOfCoeff R k D.M) N y = 0} := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EU := iU.fieldRange
  let eU : U ≃ₐ[k] EU := iU.equivFieldRange
  letI : FiniteDimensional k EU :=
    FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
  letI : IsGalois k EU := IsGalois.of_algEquiv eU
  let N := EU.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = EU :=
    IsGalois.fixedField_fixingSubgroup EU
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EU) 2 :=
    tateTwoQuotientFixedFieldIso R N ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↥(tateCohomology (galUnitsOfCoeff R k U) 2) ≃+
      ↥(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2) :=
    (tateTwoUnitsCongr (R := R) eU).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfU : D.infU =
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  have hExact : Function.Exact D.infU (tateResH2 (galUnitsOfCoeff R k D.M) N) := by
    rw [hinfU]
    exact exact_precomp_addEquiv eSource
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom
      (tateResH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom
      (tateH2InfRes_unitsOfCoeff R N).2
  ext y
  exact (hExact y).symm

/-- Inflation from the general leg of the common compositum has image equal to the kernel of
restriction to the subgroup fixing that leg. -/
theorem sameDegreeCompositum_infL_range_eq_ker_resOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    Set.range D.infL =
      {y | tateResH2 (galUnitsOfCoeff R k D.M) N y = 0} := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsGalois k D.M := D.isGaloisKM
  let iL := IsScalarTower.toAlgHom k L D.M
  let EL := iL.fieldRange
  let eL : L ≃ₐ[k] EL := iL.equivFieldRange
  letI : FiniteDimensional k EL :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : IsGalois k EL := IsGalois.of_algEquiv eL
  let N := EL.fixingSubgroup
  letI : N.Normal := inferInstance
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ N) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField N = EL :=
    IsGalois.fixedField_fixingSubgroup EL
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EL) 2 :=
    tateTwoQuotientFixedFieldIso R N ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≃+
      ↥(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants N) 2) :=
    (tateTwoUnitsCongr (R := R) eL).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfL : D.infL =
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  have hExact : Function.Exact D.infL (tateResH2 (galUnitsOfCoeff R k D.M) N) := by
    rw [hinfL]
    exact exact_precomp_addEquiv eSource
      (tateInfH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom
      (tateResH2 (galUnitsOfCoeff R k D.M) N).hom.toAddMonoidHom
      (tateH2InfRes_unitsOfCoeff R N).2
  ext y
  exact (hExact y).symm

/-- Restriction of the unramified inflation to the subgroup fixing `L` factors through inflation
from the intersection with the subgroup fixing `U`. -/
theorem tateTwo_res_infU_interchangeOfCoeff
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    let EU := iU.fieldRange
    let eU : U ≃ₐ[k] EU := iU.equivFieldRange
    letI : FiniteDimensional k EU :=
      FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
    letI : IsGalois k EU := IsGalois.of_algEquiv eU
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let NU := EU.fixingSubgroup
    let H := EL.fixingSubgroup
    let K := NU.comap H.subtype
    letI : NU.Normal := inferInstance
    letI : K.Normal := inferInstance
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
    ∃ baseChangeRes : ↥(tateCohomology (galUnitsOfCoeff R k U) 2) →+
        ↥(tateCohomology
          ((Rep.res H.subtype (galUnitsOfCoeff R k D.M)).quotientToInvariants K) 2),
      (tateResH2 (galUnitsOfCoeff R k D.M) H).hom.toAddMonoidHom.comp D.infU =
        (tateInfH2 (Rep.res H.subtype (galUnitsOfCoeff R k D.M)) K).hom.toAddMonoidHom.comp
          baseChangeRes := by
  let D := sameDegreeUnramifiedCompositumOfCoeff R hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let iU := IsScalarTower.toAlgHom k U D.M
  let EU := iU.fieldRange
  let eU : U ≃ₐ[k] EU := iU.equivFieldRange
  letI : FiniteDimensional k EU :=
    FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
  letI : IsGalois k EU := IsGalois.of_algEquiv eU
  let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
  let NU := EU.fixingSubgroup
  let H := EL.fixingSubgroup
  let K := NU.comap H.subtype
  letI : NU.Normal := inferInstance
  letI : K.Normal := inferInstance
  letI : Fintype NU := Fintype.ofFinite NU
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
  letI : Fintype ((D.M ≃ₐ[k] D.M) ⧸ NU) := Fintype.ofFinite _
  have hfixed : IntermediateField.fixedField NU = EU :=
    IsGalois.fixedField_fixingSubgroup EU
  let eQ : tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants NU) 2 ≅
      tateCohomology (galUnitsOfCoeff R k EU) 2 :=
    tateTwoQuotientFixedFieldIso R NU ≪≫ eqToIso (by rw [hfixed])
  let eSource : ↥(tateCohomology (galUnitsOfCoeff R k U) 2) ≃+
      ↥(tateCohomology ((galUnitsOfCoeff R k D.M).quotientToInvariants NU) 2) :=
    (tateTwoUnitsCongr (R := R) eU).toLinearEquiv.toAddEquiv.trans
      eQ.symm.toLinearEquiv.toAddEquiv
  have hinfU : D.infU =
      (tateInfH2 (galUnitsOfCoeff R k D.M) NU).hom.toAddMonoidHom.comp
        eSource.toAddMonoidHom := by
    rfl
  refine ⟨(tateResInfBaseChange (galUnitsOfCoeff R k D.M) NU H).comp
    eSource.toAddMonoidHom, ?_⟩
  rw [hinfU]
  apply AddMonoidHom.ext
  intro x
  simp only [AddMonoidHom.comp_apply]
  change (tateResH2 (galUnitsOfCoeff R k D.M) H)
      (tateInfH2 (galUnitsOfCoeff R k D.M) NU (eSource x)) =
    tateInfH2 (Rep.res H.subtype (galUnitsOfCoeff R k D.M)) K
      (tateResInfBaseChange (galUnitsOfCoeff R k D.M) NU H (eSource x))
  exact DFunLike.congr_fun
    (tateResInfBaseChange_commutes (galUnitsOfCoeff R k D.M) NU H) (eSource x)

end CompositumOfCoeff

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Construct the common compositum inside `AlgebraicClosure k` and equip it with the two genuine
inflation maps.  The construction works for arbitrary finite Galois `L/k` and `U/k`; the
unramifiedness and equal-degree hypotheses specify the downstream comparison situation. -/
noncomputable def sameDegreeUnramifiedCompositum
    (_hU : IsUnramifiedLocalExt k U)
    (_hdegree : Module.finrank k U = Module.finrank k L) :
    SameDegreeUnramifiedCompositumData k L U :=
  { toSameDegreeUnramifiedCompositumFieldData :=
      (sameDegreeUnramifiedCompositumOfCoeff ℤ _hU
        _hdegree).toSameDegreeUnramifiedCompositumFieldData
    infU := (sameDegreeUnramifiedCompositumOfCoeff ℤ _hU _hdegree).infU
    infL := (sameDegreeUnramifiedCompositumOfCoeff ℤ _hU _hdegree).infL }

/-- Inflation from the unramified leg of the common compositum agrees, after the positive-degree
comparison, with the ordinary cohomology map induced directly by the field embedding. -/
theorem sameDegreeUnramifiedCompositum_infU_toGroup
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    (x : ↑(tateCohomology (galUnits k U) 2)) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (D.infU x) =
      groupCohomology.map (towerAutHom iU) (towerUnitsHom iU) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits k U)).hom x) :=
  sameDegreeUnramifiedCompositum_infU_toGroupOfCoeff ℤ hU hdegree x

/-- Inflation from the general leg of the common compositum agrees, after the positive-degree
comparison, with the ordinary cohomology map induced directly by the field embedding. -/
theorem sameDegreeUnramifiedCompositum_infL_toGroup
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L)
    (x : ↑(tateCohomology (galUnits k L) 2)) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    let iL := IsScalarTower.toAlgHom k L D.M
    ((TateCohomology.isoGroupCohomology 2).app (galUnits k D.M)).hom
        (D.infL x) =
      groupCohomology.map (towerAutHom iL) (towerUnitsHom iL) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits k L)).hom x) :=
  sameDegreeUnramifiedCompositum_infL_toGroupOfCoeff ℤ hU hdegree x

/-- Inflation from the unramified leg of the common compositum is injective. -/
theorem sameDegreeUnramifiedCompositum_infU_injective
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    Function.Injective D.infU :=
  sameDegreeUnramifiedCompositum_infU_injectiveOfCoeff ℤ hU hdegree

/-- Inflation from the general leg of the common compositum is injective. -/
theorem sameDegreeUnramifiedCompositum_infL_injective
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    Function.Injective D.infL :=
  sameDegreeUnramifiedCompositum_infL_injectiveOfCoeff ℤ hU hdegree

/-- Restriction of the `L`-inflation to the subgroup fixing `U` factors through inflation from
the intersection with the subgroup fixing `L`.  This is the degree-two Tate transport of the
ordinary restriction--inflation base-change square. -/
theorem tateTwo_res_inf_interchange
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iL := IsScalarTower.toAlgHom k L D.M
    let EL := iL.fieldRange
    let eL : L ≃ₐ[k] EL := iL.equivFieldRange
    letI : FiniteDimensional k EL :=
      FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
    letI : IsGalois k EL := IsGalois.of_algEquiv eL
    let EU := (IsScalarTower.toAlgHom k U D.M).fieldRange
    let NL := EL.fixingSubgroup
    let H := EU.fixingSubgroup
    let K := NL.comap H.subtype
    letI : NL.Normal := inferInstance
    letI : K.Normal := inferInstance
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
    ∃ baseChangeRes : ↥(tateCohomology (galUnits k L) 2) →+
        ↥(tateCohomology
          ((Rep.res H.subtype (galUnits k D.M)).quotientToInvariants K) 2),
      (tateResH2 (galUnits k D.M) H).hom.toAddMonoidHom.comp D.infL =
        (tateInfH2 (Rep.res H.subtype (galUnits k D.M)) K).hom.toAddMonoidHom.comp
          baseChangeRes :=
  tateTwo_res_inf_interchangeOfCoeff ℤ hU hdegree

/-- Inflation from the unramified leg of the common compositum has image equal to the kernel of
restriction to the subgroup fixing that leg. -/
theorem tateTwo_inf_range_eq_ker_res
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let EU := (IsScalarTower.toAlgHom k U D.M).fieldRange
    let N := EU.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    Set.range D.infU =
      {y | tateResH2 (galUnits k D.M) N y = 0} :=
  tateTwo_inf_range_eq_ker_resOfCoeff ℤ hU hdegree

/-- Inflation from the general leg of the common compositum has image equal to the kernel of
restriction to the subgroup fixing that leg. -/
theorem sameDegreeCompositum_infL_range_eq_ker_res
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let N := EL.fixingSubgroup
    letI : Fintype N := Fintype.ofFinite N
    Set.range D.infL =
      {y | tateResH2 (galUnits k D.M) N y = 0} :=
  sameDegreeCompositum_infL_range_eq_ker_resOfCoeff ℤ hU hdegree

/-- Restriction of the unramified inflation to the subgroup fixing `L` factors through inflation
from the intersection with the subgroup fixing `U`. -/
theorem tateTwo_res_infU_interchange
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : Algebra U D.M := D.algebraUM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsScalarTower k U D.M := D.scalarTowerKUM
    letI : IsGalois k D.M := D.isGaloisKM
    let iU := IsScalarTower.toAlgHom k U D.M
    let EU := iU.fieldRange
    let eU : U ≃ₐ[k] EU := iU.equivFieldRange
    letI : FiniteDimensional k EU :=
      FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
    letI : IsGalois k EU := IsGalois.of_algEquiv eU
    let EL := (IsScalarTower.toAlgHom k L D.M).fieldRange
    let NU := EU.fixingSubgroup
    let H := EL.fixingSubgroup
    let K := NU.comap H.subtype
    letI : NU.Normal := inferInstance
    letI : K.Normal := inferInstance
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
    ∃ baseChangeRes : ↥(tateCohomology (galUnits k U) 2) →+
        ↥(tateCohomology
          ((Rep.res H.subtype (galUnits k D.M)).quotientToInvariants K) 2),
      (tateResH2 (galUnits k D.M) H).hom.toAddMonoidHom.comp D.infU =
        (tateInfH2 (Rep.res H.subtype (galUnits k D.M)) K).hom.toAddMonoidHom.comp
          baseChangeRes :=
  tateTwo_res_infU_interchangeOfCoeff ℤ hU hdegree

end LocalFieldBasics
