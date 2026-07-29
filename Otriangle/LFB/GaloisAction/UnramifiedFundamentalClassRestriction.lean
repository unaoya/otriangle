import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassNaturality
import Otriangle.LFB.Extension.CompositumLocalPackage

/-!
# Cross-base restriction of the explicit unramified fundamental class

This module builds the cross-base unit-coefficient Tate restriction map along
`compositumRestrictionHom` and computes its effect on the explicit Frobenius-normalized
unramified fundamental class.  The exponent cocycle restricts to the scaled exponent cocycle of
the smaller unramified extension, finite Bockstein naturality transports this identity to the
integral degree-two class without any coefficient multiple, and the valuation normalization
contributes exactly the ramification-index multiple on unit coefficients.

## Main results

* `LocalFieldBasics.compositumTateRes`: the cross-base restriction on `Ĥ²` with unit
  coefficients; the same-field specialization `U = W = M` is the fundamental-class
  restriction map used by the keystone theorem.
* `LocalFieldBasics.compositumTateRes_explicitUnramifiedFundamentalClass`: restriction sends the
  explicit unramified fundamental class to the ramification-index multiple of the explicit class
  of the target extension.
-/

open CategoryTheory Rep
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## 局所補助 -/

/-- 係数 modulus の等式に沿った cocycle 輸送の評価。 -/
private theorem castCocycleApply
    {G : Type} [Group G] {n m : ℕ} (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod m))) (g : G) :
    (cast (by rw [h]) c :
      groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) g =
      (ZMod.ringEquivCongr h.symm) (c g) := by
  subst m
  simp

/-- 有限 Bockstein 類は modulus の等式輸送で不変。 -/
private theorem finiteBocksteinClassCast
    {G : Type} [Group G] {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod m))) :
    finiteBocksteinClass G n
        (cast (by rw [h]) c :
          groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) =
      finiteBocksteinClass G m c := by
  subst m
  simp

/-- `ULift ℤ` 上の恒等係数射（群準同型に沿った制限後）。 -/
private noncomputable def crossULiftHom
    {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial ℤ H (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ G (ULift.{0} ℤ) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- 恒等群写像に沿った整→`ULift` 係数射。 -/
private noncomputable def trivialIntULiftResHomId (G : Type) [Group G] :
    Rep.res (MonoidHom.id G) (Rep.trivial ℤ G ℤ) ⟶
      Rep.trivial ℤ G (ULift.{0} ℤ) := by
  refine Rep.ofHom ⟨ULift.moduleEquiv.symm.toLinearMap, ?_⟩
  intro g
  rfl

/-- 恒等群写像の cohomology 写像は係数 functor の写像。 -/
private theorem groupMapIdTrivialIntULiftApply
    (G : Type) [Group G]
    (x : ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ))) :
    groupCohomology.map (MonoidHom.id G) (trivialIntULiftResHomId G) 2 x =
      (groupCohomology.functor ℤ G 2).map (trivialIntULiftIso G).hom x := by
  rfl

/-- 正次数 Tate 比較同型の元ごとの自然性。 -/
private theorem tateComparisonNaturalityApply
    {G : Type} [Group G] [Fintype G]
    {A B : Rep ℤ G} (φ : A ⟶ B) (x : ↑(tateCohomology A 2)) :
    ((TateCohomology.isoGroupCohomology 2).app B).hom
        ((tateCohomologyFunctor 2).map φ x) =
      (groupCohomology.functor ℤ G 2).map φ
        (((TateCohomology.isoGroupCohomology 2).app A).hom x) := by
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x

/-- e 倍恒等係数射は H² 上 e 倍で作用する。 -/
private theorem groupCohomology_map_nsmul_one
    {G : Type} [Group G] (A : Rep ℤ G) (e : ℕ)
    (x : ↑(groupCohomology.H2 A)) :
    groupCohomology.map (MonoidHom.id G) (e • 𝟙 A) 2 x = e • x := by
  have hchain : groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A) =
      e • 𝟙 (groupCohomology.inhomogeneousCochains A) := by
    have h1 : groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A) =
        (groupCohomology.cochainsFunctor ℤ G).map (e • 𝟙 A) := rfl
    rw [h1, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  change (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).map
    (groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A)) x = e • x
  rw [hchain, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-! ## cross-base 不分岐 restriction -/

section Cross

variable {k L U W : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
  [Algebra k W] [FiniteDimensional k W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower k L W] [IsScalarTower k U W]

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [FiniteDimensional U W] in
/-- G2: 指数 cocycle の cross-base 制限は scale + cast。 -/
theorem unramifiedExponentCocycle_compositum_cast
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d)
    (σ : W ≃ₐ[L] W) :
    unramifiedExponentCocycle hU
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ) =
      (ZMod.ringEquivCongr hd)
        (zmodScaleHom (Module.finrank L W) d (unramifiedExponentCocycle hW σ)) := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective
    (unramifiedExponentCocycle hW σ)
  change (z : ZMod (Module.finrank L W)) =
    Multiplicative.toAdd (unramifiedGalZMod hW σ) at hz
  have hσ : σ = (arithFrobenius L W hW) ^ z := by
    apply (unramifiedGalZMod hW).injective
    apply Multiplicative.toAdd.injective
    rw [map_zpow, unramifiedGalZMod_frobenius]
    simpa using hz.symm
  subst hσ
  rw [map_zpow, hfrob]
  change Multiplicative.toAdd
      (unramifiedGalZMod hU ((arithFrobenius k U hU ^ d) ^ z)) = _
  rw [← zpow_natCast, ← zpow_mul, map_zpow, unramifiedGalZMod_frobenius hU]
  have hWfrob : Multiplicative.toAdd
      (unramifiedGalZMod hW ((arithFrobenius L W hW) ^ z)) =
        ((z : ZMod (Module.finrank L W))) := by
    rw [map_zpow, unramifiedGalZMod_frobenius hW]
    simp
  change _ = (ZMod.ringEquivCongr hd)
    (zmodScaleHom (Module.finrank L W) d
      (Multiplicative.toAdd (unramifiedGalZMod hW ((arithFrobenius L W hW) ^ z))))
  rw [hWfrob]
  simp [zmodScaleHom]
  ring_nf

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [FiniteDimensional U W] in
/-- G3: 群 Bockstein 類の cross-base 制限（係数倍は現れない）。 -/
theorem unramifiedBocksteinGroupClass_compositum_restrict
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d) :
    groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (finiteBocksteinResIntHom
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2
        (unramifiedBocksteinGroupClass hU) =
      unramifiedBocksteinGroupClass hW := by
  let n := Module.finrank k U
  let m := Module.finrank L W
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  letI : NeZero n := ⟨Module.finrank_pos.ne'⟩
  letI : NeZero m := ⟨Module.finrank_pos.ne'⟩
  have hdpos : d ≠ 0 := by
    intro hzero
    apply (Module.finrank_pos (R := k) (M := U)).ne'
    rw [← hd, hzero, mul_zero]
  letI : NeZero d := ⟨hdpos⟩
  have hcocycle :
      groupCohomology.mapCocycles₁ φ (finiteBocksteinResModHom φ n)
          (unramifiedExponentCocycle hU) =
        cast (by rw [hd]) (groupCohomology.mapCocycles₁
          (MonoidHom.id (W ≃ₐ[L] W))
          (finiteBocksteinScaleMod (T := ZMod (m * d)) (W ≃ₐ[L] W) m d)
          (unramifiedExponentCocycle hW)) := by
    apply Subtype.ext
    funext σ
    change unramifiedExponentCocycle hU (φ σ) =
      ((cast (by rw [hd]) (groupCohomology.mapCocycles₁
          (MonoidHom.id (W ≃ₐ[L] W))
          (finiteBocksteinScaleMod (T := ZMod (m * d)) (W ≃ₐ[L] W) m d)
          (unramifiedExponentCocycle hW)) :
        groupCohomology.cocycles₁
          (Rep.trivial ℤ (W ≃ₐ[L] W) (ZMod n))) σ)
    rw [castCocycleApply hd.symm]
    change unramifiedExponentCocycle hU (φ σ) =
      (ZMod.ringEquivCongr hd)
        (zmodScaleHom (Module.finrank L W) d (unramifiedExponentCocycle hW σ))
    exact unramifiedExponentCocycle_compositum_cast hU hW hd hfrob σ
  change groupCohomology.map φ (finiteBocksteinResIntHom φ) 2
      (finiteBocksteinClass (U ≃ₐ[k] U) n
        (unramifiedExponentCocycle hU)) = _
  rw [finiteBocksteinClass_map]
  rw [hcocycle, finiteBocksteinClassCast hd.symm]
  rw [← finiteBocksteinClass_scale (W ≃ₐ[L] W) m d]
  rfl

/-- cross-base の整係数 Tate restriction（`ULift ℤ` 係数）。 -/
noncomputable def compositumOrdRes :
    ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ)) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (crossULiftHom
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).inv).hom.toAddMonoidHom

/-- cross-base の units Tate restriction。W = M・U = M の特殊化が要石の写像。 -/
noncomputable def compositumTateRes :
    ↥(tateCohomology (galUnits k U) 2) →+ ↥(tateCohomology (galUnits L W) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (compositumUnitsHom (k := k) (L := L) (U := U) (M := W)) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app (galUnits L W)).inv).hom.toAddMonoidHom

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L] [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W] [FiniteDimensional U W] in
/-- 比較同型を通した `compositumOrdRes` の群 cohomology 表示。 -/
private theorem compositumOrdRes_toGroup
    (x : ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).hom
        (compositumOrdRes (k := k) (L := L) (U := U) (W := W) x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (crossULiftHom
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L] [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W] [FiniteDimensional U W] in
/-- 比較同型を通した `compositumTateRes` の群 cohomology 表示。 -/
theorem compositumTateRes_toGroup
    (x : ↥(tateCohomology (galUnits k U) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits L W)).hom
        (compositumTateRes (k := k) (L := L) (U := U) (W := W) x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (compositumUnitsHom (k := k) (L := L) (U := U) (M := W)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnits L W)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnits L W)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [FiniteDimensional U W] in
/-- G4: 整係数 Bockstein Tate 類の cross-base 制限。 -/
theorem unramifiedBocksteinIntegralClass_compositum_restrict
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d) :
    compositumOrdRes (k := k) (L := L) (U := U) (W := W)
        (unramifiedBocksteinIntegralClass hU) =
      unramifiedBocksteinIntegralClass hW := by
  let GU := U ≃ₐ[k] U
  let GW := W ≃ₐ[L] W
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  let AU := Rep.trivial ℤ GU ℤ
  let AW := Rep.trivial ℤ GW ℤ
  let BU := Rep.trivial ℤ GU (ULift.{0} ℤ)
  let BW := Rep.trivial ℤ GW (ULift.{0} ℤ)
  let tU := trivialIntULiftIso GU
  let tW := trivialIntULiftIso GW
  let eAU := (TateCohomology.isoGroupCohomology 2).app AU
  let eAW := (TateCohomology.isoGroupCohomology 2).app AW
  let eBU := (TateCohomology.isoGroupCohomology 2).app BU
  let eBW := (TateCohomology.isoGroupCohomology 2).app BW
  let cU : ↑((groupCohomology.functor ℤ GU 2).obj AU) :=
    unramifiedBocksteinGroupClass hU
  let cW : ↑((groupCohomology.functor ℤ GW 2).obj AW) :=
    unramifiedBocksteinGroupClass hW
  have hleft := groupCohomology.map_comp (MonoidHom.id GU) φ
    (trivialIntULiftResHomId GU)
    (crossULiftHom φ) 2
  have hright := groupCohomology.map_comp φ (MonoidHom.id GW)
    (finiteBocksteinResIntHom φ) (trivialIntULiftResHomId GW) 2
  have hmiddle :
      groupCohomology.map ((MonoidHom.id GU).comp φ)
          (((Rep.resFunctor φ).map (trivialIntULiftResHomId GU)) ≫
            crossULiftHom φ) 2 =
        groupCohomology.map (φ.comp (MonoidHom.id GW))
          (((Rep.resFunctor (MonoidHom.id GW)).map
            (finiteBocksteinResIntHom φ)) ≫ trivialIntULiftResHomId GW) 2 := by
    apply groupCohomology.map_congr
    · ext g
      rfl
    · rfl
  have hleftApp := ConcreteCategory.congr_hom hleft cU
  have hmiddleApp := ConcreteCategory.congr_hom hmiddle cU
  have hrightApp := ConcreteCategory.congr_hom hright cU
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    at hleftApp hrightApp
  have happ :
      groupCohomology.map φ (crossULiftHom φ) 2
          ((groupCohomology.functor ℤ GU 2).map tU.hom cU) =
        (groupCohomology.functor ℤ GW 2).map tW.hom
          (groupCohomology.map φ (finiteBocksteinResIntHom φ) 2 cU) := by
    rw [← groupMapIdTrivialIntULiftApply,
      ← groupMapIdTrivialIntULiftApply]
    calc
      _ = groupCohomology.map ((MonoidHom.id GU).comp φ)
          (((Rep.resFunctor φ).map (trivialIntULiftResHomId GU)) ≫
            crossULiftHom φ) 2 cU := hleftApp.symm
      _ = groupCohomology.map (φ.comp (MonoidHom.id GW))
          (((Rep.resFunctor (MonoidHom.id GW)).map
            (finiteBocksteinResIntHom φ)) ≫ trivialIntULiftResHomId GW) 2 cU :=
        hmiddleApp
      _ = _ := hrightApp
  apply (ModuleCat.mono_iff_injective eBW.hom).mp inferInstance
  rw [compositumOrdRes_toGroup]
  change groupCohomology.map φ (crossULiftHom φ) 2
      (eBU.hom
        ((tateCohomologyFunctor 2).map tU.hom (eAU.inv cU))) =
    eBW.hom ((tateCohomologyFunctor 2).map tW.hom (eAW.inv cW))
  rw [tateComparisonNaturalityApply,
    tateComparisonNaturalityApply]
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hgroup :
      groupCohomology.map φ (finiteBocksteinResIntHom φ) 2 cU = cW :=
    unramifiedBocksteinGroupClass_compositum_restrict hU hW hd hfrob
  rw [happ, hgroup]

end Cross

/-! ## G5: units 級の cross-base 制限（付値正規化倍率 e つき） -/
section Units

variable {k L U W : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
  [Algebra k W] [FiniteDimensional k W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower k L W] [IsScalarTower k U W]

/-- e 倍を吸収した `ULift ℤ` 係数射。 -/
private noncomputable def crossOrdScaleHom (e : ℕ) :
    Rep.res (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ) :=
  crossULiftHom (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)) ≫
    (e • 𝟙 (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ)))

/-- e 倍つき整係数 cross-base Tate restriction。 -/
private noncomputable def compositumOrdScaleRes (e : ℕ) :
    ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ)) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (crossOrdScaleHom (k := k) (L := L) (U := U) (W := W) e) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).inv).hom.toAddMonoidHom

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L] [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W] [FiniteDimensional U W] in
/-- 比較同型を通した `compositumOrdScaleRes` の群 cohomology 表示。 -/
private theorem compositumOrdScaleRes_toGroup (e : ℕ)
    (x : ↥(tateCohomology (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).hom
        (compositumOrdScaleRes (k := k) (L := L) (U := U) (W := W) e x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (crossOrdScaleHom (k := k) (L := L) (U := U) (W := W) e) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (W ≃ₐ[L] W) (ULift.{0} ℤ))).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [FiniteDimensional U W] in
/-- ord 正方形: 付値射は e 倍係数射と厳密に可換。 -/
private theorem compositum_val_commutes (e : ℕ)
    (hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        (e : ℤ) * Multiplicative.toAdd (ordHom U u)) :
    (Rep.resFunctor
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))).map
          (valOrdHom k U) ≫ crossOrdScaleHom (k := k) (L := L) (U := U) (W := W) e =
      compositumUnitsHom (k := k) (L := L) (U := U) (M := W) ≫ valOrdHom L W := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  refine ULift.ext _ _ ?_
  show e • (Multiplicative.toAdd (ordHom U (Additive.toMul x))) =
    Multiplicative.toAdd (ordHom W
      (Units.map (algebraMap U W).toMonoidHom (Additive.toMul x)))
  rw [hord]
  simp

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W] [FiniteDimensional U W] in
/-- G5: 明示不分岐基本類の cross-base 制限は分岐指数倍。 -/
theorem compositumTateRes_explicitUnramifiedFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] U] [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    [Algebra ℚ_[p] L] [Algebra ℚ_[p] W] [IsScalarTower ℚ_[p] L W]
    [FiniteDimensional ℚ_[p] W] [ValuativeExtension ℚ_[p] W]
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d e : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d)
    (hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        (e : ℤ) * Multiplicative.toAdd (ordHom U u)) :
    compositumTateRes (k := k) (L := L) (U := U) (W := W)
        (explicitUnramifiedFundamentalClass p hU) =
      (e : ℤ) • explicitUnramifiedFundamentalClass p hW := by
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  let GU := U ≃ₐ[k] U
  let GW := W ≃ₐ[L] W
  let BU := Rep.trivial ℤ GU (ULift.{0} ℤ)
  let BW := Rep.trivial ℤ GW (ULift.{0} ℤ)
  let eU := tateUnitsOrdIso p hU 2
  let eW := tateUnitsOrdIso p hW 2
  -- 4 本の合成 2 通りの一致（groupCohomology レベル）
  have hmaps :
      groupCohomology.map φ
          (compositumUnitsHom (k := k) (L := L) (U := U) (M := W)) 2 ≫
          groupCohomology.map (MonoidHom.id GW) (valOrdHom L W) 2 =
        groupCohomology.map (MonoidHom.id GU) (valOrdHom k U) 2 ≫
          groupCohomology.map φ
            (crossOrdScaleHom (k := k) (L := L) (U := U) (W := W) e) 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    apply groupCohomology.map_congr
    · ext g
      rfl
    · have := congrArg (fun f => f.hom.toLinearMap)
        (compositum_val_commutes (k := k) (L := L) (U := U) (W := W) e hord)
      simpa using this.symm
  -- ord 同型との交換（landed .2 の写し）
  have hnat : ∀ x : ↥(tateCohomology (galUnits k U) 2),
      eW.hom (compositumTateRes (k := k) (L := L) (U := U) (W := W) x) =
        compositumOrdScaleRes (k := k) (L := L) (U := U) (W := W) e
          (eU.hom x) := by
    intro x
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app BW).hom).mp inferInstance
    change ((TateCohomology.isoGroupCohomology 2).app BW).hom
        ((tateCohomologyFunctor 2).map (valOrdHom L W)
          (compositumTateRes (k := k) (L := L) (U := U) (W := W) x)) =
      ((TateCohomology.isoGroupCohomology 2).app BW).hom
        (compositumOrdScaleRes (k := k) (L := L) (U := U) (W := W) e
          ((tateCohomologyFunctor 2).map (valOrdHom k U) x))
    rw [tateComparisonNaturalityApply, compositumTateRes_toGroup,
      compositumOrdScaleRes_toGroup, tateComparisonNaturalityApply]
    exact ConcreteCategory.congr_hom hmaps
      (((TateCohomology.isoGroupCohomology 2).app (galUnits k U)).hom x)
  -- scale の抽出
  have hextract : ∀ y : ↥(tateCohomology BU 2),
      compositumOrdScaleRes (k := k) (L := L) (U := U) (W := W) e y =
        (e : ℤ) • compositumOrdRes (k := k) (L := L) (U := U) (W := W) y := by
    intro y
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app BW).hom).mp inferInstance
    rw [map_zsmul, compositumOrdScaleRes_toGroup, compositumOrdRes_toGroup]
    -- crossOrdScaleHom = crossULiftHom ≫ e • 𝟙 の分解
    have hcomp := groupCohomology.map_comp φ (MonoidHom.id GW)
      (crossULiftHom φ) (e • 𝟙 BW) 2
    have hcongr :
        groupCohomology.map (φ.comp (MonoidHom.id GW))
            (((Rep.resFunctor (MonoidHom.id GW)).map (crossULiftHom φ)) ≫
              (e • 𝟙 BW)) 2 =
          groupCohomology.map φ
            (crossOrdScaleHom (k := k) (L := L) (U := U) (W := W) e) 2 := by
      apply groupCohomology.map_congr
      · ext g
        rfl
      · rfl
    have happc := ConcreteCategory.congr_hom
      (hcongr.symm.trans hcomp)
      (((TateCohomology.isoGroupCohomology 2).app BU).hom y)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
      at happc
    rw [happc, groupCohomology_map_nsmul_one]
    simp only [natCast_zsmul]
    rfl
  -- 明示類の ord 像は整係数 Bockstein 類
  have hbU : eU.hom (explicitUnramifiedFundamentalClass p hU) =
      unramifiedBocksteinIntegralClass hU := by
    change eU.hom (eU.inv (unramifiedBocksteinIntegralClass hU)) = _
    rw [Iso.inv_hom_id_apply]
  have hbW : eW.hom (explicitUnramifiedFundamentalClass p hW) =
      unramifiedBocksteinIntegralClass hW := by
    change eW.hom (eW.inv (unramifiedBocksteinIntegralClass hW)) = _
    rw [Iso.inv_hom_id_apply]
  -- 主計算
  apply (ModuleCat.mono_iff_injective eW.hom).mp inferInstance
  rw [map_zsmul, hbW, hnat, hbU, hextract,
    unramifiedBocksteinIntegralClass_compositum_restrict hU hW hd hfrob]

end Units


/-! ## 任意の整数係数環上の cross-base 制限

`tateCohomology` は係数環・群・台加群を一つの universe に押し込めるので、上の宣言は
すべて `Type 0` の基礎体に固定されている。以下の `…OfCoeff` 版は同じ鎖を任意の
`IsIntegerCoeffRing` 上で辿り、したがって任意の universe の基礎体に適用できる。 -/

section CrossOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- 係数 modulus の等式に沿った cocycle 輸送の評価（整数係数環版）。 -/
private theorem castCocycleApplyOfCoeff
    {G : Type u} [Group G] {n m : ℕ} (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial R G (ULift.{u} (ZMod m)))) (g : G) :
    (cast (by rw [h]) c :
      groupCohomology.cocycles₁ (Rep.trivial R G (ULift.{u} (ZMod n)))) g =
      ULift.up ((ZMod.ringEquivCongr h.symm) (c g).down) := by
  subst m
  simp

/-- 有限 Bockstein 類は modulus の等式輸送で不変（整数係数環版）。 -/
private theorem finiteBocksteinClassCastOfCoeff
    {G : Type u} [Group G] {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial R G (ULift.{u} (ZMod m)))) :
    finiteBocksteinClass (R := R) (S := ULift.{u} (ZMod n)) G n
        (cast (by rw [h]) c) =
      finiteBocksteinClass (R := R) (S := ULift.{u} (ZMod m)) G m c := by
  subst m
  simp

/-- `ULift ℤ` 上の恒等係数射（群準同型に沿った制限後、整数係数環版）。 -/
private noncomputable def crossULiftHomOfCoeff
    {G H : Type u} [Group G] [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial R H (ULift.{u} ℤ)) ⟶
      Rep.trivial R G (ULift.{u} ℤ) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- 恒等群写像に沿った係数環→`ULift ℤ` 係数射。 -/
private noncomputable def trivialIntULiftResHomIdOfCoeff (G : Type u) [Group G] :
    Rep.res (MonoidHom.id G) (Rep.trivial R G R) ⟶
      Rep.trivial R G (ULift.{u} ℤ) := by
  refine Rep.ofHom ⟨(uliftIntLinearEquivOfCoeff R).symm.toLinearMap, ?_⟩
  intro g
  rfl

/-- 恒等群写像の cohomology 写像は係数 functor の写像（整数係数環版）。 -/
private theorem groupMapIdTrivialIntULiftApplyOfCoeff
    (G : Type u) [Group G]
    (x : ↑(groupCohomology.H2 (Rep.trivial R G R))) :
    groupCohomology.map (MonoidHom.id G) (trivialIntULiftResHomIdOfCoeff R G) 2 x =
      (groupCohomology.functor R G 2).map (trivialIntULiftIsoOfCoeff R G).hom x := by
  rfl

omit [IsIntegerCoeffRing R] in
/-- 正次数 Tate 比較同型の元ごとの自然性（整数係数環版）。 -/
private theorem tateComparisonNaturalityApplyOfCoeff
    {G : Type u} [Group G] [Fintype G]
    {A B : Rep R G} (φ : A ⟶ B) (x : ↑(tateCohomology A 2)) :
    ((TateCohomology.isoGroupCohomology 2).app B).hom
        ((tateCohomologyFunctor 2).map φ x) =
      (groupCohomology.functor R G 2).map φ
        (((TateCohomology.isoGroupCohomology 2).app A).hom x) := by
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x

omit [IsIntegerCoeffRing R] in
/-- e 倍恒等係数射は H² 上 e 倍で作用する（整数係数環版）。 -/
private theorem groupCohomology_map_nsmul_oneOfCoeff
    {G : Type u} [Group G] (A : Rep R G) (e : ℕ)
    (x : ↑(groupCohomology.H2 A)) :
    groupCohomology.map (MonoidHom.id G) (e • 𝟙 A) 2 x = e • x := by
  have hchain : groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A) =
      e • 𝟙 (groupCohomology.inhomogeneousCochains A) := by
    have h1 : groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A) =
        (groupCohomology.cochainsFunctor R G).map (e • 𝟙 A) := rfl
    rw [h1, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  change (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) 2).map
    (groupCohomology.cochainsMap (MonoidHom.id G) (e • 𝟙 A)) x = e • x
  rw [hchain, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

end CrossOfCoeff

section CrossFieldsOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

variable {k L U W : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Field W] [ValuativeRel W] [TopologicalSpace W] [IsNonarchimedeanLocalField W]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
  [Algebra k W] [FiniteDimensional k W]
  [Algebra L W] [FiniteDimensional L W] [IsGalois L W] [ValuativeExtension L W]
  [Algebra U W] [FiniteDimensional U W]
  [IsScalarTower k L W] [IsScalarTower k U W]

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W]
  [FiniteDimensional U W] in
/-- G2: 指数 cocycle の cross-base 制限は scale + cast（整数係数環版）。 -/
theorem unramifiedExponentCocycle_compositum_castOfCoeff
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d)
    (σ : W ≃ₐ[L] W) :
    unramifiedExponentCocycleOfCoeff R hU
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ) =
      ULift.up ((ZMod.ringEquivCongr hd)
        (zmodScaleHom (Module.finrank L W) d
          ((unramifiedExponentCocycleOfCoeff R hW σ).down))) := by
  apply ULift.ext
  change Multiplicative.toAdd (unramifiedGalZMod hU
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W) σ)) =
    (ZMod.ringEquivCongr hd) (zmodScaleHom (Module.finrank L W) d
      (Multiplicative.toAdd (unramifiedGalZMod hW σ)))
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective
    (Multiplicative.toAdd (unramifiedGalZMod hW σ))
  have hσ : σ = (arithFrobenius L W hW) ^ z := by
    apply (unramifiedGalZMod hW).injective
    apply Multiplicative.toAdd.injective
    rw [map_zpow, unramifiedGalZMod_frobenius]
    simpa using hz.symm
  subst hσ
  rw [map_zpow, hfrob]
  change Multiplicative.toAdd
      (unramifiedGalZMod hU ((arithFrobenius k U hU ^ d) ^ z)) = _
  rw [← zpow_natCast, ← zpow_mul, map_zpow, unramifiedGalZMod_frobenius hU]
  have hWfrob : Multiplicative.toAdd
      (unramifiedGalZMod hW ((arithFrobenius L W hW) ^ z)) =
        ((z : ZMod (Module.finrank L W))) := by
    rw [map_zpow, unramifiedGalZMod_frobenius hW]
    simp
  rw [hWfrob]
  simp [zmodScaleHom]
  ring_nf

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W]
  [FiniteDimensional U W] in
/-- G3: 群 Bockstein 類の cross-base 制限（整数係数環版）。 -/
theorem unramifiedBocksteinGroupClass_compositum_restrictOfCoeff
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d) :
    groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (finiteBocksteinResIntHom (R := R)
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2
        (unramifiedBocksteinGroupClassOfCoeff R hU) =
      unramifiedBocksteinGroupClassOfCoeff R hW := by
  let n := Module.finrank k U
  let m := Module.finrank L W
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  letI : NeZero n := ⟨Module.finrank_pos.ne'⟩
  letI : NeZero m := ⟨Module.finrank_pos.ne'⟩
  have hdpos : d ≠ 0 := by
    intro hzero
    apply (Module.finrank_pos (R := k) (M := U)).ne'
    rw [← hd, hzero, mul_zero]
  letI : NeZero d := ⟨hdpos⟩
  have hcocycle :
      groupCohomology.mapCocycles₁ φ
          (finiteBocksteinResModHom (R := R) (S := ULift.{u} (ZMod n)) φ n)
          (unramifiedExponentCocycleOfCoeff R hU) =
        cast (by rw [hd]) (groupCohomology.mapCocycles₁
          (MonoidHom.id (W ≃ₐ[L] W))
          (finiteBocksteinScaleMod (R := R) (S := ULift.{u} (ZMod m))
            (T := ULift.{u} (ZMod (m * d))) (W ≃ₐ[L] W) m d)
          (unramifiedExponentCocycleOfCoeff R hW)) := by
    apply Subtype.ext
    funext σ
    change unramifiedExponentCocycleOfCoeff R hU (φ σ) =
      ((cast (by rw [hd]) (groupCohomology.mapCocycles₁
          (MonoidHom.id (W ≃ₐ[L] W))
          (finiteBocksteinScaleMod (R := R) (S := ULift.{u} (ZMod m))
            (T := ULift.{u} (ZMod (m * d))) (W ≃ₐ[L] W) m d)
          (unramifiedExponentCocycleOfCoeff R hW)) :
        groupCohomology.cocycles₁
          (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} (ZMod n)))) σ)
    rw [castCocycleApplyOfCoeff R hd.symm]
    change unramifiedExponentCocycleOfCoeff R hU (φ σ) =
      ULift.up ((ZMod.ringEquivCongr hd)
        (zmodScaleHom (Module.finrank L W) d
          ((unramifiedExponentCocycleOfCoeff R hW σ).down)))
    exact unramifiedExponentCocycle_compositum_castOfCoeff R hU hW hd hfrob σ
  change groupCohomology.map φ (finiteBocksteinResIntHom (R := R) φ) 2
      (finiteBocksteinClass (R := R) (S := ULift.{u} (ZMod n)) (U ≃ₐ[k] U) n
        (unramifiedExponentCocycleOfCoeff R hU)) = _
  rw [finiteBocksteinClass_map]
  rw [hcocycle, finiteBocksteinClassCastOfCoeff R hd.symm]
  rw [← finiteBocksteinClass_scale (R := R) (S := ULift.{u} (ZMod m))
    (T := ULift.{u} (ZMod (m * d))) (W ≃ₐ[L] W) m d]
  rfl

/-- cross-base の整係数 Tate restriction（`ULift ℤ` 係数、整数係数環版）。 -/
noncomputable def compositumOrdResOfCoeff :
    ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ)) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (crossULiftHomOfCoeff R
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).inv).hom.toAddMonoidHom

/-- cross-base の units Tate restriction（整数係数環版）。 -/
noncomputable def compositumTateResOfCoeff :
    ↥(tateCohomology (galUnitsOfCoeff R k U) 2) →+
      ↥(tateCohomology (galUnitsOfCoeff R L W) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := W)) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R L W)).inv).hom.toAddMonoidHom

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U]
  [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W]
  [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L]
  [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W]
  [FiniteDimensional U W] in
/-- 比較同型を通した `compositumOrdResOfCoeff` の群 cohomology 表示。 -/
private theorem compositumOrdResOfCoeff_toGroup
    (x : ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).hom
        (compositumOrdResOfCoeff R (k := k) (L := L) (U := U) (W := W) x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (crossULiftHomOfCoeff R
          (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U]
  [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W]
  [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L]
  [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W]
  [FiniteDimensional U W] in
/-- 比較同型を通した `compositumTateResOfCoeff` の群 cohomology 表示。 -/
theorem compositumTateResOfCoeff_toGroup
    (x : ↥(tateCohomology (galUnitsOfCoeff R k U) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R L W)).hom
        (compositumTateResOfCoeff R (k := k) (L := L) (U := U) (W := W) x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := W)) 2
        (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R L W)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R L W)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W]
  [FiniteDimensional U W] in
/-- G4: 整係数 Bockstein Tate 類の cross-base 制限（整数係数環版）。 -/
theorem unramifiedBocksteinIntegralClass_compositum_restrictOfCoeff
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d) :
    compositumOrdResOfCoeff R (k := k) (L := L) (U := U) (W := W)
        (unramifiedBocksteinIntegralClassOfCoeff R hU) =
      unramifiedBocksteinIntegralClassOfCoeff R hW := by
  let GU := U ≃ₐ[k] U
  let GW := W ≃ₐ[L] W
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  let AU := Rep.trivial R GU R
  let AW := Rep.trivial R GW R
  let BU := Rep.trivial R GU (ULift.{u} ℤ)
  let BW := Rep.trivial R GW (ULift.{u} ℤ)
  let tU := trivialIntULiftIsoOfCoeff R GU
  let tW := trivialIntULiftIsoOfCoeff R GW
  let eAU := (TateCohomology.isoGroupCohomology 2).app AU
  let eAW := (TateCohomology.isoGroupCohomology 2).app AW
  let eBU := (TateCohomology.isoGroupCohomology 2).app BU
  let eBW := (TateCohomology.isoGroupCohomology 2).app BW
  let cU : ↑((groupCohomology.functor R GU 2).obj AU) :=
    unramifiedBocksteinGroupClassOfCoeff R hU
  let cW : ↑((groupCohomology.functor R GW 2).obj AW) :=
    unramifiedBocksteinGroupClassOfCoeff R hW
  have hleft := groupCohomology.map_comp (MonoidHom.id GU) φ
    (trivialIntULiftResHomIdOfCoeff R GU)
    (crossULiftHomOfCoeff R φ) 2
  have hright := groupCohomology.map_comp φ (MonoidHom.id GW)
    (finiteBocksteinResIntHom (R := R) φ) (trivialIntULiftResHomIdOfCoeff R GW) 2
  have hmiddle :
      groupCohomology.map ((MonoidHom.id GU).comp φ)
          (((Rep.resFunctor φ).map (trivialIntULiftResHomIdOfCoeff R GU)) ≫
            crossULiftHomOfCoeff R φ) 2 =
        groupCohomology.map (φ.comp (MonoidHom.id GW))
          (((Rep.resFunctor (MonoidHom.id GW)).map
            (finiteBocksteinResIntHom (R := R) φ)) ≫
              trivialIntULiftResHomIdOfCoeff R GW) 2 := by
    apply groupCohomology.map_congr
    · ext g
      rfl
    · rfl
  have hleftApp := ConcreteCategory.congr_hom hleft cU
  have hmiddleApp := ConcreteCategory.congr_hom hmiddle cU
  have hrightApp := ConcreteCategory.congr_hom hright cU
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    at hleftApp hrightApp
  have happ :
      groupCohomology.map φ (crossULiftHomOfCoeff R φ) 2
          ((groupCohomology.functor R GU 2).map tU.hom cU) =
        (groupCohomology.functor R GW 2).map tW.hom
          (groupCohomology.map φ (finiteBocksteinResIntHom (R := R) φ) 2 cU) := by
    rw [← groupMapIdTrivialIntULiftApplyOfCoeff,
      ← groupMapIdTrivialIntULiftApplyOfCoeff]
    calc
      _ = groupCohomology.map ((MonoidHom.id GU).comp φ)
          (((Rep.resFunctor φ).map (trivialIntULiftResHomIdOfCoeff R GU)) ≫
            crossULiftHomOfCoeff R φ) 2 cU := hleftApp.symm
      _ = groupCohomology.map (φ.comp (MonoidHom.id GW))
          (((Rep.resFunctor (MonoidHom.id GW)).map
            (finiteBocksteinResIntHom (R := R) φ)) ≫
              trivialIntULiftResHomIdOfCoeff R GW) 2 cU :=
        hmiddleApp
      _ = _ := hrightApp
  apply (ModuleCat.mono_iff_injective eBW.hom).mp inferInstance
  rw [compositumOrdResOfCoeff_toGroup]
  change groupCohomology.map φ (crossULiftHomOfCoeff R φ) 2
      (eBU.hom
        ((tateCohomologyFunctor 2).map tU.hom (eAU.inv cU))) =
    eBW.hom ((tateCohomologyFunctor 2).map tW.hom (eAW.inv cW))
  rw [tateComparisonNaturalityApplyOfCoeff,
    tateComparisonNaturalityApplyOfCoeff]
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hgroup :
      groupCohomology.map φ (finiteBocksteinResIntHom (R := R) φ) 2 cU = cW :=
    unramifiedBocksteinGroupClass_compositum_restrictOfCoeff R hU hW hd hfrob
  rw [happ, hgroup]

/-- e 倍を吸収した `ULift ℤ` 係数射（整数係数環版）。 -/
private noncomputable def crossOrdScaleHomOfCoeff (e : ℕ) :
    Rep.res (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) ⟶
      Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ) :=
  crossULiftHomOfCoeff R
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)) ≫
    (e • 𝟙 (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ)))

/-- e 倍つき整係数 cross-base Tate restriction（整数係数環版）。 -/
private noncomputable def compositumOrdScaleResOfCoeff (e : ℕ) :
    ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2) →+
      ↥(tateCohomology (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ)) 2) :=
  (((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))).hom ≫
    groupCohomology.map
      (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
      (crossOrdScaleHomOfCoeff R (k := k) (L := L) (U := U) (W := W) e) 2 ≫
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).inv).hom.toAddMonoidHom

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel U] [TopologicalSpace U]
  [IsNonarchimedeanLocalField U] [ValuativeRel W] [TopologicalSpace W]
  [IsNonarchimedeanLocalField W] [FiniteDimensional k L] [ValuativeExtension k L]
  [ValuativeExtension k U] [FiniteDimensional k W] [IsGalois L W] [ValuativeExtension L W]
  [FiniteDimensional U W] in
/-- 比較同型を通した `compositumOrdScaleResOfCoeff` の群 cohomology 表示。 -/
private theorem compositumOrdScaleResOfCoeff_toGroup (e : ℕ)
    (x : ↥(tateCohomology (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).hom
        (compositumOrdScaleResOfCoeff R (k := k) (L := L) (U := U) (W := W) e x) =
      groupCohomology.map
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))
        (crossOrdScaleHomOfCoeff R (k := k) (L := L) (U := U) (W := W) e) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial R (U ≃ₐ[k] U) (ULift.{u} ℤ))).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial R (W ≃ₐ[L] W) (ULift.{u} ℤ))).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W]
  [FiniteDimensional U W] in
/-- ord 正方形: 付値射は e 倍係数射と厳密に可換（整数係数環版）。 -/
private theorem compositum_val_commutesOfCoeff (e : ℕ)
    (hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        (e : ℤ) * Multiplicative.toAdd (ordHom U u)) :
    (Rep.resFunctor
        (compositumRestrictionHom (k := k) (L := L) (U := U) (M := W))).map
          (valOrdHomOfCoeff R k U) ≫
        crossOrdScaleHomOfCoeff R (k := k) (L := L) (U := U) (W := W) e =
      compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := W) ≫
        valOrdHomOfCoeff R L W := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  refine ULift.ext _ _ ?_
  change e • (Multiplicative.toAdd (ordHom U (Additive.toMul (α := Uˣ) x))) =
    Multiplicative.toAdd (ordHom W
      (Units.map (algebraMap U W).toMonoidHom (Additive.toMul (α := Uˣ) x)))
  rw [hord]
  simp

omit [FiniteDimensional k L] [ValuativeExtension k L] [FiniteDimensional k W]
  [FiniteDimensional U W] in
/-- G5: 明示不分岐基本類の cross-base 制限は分岐指数倍（整数係数環版）。 -/
theorem compositumTateRes_explicitUnramifiedFundamentalClassOfCoeff
    (hU : IsUnramifiedLocalExt k U) (hW : IsUnramifiedLocalExt L W)
    {d e : ℕ} (hd : Module.finrank L W * d = Module.finrank k U)
    (hfrob : compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
        (arithFrobenius L W hW) = arithFrobenius k U hU ^ d)
    (hord : ∀ u : Uˣ,
      Multiplicative.toAdd (ordHom W (Units.map (algebraMap U W).toMonoidHom u)) =
        (e : ℤ) * Multiplicative.toAdd (ordHom U u)) :
    compositumTateResOfCoeff R (k := k) (L := L) (U := U) (W := W)
        (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) =
      (e : ℤ) • explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hW := by
  let φ := compositumRestrictionHom (k := k) (L := L) (U := U) (M := W)
  let GU := U ≃ₐ[k] U
  let GW := W ≃ₐ[L] W
  let BU := Rep.trivial R GU (ULift.{u} ℤ)
  let BW := Rep.trivial R GW (ULift.{u} ℤ)
  let eU := tateUnitsOrdIsoOfCoeff_of_unramified R k U hU 2
  let eW := tateUnitsOrdIsoOfCoeff_of_unramified R L W hW 2
  have hmaps :
      groupCohomology.map φ
          (compositumUnitsHomOfCoeff R (k := k) (L := L) (U := U) (M := W)) 2 ≫
          groupCohomology.map (MonoidHom.id GW) (valOrdHomOfCoeff R L W) 2 =
        groupCohomology.map (MonoidHom.id GU) (valOrdHomOfCoeff R k U) 2 ≫
          groupCohomology.map φ
            (crossOrdScaleHomOfCoeff R (k := k) (L := L) (U := U) (W := W) e) 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    apply groupCohomology.map_congr
    · ext g
      rfl
    · have := congrArg (fun f => f.hom.toLinearMap)
        (compositum_val_commutesOfCoeff R (k := k) (L := L) (U := U) (W := W) e hord)
      simpa using this.symm
  have hnat : ∀ x : ↥(tateCohomology (galUnitsOfCoeff R k U) 2),
      eW.hom (compositumTateResOfCoeff R (k := k) (L := L) (U := U) (W := W) x) =
        compositumOrdScaleResOfCoeff R (k := k) (L := L) (U := U) (W := W) e
          (eU.hom x) := by
    intro x
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app BW).hom).mp inferInstance
    change ((TateCohomology.isoGroupCohomology 2).app BW).hom
        ((tateCohomologyFunctor 2).map (valOrdHomOfCoeff R L W)
          (compositumTateResOfCoeff R (k := k) (L := L) (U := U) (W := W) x)) =
      ((TateCohomology.isoGroupCohomology 2).app BW).hom
        (compositumOrdScaleResOfCoeff R (k := k) (L := L) (U := U) (W := W) e
          ((tateCohomologyFunctor 2).map (valOrdHomOfCoeff R k U) x))
    rw [tateComparisonNaturalityApplyOfCoeff, compositumTateResOfCoeff_toGroup,
      compositumOrdScaleResOfCoeff_toGroup, tateComparisonNaturalityApplyOfCoeff]
    exact ConcreteCategory.congr_hom hmaps
      (((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k U)).hom x)
  have hextract : ∀ y : ↥(tateCohomology BU 2),
      compositumOrdScaleResOfCoeff R (k := k) (L := L) (U := U) (W := W) e y =
        (e : ℤ) • compositumOrdResOfCoeff R (k := k) (L := L) (U := U) (W := W) y := by
    intro y
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app BW).hom).mp inferInstance
    rw [map_zsmul, compositumOrdScaleResOfCoeff_toGroup, compositumOrdResOfCoeff_toGroup]
    have hcomp := groupCohomology.map_comp φ (MonoidHom.id GW)
      (crossULiftHomOfCoeff R φ) (e • 𝟙 BW) 2
    have hcongr :
        groupCohomology.map (φ.comp (MonoidHom.id GW))
            (((Rep.resFunctor (MonoidHom.id GW)).map (crossULiftHomOfCoeff R φ)) ≫
              (e • 𝟙 BW)) 2 =
          groupCohomology.map φ
            (crossOrdScaleHomOfCoeff R (k := k) (L := L) (U := U) (W := W) e) 2 := by
      apply groupCohomology.map_congr
      · ext g
        rfl
      · rfl
    have happc := ConcreteCategory.congr_hom
      (hcongr.symm.trans hcomp)
      (((TateCohomology.isoGroupCohomology 2).app BU).hom y)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
      at happc
    rw [happc, groupCohomology_map_nsmul_oneOfCoeff]
    simp only [natCast_zsmul]
    rfl
  have hbU : eU.hom (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hU) =
      unramifiedBocksteinIntegralClassOfCoeff R hU := by
    change eU.hom (eU.inv (unramifiedBocksteinIntegralClassOfCoeff R hU)) = _
    rw [Iso.inv_hom_id_apply]
  have hbW : eW.hom (explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hW) =
      unramifiedBocksteinIntegralClassOfCoeff R hW := by
    change eW.hom (eW.inv (unramifiedBocksteinIntegralClassOfCoeff R hW)) = _
    rw [Iso.inv_hom_id_apply]
  apply (ModuleCat.mono_iff_injective eW.hom).mp inferInstance
  rw [map_zsmul, hbW, hnat, hbU, hextract,
    unramifiedBocksteinIntegralClass_compositum_restrictOfCoeff R hU hW hd hfrob]

end CrossFieldsOfCoeff

end LocalFieldBasics
