import Otriangle.LFB.Tate.FiniteBocksteinNaturality
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClass
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassNeutral
import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Inflation of the explicit unramified fundamental class

This file proves the inflation formula for the Frobenius-normalized explicit fundamental class
in an unramified tower.  The exponent cocycle is compared on arithmetic Frobenius, the integral
group class follows from finite Bockstein naturality, and the result is transported through Tate
cohomology and the canonical valuation isomorphism.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Evaluation of a cocycle transported along an equality of moduli. -/
private theorem castCocycle_apply
    {G : Type} [Group G] {n m : ℕ} (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod m))) (g : G) :
    (cast (by rw [h]) c :
      groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) g =
      (ZMod.ringEquivCongr h.symm) (c g) := by
  subst m
  simp

/-- The finite Bockstein class is unchanged by transport along an equality of moduli. -/
private theorem finiteBocksteinClass_cast
    {G : Type} [Group G] {n m : ℕ} [NeZero n] [NeZero m]
    (h : n = m)
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod m))) :
    finiteBocksteinClass G n
        (cast (by rw [h]) c :
          groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) =
      finiteBocksteinClass G m c := by
  subst m
  simp

/-- The finite Bockstein construction commutes with integral scalar multiplication. -/
private theorem finiteBocksteinClass_zsmul
    {G : Type} [Group G] (n : ℕ) [NeZero n]
    (a : ℤ)
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) :
    finiteBocksteinClass G n (a • c) =
      a • finiteBocksteinClass G n c := by
  have hH1 :
      groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) (a • c) =
        a • groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c :=
    map_zsmul _ _ _
  calc
    finiteBocksteinClass G n (a • c) =
        (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl)
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) (a • c))) := by
      rfl
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl)
            (a • groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c)) := by
      exact congrArg
        (fun x : ↑(groupCohomology.H1 (Rep.trivial ℤ G (ZMod n))) =>
          (groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl) x) hH1
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          a • (groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl)
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c)) := by
      exact map_zsmul _ _ _
    _ = a • finiteBocksteinClass G n c := by
      rfl

/-- Identity on `ULift ℤ`, viewed as a coefficient morphism after group restriction. -/
private noncomputable def unramifiedResULiftHom
    {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial ℤ H (ULift.{0} ℤ)) ⟶
      Rep.trivial ℤ G (ULift.{0} ℤ) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- The integral-to-`ULift` coefficient map after restriction along the identity group map. -/
private noncomputable def trivialIntULiftResHom (G : Type) [Group G] :
    Rep.res (MonoidHom.id G) (Rep.trivial ℤ G ℤ) ⟶
      Rep.trivial ℤ G (ULift.{0} ℤ) := by
  refine Rep.ofHom ⟨ULift.moduleEquiv.symm.toLinearMap, ?_⟩
  intro g
  rfl

/-- The identity-group cohomology map agrees with the ordinary coefficient functor map. -/
private theorem groupMapId_trivialIntULift_apply
    (G : Type) [Group G] [Fintype G]
    (x : ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ))) :
    groupCohomology.map (MonoidHom.id G) (trivialIntULiftResHom G) 2 x =
      (groupCohomology.functor ℤ G 2).map (trivialIntULiftIso G).hom x := by
  rfl

/-- Naturality of the positive-degree Tate comparison on an individual class. -/
private theorem tateComparison_naturality_apply_recon
    {G : Type} [Group G] [Fintype G]
    {A B : Rep ℤ G} (φ : A ⟶ B) (x : ↑(tateCohomology A 2)) :
    ((TateCohomology.isoGroupCohomology 2).app B).hom
        ((tateCohomologyFunctor 2).map φ x) =
      (groupCohomology.functor ℤ G 2).map φ
        (((TateCohomology.isoGroupCohomology 2).app A).hom x) := by
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology 2).hom.naturality φ) x

/-- Integral Tate inflation expressed after the positive-degree comparison. -/
private theorem unramifiedOrdInf_toGroup_recon
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    (i : U →ₐ[k] V)
    (x : ↑(tateCohomology
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom
        (unramifiedOrdInf i x) =
      groupCohomology.map (towerAutHom i)
        (unramifiedResULiftHom (towerAutHom i)) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ))).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app
      (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (Rep.trivial ℤ (V ≃ₐ[k] V) (ULift.{0} ℤ))).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- In an unramified tower, scaling the restricted exponent cocycle gives the relative-degree
multiple of the top exponent cocycle. -/
theorem unramifiedExponentCocycle_tower_cast
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U) (hV : IsUnramifiedLocalExt k V)
    (σ : V ≃ₐ[k] V) :
    zmodScaleHom (Module.finrank k U) (Module.finrank U V)
        (unramifiedExponentCocycle hU
          (towerAutHom (IsScalarTower.toAlgHom k U V) σ)) =
      (Module.finrank U V : ℤ) •
        (ZMod.ringEquivCongr
          (Module.finrank_mul_finrank k U V).symm)
          (unramifiedExponentCocycle hV σ) := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective
    (unramifiedExponentCocycle hV σ)
  change (z : ZMod (Module.finrank k V)) =
    Multiplicative.toAdd (unramifiedGalZMod hV σ) at hz
  have hσ : σ = (arithFrobenius k V hV) ^ z := by
    apply (unramifiedGalZMod hV).injective
    apply Multiplicative.toAdd.injective
    rw [map_zpow, unramifiedGalZMod_frobenius]
    simpa using hz.symm
  subst σ
  change zmodScaleHom (Module.finrank k U) (Module.finrank U V)
      (Multiplicative.toAdd
        (unramifiedGalZMod hU
          (towerAutHom (IsScalarTower.toAlgHom k U V)
            ((arithFrobenius k V hV) ^ z)))) =
    (Module.finrank U V : ℤ) •
      (ZMod.ringEquivCongr (Module.finrank_mul_finrank k U V).symm)
        (Multiplicative.toAdd
          (unramifiedGalZMod hV ((arithFrobenius k V hV) ^ z)))
  simp only [map_zpow]
  rw [towerAutHom_arithFrobenius hU hV]
  rw [unramifiedGalZMod_frobenius hU, unramifiedGalZMod_frobenius hV]
  simp [zmodScaleHom]
  exact mul_comm _ _

/-- Inflation sends the integral Bockstein group class to the relative-degree multiple of the top
class. -/
theorem unramifiedBocksteinGroupClass_tower_inflation
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U) (hV : IsUnramifiedLocalExt k V) :
    groupCohomology.map
        (towerAutHom (IsScalarTower.toAlgHom k U V))
        (finiteBocksteinResIntHom
          (towerAutHom (IsScalarTower.toAlgHom k U V))) 2
        (unramifiedBocksteinGroupClass hU) =
      (Module.finrank U V : ℤ) • unramifiedBocksteinGroupClass hV := by
  let n := Module.finrank k U
  let d := Module.finrank U V
  let f := towerAutHom (IsScalarTower.toAlgHom k U V)
  letI : NeZero n := ⟨Module.finrank_pos.ne'⟩
  letI : NeZero d := ⟨Module.finrank_pos.ne'⟩
  letI : NeZero (Module.finrank k V) := ⟨Module.finrank_pos.ne'⟩
  have hdeg : n * d = Module.finrank k V := by
    exact Module.finrank_mul_finrank k U V
  have hcocycle :
      groupCohomology.mapCocycles₁ (MonoidHom.id (V ≃ₐ[k] V))
          (finiteBocksteinScaleMod (T := ZMod (n * d)) (V ≃ₐ[k] V) n d)
          (groupCohomology.mapCocycles₁ f
            (finiteBocksteinResModHom f n)
            (unramifiedExponentCocycle hU)) =
        (d : ℤ) •
          cast (by rw [hdeg]) (unramifiedExponentCocycle hV) := by
    apply Subtype.ext
    funext σ
    change zmodScaleHom n d
        (unramifiedExponentCocycle hU (f σ)) =
      (d : ℤ) •
        ((cast (by rw [hdeg]) (unramifiedExponentCocycle hV) :
          groupCohomology.cocycles₁
            (Rep.trivial ℤ (V ≃ₐ[k] V) (ZMod (n * d)))) σ)
    rw [castCocycle_apply hdeg]
    exact unramifiedExponentCocycle_tower_cast hU hV σ
  change groupCohomology.map f (finiteBocksteinResIntHom f) 2
      (finiteBocksteinClass (U ≃ₐ[k] U) n
        (unramifiedExponentCocycle hU)) = _
  rw [finiteBocksteinClass_map]
  rw [finiteBocksteinClass_scale (T := ZMod (n * d)) (V ≃ₐ[k] V) n d]
  rw [hcocycle, finiteBocksteinClass_zsmul]
  rw [finiteBocksteinClass_cast hdeg]
  rfl

/-- Integral Tate inflation sends the transported Bockstein class to the relative-degree multiple
of the top transported class. -/
theorem unramifiedBocksteinIntegralClass_tower_inflation
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U) (hV : IsUnramifiedLocalExt k V) :
    unramifiedOrdInf (IsScalarTower.toAlgHom k U V)
        (unramifiedBocksteinIntegralClass hU) =
      (Module.finrank U V : ℤ) • unramifiedBocksteinIntegralClass hV := by
  let GU := U ≃ₐ[k] U
  let GV := V ≃ₐ[k] V
  let f := towerAutHom (IsScalarTower.toAlgHom k U V)
  let AU := Rep.trivial ℤ GU ℤ
  let AV := Rep.trivial ℤ GV ℤ
  let BU := Rep.trivial ℤ GU (ULift.{0} ℤ)
  let BV := Rep.trivial ℤ GV (ULift.{0} ℤ)
  let tU := trivialIntULiftIso GU
  let tV := trivialIntULiftIso GV
  let eAU := (TateCohomology.isoGroupCohomology 2).app AU
  let eAV := (TateCohomology.isoGroupCohomology 2).app AV
  let eBU := (TateCohomology.isoGroupCohomology 2).app BU
  let eBV := (TateCohomology.isoGroupCohomology 2).app BV
  let cU : ↑((groupCohomology.functor ℤ GU 2).obj AU) :=
    unramifiedBocksteinGroupClass hU
  let cV : ↑((groupCohomology.functor ℤ GV 2).obj AV) :=
    unramifiedBocksteinGroupClass hV
  have hleft := groupCohomology.map_comp (MonoidHom.id GU) f
    (trivialIntULiftResHom GU)
    (unramifiedResULiftHom f) 2
  have hright := groupCohomology.map_comp f (MonoidHom.id GV)
    (finiteBocksteinResIntHom f) (trivialIntULiftResHom GV) 2
  have hmiddle :
      groupCohomology.map ((MonoidHom.id GU).comp f)
          (((Rep.resFunctor f).map (trivialIntULiftResHom GU)) ≫
            unramifiedResULiftHom f) 2 =
        groupCohomology.map (f.comp (MonoidHom.id GV))
          (((Rep.resFunctor (MonoidHom.id GV)).map
            (finiteBocksteinResIntHom f)) ≫ trivialIntULiftResHom GV) 2 := by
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
      groupCohomology.map f (unramifiedResULiftHom f) 2
          ((groupCohomology.functor ℤ GU 2).map tU.hom cU) =
        (groupCohomology.functor ℤ GV 2).map tV.hom
          (groupCohomology.map f (finiteBocksteinResIntHom f) 2 cU) := by
    rw [← groupMapId_trivialIntULift_apply,
      ← groupMapId_trivialIntULift_apply]
    calc
      _ = groupCohomology.map ((MonoidHom.id GU).comp f)
          (((Rep.resFunctor f).map (trivialIntULiftResHom GU)) ≫
            unramifiedResULiftHom f) 2 cU := hleftApp.symm
      _ = groupCohomology.map (f.comp (MonoidHom.id GV))
          (((Rep.resFunctor (MonoidHom.id GV)).map
            (finiteBocksteinResIntHom f)) ≫ trivialIntULiftResHom GV) 2 cU :=
        hmiddleApp
      _ = _ := hrightApp
  apply (ModuleCat.mono_iff_injective eBV.hom).mp inferInstance
  rw [unramifiedOrdInf_toGroup_recon]
  change groupCohomology.map f (unramifiedResULiftHom f) 2
      (eBU.hom
        ((tateCohomologyFunctor 2).map tU.hom (eAU.inv cU))) =
    eBV.hom ((Module.finrank U V : ℤ) •
      ((tateCohomologyFunctor 2).map tV.hom (eAV.inv cV)))
  rw [map_zsmul]
  rw [tateComparison_naturality_apply_recon,
    tateComparison_naturality_apply_recon]
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hgroup :
      groupCohomology.map f (finiteBocksteinResIntHom f) 2 cU =
        (Module.finrank U V : ℤ) • cV := by
    exact unramifiedBocksteinGroupClass_tower_inflation hU hV
  calc
    groupCohomology.map f (unramifiedResULiftHom f) 2
        ((groupCohomology.functor ℤ GU 2).map tU.hom cU) =
      (groupCohomology.functor ℤ GV 2).map tV.hom
        (groupCohomology.map f (finiteBocksteinResIntHom f) 2 cU) := happ
    _ = (groupCohomology.functor ℤ GV 2).map tV.hom
        ((Module.finrank U V : ℤ) • cV) := by
      exact congrArg
        (fun x : ↑((groupCohomology.functor ℤ GV 2).obj AV) =>
          (groupCohomology.functor ℤ GV 2).map tV.hom x)
        hgroup
    _ = (Module.finrank U V : ℤ) •
        (groupCohomology.functor ℤ GV 2).map tV.hom cV := by
      exact map_zsmul _ _ _

/-- Inflation sends the characteristic-neutral explicit unramified fundamental class to the
relative-degree multiple of the top explicit class. -/
theorem explicitUnramifiedFundamentalClass_of_unramified_tower_inflation
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (hU : IsUnramifiedLocalExt k U) (hV : IsUnramifiedLocalExt k V)
    (hVU : IsUnramifiedLocalExt U V) :
    unramifiedTateInf (IsScalarTower.toAlgHom k U V)
        (explicitUnramifiedFundamentalClass_of_unramified hU) =
      (Module.finrank U V : ℤ) • explicitUnramifiedFundamentalClass_of_unramified hV := by
  let i := IsScalarTower.toAlgHom k U V
  let eU := tateUnitsOrdIso_of_unramified hU 2
  let eV := tateUnitsOrdIso_of_unramified hV 2
  have hnat := (tateUnitsOrdIso_naturality hU hV hVU).1
  have happ := congrArg
    (fun q => q (explicitUnramifiedFundamentalClass_of_unramified hU)) hnat
  simp only [AddMonoidHom.comp_apply] at happ
  change eV.hom
      (unramifiedTateInf i
        (eU.inv (unramifiedBocksteinIntegralClass hU))) =
    unramifiedOrdInf i
      (eU.hom (eU.inv (unramifiedBocksteinIntegralClass hU))) at happ
  rw [eU.inv_hom_id_apply] at happ
  apply (ModuleCat.mono_iff_injective eV.hom).mp inferInstance
  change eV.hom
      (unramifiedTateInf i
        (eU.inv (unramifiedBocksteinIntegralClass hU))) =
    eV.hom ((Module.finrank U V : ℤ) •
      eV.inv (unramifiedBocksteinIntegralClass hV))
  rw [happ, map_zsmul, eV.inv_hom_id_apply]
  exact unramifiedBocksteinIntegralClass_tower_inflation hU hV

/-- Inflation sends the explicit unramified fundamental class to the relative-degree multiple of
the top explicit class. -/
theorem explicitUnramifiedFundamentalClass_tower_inflation
    {k U V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field V] [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V] [ValuativeExtension k V]
    [Algebra U V] [FiniteDimensional U V] [IsGalois U V]
    [ValuativeExtension U V] [IsScalarTower k U V]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] U] [Algebra ℚ_[p] V]
    [IsScalarTower ℚ_[p] k U] [IsScalarTower ℚ_[p] k V]
    [IsScalarTower ℚ_[p] U V]
    [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V]
    [ValuativeExtension ℚ_[p] U] [ValuativeExtension ℚ_[p] V]
    (hU : IsUnramifiedLocalExt k U) (hV : IsUnramifiedLocalExt k V)
    (hVU : IsUnramifiedLocalExt U V) :
    unramifiedTateInf (IsScalarTower.toAlgHom k U V)
        (explicitUnramifiedFundamentalClass p hU) =
      (Module.finrank U V : ℤ) • explicitUnramifiedFundamentalClass p hV := by
  simpa [explicitUnramifiedFundamentalClass,
    explicitUnramifiedFundamentalClass_of_unramified,
    tateUnitsOrdIso, tateUnitsOrdIso_of_unramified] using
    (explicitUnramifiedFundamentalClass_of_unramified_tower_inflation hU hV hVU)

end LocalFieldBasics
