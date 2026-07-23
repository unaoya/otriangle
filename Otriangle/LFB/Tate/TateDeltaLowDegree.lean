import Otriangle.LFB.Tate.TateLowDegree

/-!
# Low-degree coordinates for Tate connecting homomorphisms

This file computes the connecting homomorphism of a short exact sequence of finite-group
representations in the explicit coordinates provided by `tateHm1π` and `tateH0π`.

The two public results describe the transitions from degree `-1` to degree `0` and from a raw
degree `-2` cycle to degree `-1`. They reduce later dimension-shifting calculations to concrete
lifts in the Tate complex.
-/

open CategoryTheory groupCohomology groupHomology Rep Limits

namespace Rep.TateLowDegree

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- A representative of `ker(N)` gives a cycle in degree `-1` of the Tate complex. -/
private lemma tateHm1_raw_cycle (M : Rep R G)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 M).g)) :
    (tateComplex M).d (-1) 0 ((chainsIso₀ M).inv x.1) = 0 := by
  change M.tateNorm ((chainsIso₀ M).inv x.1) = 0
  rw [Rep.tateNorm]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rw [x.2]
  exact map_zero _

/-- A representative of `ker(d₀₁)` gives a cycle in degree `0` of the Tate complex. -/
private lemma tateH0_raw_cycle (M : Rep R G)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g)) :
    (tateComplex M).d 0 1 ((cochainsIso₀ M).inv x.1) = 0 := by
  change (inhomogeneousCochains M).d 0 1 ((cochainsIso₀ M).inv x.1) = 0
  rw [← ConcreteCategory.comp_apply, eq_d₀₁_comp_inv,
    ConcreteCategory.comp_apply, x.2]
  exact map_zero _

/-- The quotient coordinate `tateHm1π` agrees with the raw degree `-1` cycle coordinate. -/
private lemma tateHm1π_eq_raw (M : Rep R G)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 M).g)) :
    tateHm1π M x =
      (tateComplex M).homologyπ (-1)
        ((tateComplex M).cyclesMk (i := -1) ((chainsIso₀ M).inv x.1) 0
          (by simp) (tateHm1_raw_cycle M x)) := by
  let hi : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  let hk : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  let z : (tateComplex M).X (-1) := (chainsIso₀ M).inv x.1
  have hz : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).d (-1) 0)) z = 0 := by
    change (tateComplex M).d (-1) 0 z = 0
    exact tateHm1_raw_cycle M x
  change (ShortComplex.homologyMap
      ((tateComplex M).isoSc' (-2) (-1) 0 hi hk ≪≫ scHm1Iso M).inv)
      ((shortComplexHm1 M).homologyπ
        ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) = _
  rw [Iso.trans_inv, ShortComplex.homologyMap_comp]
  rw [ConcreteCategory.comp_apply]
  have hSc :
      (ShortComplex.homologyMap (scHm1Iso M).inv)
          ((shortComplexHm1 M).homologyπ
            ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) =
        ((tateComplex M).sc' (-2) (-1) 0).homologyπ
          (ShortComplex.cyclesMap (scHm1Iso M).inv
            ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
  rw [hSc]
  have hIso :
      (ShortComplex.homologyMap
          ((tateComplex M).isoSc' (-2) (-1) 0 hi hk).inv)
          (((tateComplex M).sc' (-2) (-1) 0).homologyπ
            (ShortComplex.cyclesMap (scHm1Iso M).inv
              ((shortComplexHm1 M).moduleCatCyclesIso.inv x))) =
        (tateComplex M).homologyπ (-1)
          (ShortComplex.cyclesMap
            ((tateComplex M).isoSc' (-2) (-1) 0 hi hk).inv
            (ShortComplex.cyclesMap (scHm1Iso M).inv
              ((shortComplexHm1 M).moduleCatCyclesIso.inv x))) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    rfl
  rw [hIso]
  apply congrArg (fun z ↦ (tateComplex M).homologyπ (-1) z)
  apply (Preadditive.mono_iff_injective ((tateComplex M).iCycles (-1))).1 inferInstance
  have hOuter (w : ((tateComplex M).sc' (-2) (-1) 0).cycles) :
      (tateComplex M).iCycles (-1)
          (ShortComplex.cyclesMap
            ((tateComplex M).isoSc' (-2) (-1) 0 hi hk).inv w) =
        ((tateComplex M).sc' (-2) (-1) 0).iCycles w := by
    change (tateComplex M).iCycles (-1)
        ((tateComplex M).cyclesIsoSc' (-2) (-1) 0 hi hk |>.inv w) = _
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesIsoSc'_inv_iCycles
        (tateComplex M) (-2) (-1) 0 hi hk) w
  have hInner :
      ((tateComplex M).sc' (-2) (-1) 0).iCycles
          (ShortComplex.cyclesMap (scHm1Iso M).inv
            ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) =
        z := by
    calc
      _ = (scHm1Iso M).inv.τ₂
          ((shortComplexHm1 M).iCycles
            ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) := by
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom
            (ShortComplex.cyclesMap_i (scHm1Iso M).inv)
            ((shortComplexHm1 M).moduleCatCyclesIso.inv x)
      _ = (scHm1Iso M).inv.τ₂
          ((shortComplexHm1 M).moduleCatLeftHomologyData.i x) := by
        congr 1
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom
            (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := shortComplexHm1 M)) x
      _ = z := rfl
  calc
    _ = ((tateComplex M).sc' (-2) (-1) 0).iCycles
        (ShortComplex.cyclesMap (scHm1Iso M).inv
          ((shortComplexHm1 M).moduleCatCyclesIso.inv x)) := hOuter _
    _ = z := hInner
    _ = (tateComplex M).iCycles (-1)
        ((tateComplex M).cyclesMk (i := -1) z 0 (by simp) hz) := by
      change z = ((forget₂ (ModuleCat R) Ab).map
        ((tateComplex M).iCycles (-1)))
          ((tateComplex M).cyclesMk (i := -1) z 0 (by simp) hz)
      exact (HomologicalComplex.i_cyclesMk (K := tateComplex M) (i := -1)
        z 0 (by simp) hz).symm

/-- The quotient coordinate `tateH0π` agrees with the raw degree `0` cycle coordinate. -/
private lemma tateH0π_eq_raw (M : Rep R G)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g)) :
    tateH0π M x =
      (tateComplex M).homologyπ 0
        ((tateComplex M).cyclesMk (i := 0) ((cochainsIso₀ M).inv x.1) 1
          (by simp) (tateH0_raw_cycle M x)) := by
  let hi : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  let hk : (ComplexShape.up ℤ).next 0 = 1 := by simp
  let z : (tateComplex M).X 0 := (cochainsIso₀ M).inv x.1
  have hz : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).d 0 1)) z = 0 := by
    change (tateComplex M).d 0 1 z = 0
    exact tateH0_raw_cycle M x
  change (ShortComplex.homologyMap
      ((tateComplex M).isoSc' (-1) 0 1 hi hk ≪≫ scH0Iso M).inv)
      ((shortComplexH0 M).homologyπ
        ((shortComplexH0 M).moduleCatCyclesIso.inv x)) = _
  rw [Iso.trans_inv, ShortComplex.homologyMap_comp]
  rw [ConcreteCategory.comp_apply]
  have hSc :
      (ShortComplex.homologyMap (scH0Iso M).inv)
          ((shortComplexH0 M).homologyπ
            ((shortComplexH0 M).moduleCatCyclesIso.inv x)) =
        ((tateComplex M).sc' (-1) 0 1).homologyπ
          (ShortComplex.cyclesMap (scH0Iso M).inv
            ((shortComplexH0 M).moduleCatCyclesIso.inv x)) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
  rw [hSc]
  have hIso :
      (ShortComplex.homologyMap
          ((tateComplex M).isoSc' (-1) 0 1 hi hk).inv)
          (((tateComplex M).sc' (-1) 0 1).homologyπ
            (ShortComplex.cyclesMap (scH0Iso M).inv
              ((shortComplexH0 M).moduleCatCyclesIso.inv x))) =
        (tateComplex M).homologyπ 0
          (ShortComplex.cyclesMap
            ((tateComplex M).isoSc' (-1) 0 1 hi hk).inv
            (ShortComplex.cyclesMap (scH0Iso M).inv
              ((shortComplexH0 M).moduleCatCyclesIso.inv x))) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    rfl
  rw [hIso]
  apply congrArg (fun z ↦ (tateComplex M).homologyπ 0 z)
  apply (Preadditive.mono_iff_injective ((tateComplex M).iCycles 0)).1 inferInstance
  have hOuter (w : ((tateComplex M).sc' (-1) 0 1).cycles) :
      (tateComplex M).iCycles 0
          (ShortComplex.cyclesMap
            ((tateComplex M).isoSc' (-1) 0 1 hi hk).inv w) =
        ((tateComplex M).sc' (-1) 0 1).iCycles w := by
    change (tateComplex M).iCycles 0
        ((tateComplex M).cyclesIsoSc' (-1) 0 1 hi hk |>.inv w) = _
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesIsoSc'_inv_iCycles
        (tateComplex M) (-1) 0 1 hi hk) w
  have hInner :
      ((tateComplex M).sc' (-1) 0 1).iCycles
          (ShortComplex.cyclesMap (scH0Iso M).inv
            ((shortComplexH0 M).moduleCatCyclesIso.inv x)) =
        z := by
    calc
      _ = (scH0Iso M).inv.τ₂
          ((shortComplexH0 M).iCycles
            ((shortComplexH0 M).moduleCatCyclesIso.inv x)) := by
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom
            (ShortComplex.cyclesMap_i (scH0Iso M).inv)
            ((shortComplexH0 M).moduleCatCyclesIso.inv x)
      _ = (scH0Iso M).inv.τ₂
          ((shortComplexH0 M).moduleCatLeftHomologyData.i x) := by
        congr 1
        rw [← ConcreteCategory.comp_apply]
        exact ConcreteCategory.congr_hom
          (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := shortComplexH0 M)) x
      _ = z := rfl
  calc
    _ = ((tateComplex M).sc' (-1) 0 1).iCycles
        (ShortComplex.cyclesMap (scH0Iso M).inv
          ((shortComplexH0 M).moduleCatCyclesIso.inv x)) := hOuter _
    _ = z := hInner
    _ = (tateComplex M).iCycles 0
        ((tateComplex M).cyclesMk (i := 0) z 1 (by simp) hz) := by
      change z = ((forget₂ (ModuleCat R) Ab).map
        ((tateComplex M).iCycles 0))
          ((tateComplex M).cyclesMk (i := 0) z 1 (by simp) hz)
      exact (HomologicalComplex.i_cyclesMk (K := tateComplex M) (i := 0)
        z 1 (by simp) hz).symm

/-- Compute the Tate connecting homomorphism from degree `-1` to degree `0` using a lift through
the middle representation and the coordinates `tateHm1π` and `tateH0π`. -/
theorem tateDeltaHm1H0_apply
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (x3 : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 S.X₃).g))
    (x2 : S.X₂) (hx2 : S.g.hom x2 = x3.1)
    (x1 : S.X₁)
    (hx1 : S.f.hom x1 = S.X₂.norm.hom.toLinearMap x2)
    (hx1cycle : ModuleCat.Hom.hom (shortComplexH0 S.X₁).g x1 = 0) :
    TateCohomology.δ hS (-1) (tateHm1π S.X₃ x3) =
      tateH0π S.X₁ ⟨x1, hx1cycle⟩ := by
  let z3 : (tateComplex S.X₃).X (-1) := (chainsIso₀ S.X₃).inv x3.1
  let z2 : (tateComplex S.X₂).X (-1) := (chainsIso₀ S.X₂).inv x2
  let z1 : (tateComplex S.X₁).X 0 := (cochainsIso₀ S.X₁).inv x1
  have hz3 : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex S.X₃).d (-1) 0)) z3 = 0 := by
    change (tateComplex S.X₃).d (-1) 0 z3 = 0
    exact tateHm1_raw_cycle S.X₃ x3
  have hz2 : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).g.f (-1))) z2 = z3 := by
    apply (ModuleCat.mono_iff_injective (chainsIso₀ S.X₃).hom).1 inferInstance
    change (chainsIso₀ S.X₃).hom
        ((chainsMap (MonoidHom.id G) S.g).f 0 ((chainsIso₀ S.X₂).inv x2)) =
      (chainsIso₀ S.X₃).hom ((chainsIso₀ S.X₃).inv x3.1)
    rw [groupHomology.chainsMap_f_0_comp_chainsIso₀_apply]
    simpa using hx2
  have hz1 : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).f.f 0)) z1 =
        ((forget₂ (ModuleCat R) Ab).map ((tateComplex S.X₂).d (-1) 0)) z2 := by
    apply (ModuleCat.mono_iff_injective (cochainsIso₀ S.X₂).hom).1 inferInstance
    change (cochainsIso₀ S.X₂).hom
        ((cochainsMap (MonoidHom.id G) S.f).f 0 ((cochainsIso₀ S.X₁).inv x1)) =
      (cochainsIso₀ S.X₂).hom
        (S.X₂.tateNorm ((chainsIso₀ S.X₂).inv x2))
    rw [groupCohomology.cochainsMap_f_0_comp_cochainsIso₀_apply]
    simpa [Rep.tateNorm] using hx1
  rw [tateHm1π_eq_raw, tateH0π_eq_raw]
  exact (TateCohomology.map_tateComplexFunctor_shortExact hS).δ_apply
    (-1) 0 (by simp) z3 hz3 z2 hz2 z1 hz1 1 (by simp)

/-- Compute the Tate connecting homomorphism from degree `-1` to degree `0` using bundled
morphism applications that remain stable under specialization of the representation carrier. -/
theorem tateDeltaHm1H0_apply_stable
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (x3 : LinearMap.ker
      (ModuleCat.Hom.hom (shortComplexHm1 S.X₃).g))
    (x2 : ↑S.X₂) (hx2 : ConcreteCategory.hom S.g x2 = x3.1)
    (x1 : ↑S.X₁)
    (hx1 : ConcreteCategory.hom S.f x1 =
      ConcreteCategory.hom (Rep.norm S.X₂) x2)
    (hx1cycle : ModuleCat.Hom.hom
      (shortComplexH0 S.X₁).g x1 = 0) :
    TateCohomology.δ hS (-1) (tateHm1π S.X₃ x3) =
      tateH0π S.X₁ ⟨x1, hx1cycle⟩ := by
  exact tateDeltaHm1H0_apply hS x3 x2 hx2 x1 hx1 hx1cycle

/-- Compute the Tate connecting homomorphism from a raw degree `-2` cycle to degree `-1`, with
the target expressed by `tateHm1π`. -/
theorem tateDeltaHm2Hm1_raw_apply
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (z3 : (tateComplex S.X₃).X (-2))
    (hz3 : (tateComplex S.X₃).d (-2) (-1) z3 = 0)
    (z2 : (tateComplex S.X₂).X (-2))
    (hz2 : (S.map (tateComplexFunctor R G)).g.f (-2) z2 = z3)
    (x1 : S.X₁)
    (hz1 : (S.map (tateComplexFunctor R G)).f.f (-1)
        ((chainsIso₀ S.X₁).inv x1) =
      (tateComplex S.X₂).d (-2) (-1) z2)
    (hx1cycle : ModuleCat.Hom.hom (shortComplexHm1 S.X₁).g x1 = 0) :
    TateCohomology.δ hS (-2)
        ((tateComplex S.X₃).homologyπ (-2)
          ((tateComplex S.X₃).cyclesMk (i := -2) z3 (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat R) Ab).map
                ((tateComplex S.X₃).d (-2) (-1))) z3 = 0
              exact hz3))) =
      tateHm1π S.X₁ ⟨x1, hx1cycle⟩ := by
  have hz3' : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex S.X₃).d (-2) (-1))) z3 = 0 := by
    change (tateComplex S.X₃).d (-2) (-1) z3 = 0
    exact hz3
  have hz2' : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).g.f (-2))) z2 = z3 := by
    change (S.map (tateComplexFunctor R G)).g.f (-2) z2 = z3
    exact hz2
  have hz1' : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).f.f (-1)))
        ((chainsIso₀ S.X₁).inv x1) =
      ((forget₂ (ModuleCat R) Ab).map
        ((tateComplex S.X₂).d (-2) (-1))) z2 := by
    change (S.map (tateComplexFunctor R G)).f.f (-1)
        ((chainsIso₀ S.X₁).inv x1) =
      (tateComplex S.X₂).d (-2) (-1) z2
    exact hz1
  rw [tateHm1π_eq_raw]
  exact (TateCohomology.map_tateComplexFunctor_shortExact hS).δ_apply
    (-2) (-1) (by simp) z3 hz3' z2 hz2'
      ((chainsIso₀ S.X₁).inv x1) hz1' 0 (by simp)

/-- Compute the Tate connecting homomorphism from a raw degree `-2` cycle using literal Tate
complex maps, avoiding mapped-short-complex carrier equalities at call sites. -/
theorem tateDeltaHm2Hm1_raw_apply_stable
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    (z3 : ↑((tateComplex S.X₃).X (-2)))
    (hz3 : ConcreteCategory.hom
      ((tateComplex S.X₃).d (-2) (-1)) z3 = 0)
    (z2 : ↑((tateComplex S.X₂).X (-2)))
    (hz2 : ConcreteCategory.hom
      ((tateComplex.map S.g).f (-2)) z2 = z3)
    (x1 : ↑S.X₁)
    (hz1 : ConcreteCategory.hom ((tateComplex.map S.f).f (-1))
        (ConcreteCategory.hom (chainsIso₀ S.X₁).inv x1) =
      ConcreteCategory.hom
        ((tateComplex S.X₂).d (-2) (-1)) z2)
    (hx1cycle : ModuleCat.Hom.hom
      (shortComplexHm1 S.X₁).g x1 = 0) :
    TateCohomology.δ hS (-2)
        ((tateComplex S.X₃).homologyπ (-2)
          ((tateComplex S.X₃).cyclesMk (i := -2) z3 (-1) (by simp)
            (by
              change ((forget₂ (ModuleCat R) Ab).map
                ((tateComplex S.X₃).d (-2) (-1))) z3 = 0
              exact hz3))) =
      tateHm1π S.X₁ ⟨x1, hx1cycle⟩ := by
  have hz2' : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).g.f (-2))) z2 = z3 := by
    change ConcreteCategory.hom ((tateComplex.map S.g).f (-2)) z2 = z3
    exact hz2
  have hz1' : ((forget₂ (ModuleCat R) Ab).map
      ((S.map (tateComplexFunctor R G)).f.f (-1)))
        (ConcreteCategory.hom (chainsIso₀ S.X₁).inv x1) =
      ((forget₂ (ModuleCat R) Ab).map
        ((tateComplex S.X₂).d (-2) (-1))) z2 := by
    change ConcreteCategory.hom ((tateComplex.map S.f).f (-1))
        (ConcreteCategory.hom (chainsIso₀ S.X₁).inv x1) =
      ConcreteCategory.hom ((tateComplex S.X₂).d (-2) (-1)) z2
    exact hz1
  exact tateDeltaHm2Hm1_raw_apply
    hS z3 hz3 z2 hz2' x1 hz1' hx1cycle

end Rep.TateLowDegree
