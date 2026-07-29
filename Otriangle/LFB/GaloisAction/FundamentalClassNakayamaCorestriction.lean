import Otriangle.LFB.GaloisAction.FundamentalClassRestriction
import Otriangle.LFB.GaloisAction.CorestrictionEndpoints
import Otriangle.LFB.Tate.NakayamaCorestriction
import Otriangle.LFB.Tate.NakayamaRepresentative
import Otriangle.LFB.Tate.NakayamaNaturalityEndpoints
import Otriangle.LFB.Tate.NormalizedCocycles
import Otriangle.LFB.Tate.NakayamaDimensionShift

/-!
# Corestriction naturality of the fundamental-class Nakayama map

The restriction-side Nakayama square on a Galois roof: pushing degree-minus-two Tate classes
forward along the inclusion `Gal(N/L) →* Gal(N/K)` and applying the Nakayama map of `u_{N/K}`
agrees with the relative Nakayama map of `u_{N/L}` followed by degree-zero corestriction.

The proof restricts a representative cocycle of `u_{N/K}`; by the keystone restriction theorem
the restricted cocycle represents `u_{N/L}`, and the exact corestriction identity for Nakayama
cocycle sums together with the coset-representative norm decomposition evaluates both sides on
abelianization generators as the same base-field unit class.

## Main result

* `LocalFieldBasics.fundamentalClassGeneral_nakayamaMap_corestriction`: the roof square
  `cor⁻² ≫ Nak(u_{N/K}) = Nak(u_{N/L}) ≫ cor⁰`.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable {K L N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N] [ValuativeExtension K N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N] [ValuativeExtension L N]
  [IsScalarTower K L N]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N] [FiniteDimensional K L] [ValuativeExtension K L] [FiniteDimensional K N] [ValuativeExtension K N] [FiniteDimensional L N] [IsGalois L N] [ValuativeExtension L N] in
/-- 制限準同型は fixing subgroup 経由の包含と一致（pointwise）。 -/
private theorem compositumRestrictionHom_eq_val (σ : N ≃ₐ[L] N) :
    compositumRestrictionHom (k := K) (L := L) (U := N) (M := N) σ =
      (((relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)).symm σ :
        relativeFixingSubgroup (K := K) (L := L) (N := N)) : N ≃ₐ[K] N) := by
  apply AlgEquiv.ext
  intro z
  exact compositumRestrictionHom_commutes
    (k := K) (L := L) (U := N) (W := N) σ z

section IntegralCorestriction

variable {K L N : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N] [ValuativeExtension K N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N] [ValuativeExtension L N]
  [IsScalarTower K L N]

/-- **屋根上の restriction 版 Nakayama 正方形**: 包含に沿った `Ĥ⁻²` の押し出しと
Nakayama 写像の合成は、相対 Nakayama 写像と度 0 corestriction の合成に一致する。 -/
theorem fundamentalClassGeneral_nakayamaMap_corestriction
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K N] [IsScalarTower ℚ_[p] L N]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] N] :
    tateMinusTwoTrivialMap
        (compositumRestrictionHom (k := K) (L := L) (U := N) (M := N)) ≫
      nakayamaMap (galUnits K N) (fundamentalClassGeneral (k := K) (L := N) p) =
    nakayamaMap (galUnits L N) (fundamentalClassGeneral (k := L) (L := N) p) ≫
      tateZeroUnitsCorestriction (K := K) (L := L) (N := N) := by
  classical
  let A := galUnits K N
  let B := galUnits L N
  let φ := compositumRestrictionHom (k := K) (L := L) (U := N) (M := N)
  let ψ := compositumUnitsHom (k := K) (L := L) (U := N) (M := N)
  let uK := fundamentalClassGeneral (k := K) (L := N) p
  let uL := fundamentalClassGeneral (k := L) (L := N) p
  let eA := (TateCohomology.isoGroupCohomology 2).app A
  let eB := (TateCohomology.isoGroupCohomology 2).app B
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype ((N ≃ₐ[K] N) ⧸ H) := Fintype.ofFinite _
  -- u_{N/K} の代表 cocycle
  obtain ⟨c, hc, -⟩ := normalizedH2Representative_exists A (eA.hom uK)
  -- 制限 cocycle は u_{N/L} を代表する（要石）
  let cB := groupCohomology.mapCocycles₂ φ ψ c
  have hclassB : groupCohomology.H2π B cB = eB.hom uL := by
    have h1 := ConcreteCategory.congr_hom
      (groupCohomology.H2π_comp_map (f := φ) (φ := ψ)) c
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
    have h2 : groupCohomology.map φ ψ 2 (eA.hom uK) = eB.hom uL := by
      have hk := fundamentalClassGeneral_compositumTateRes
        (k := K) (L := L) (M := N) p
      have h3 := compositumTateRes_toGroup
        (k := K) (L := L) (U := N) (W := N) uK
      calc
        groupCohomology.map φ ψ 2 (eA.hom uK) =
            eB.hom (compositumTateRes (k := K) (L := L) (U := N) (W := N) uK) :=
          h3.symm
        _ = eB.hom uL := congrArg eB.hom hk
    calc
      groupCohomology.H2π B cB =
          groupCohomology.map φ ψ 2 (groupCohomology.H2π A c) := h1.symm
      _ = groupCohomology.map φ ψ 2 (eA.hom uK) := by rw [hc]
      _ = eB.hom uL := h2
  -- 評価補題
  have huKrep : eA.inv (groupCohomology.H2π A c) = uK := by
    rw [hc]
    exact eA.hom_inv_id_apply _
  have huLrep : eB.inv (groupCohomology.H2π B cB) = uL := by
    rw [hclassB]
    exact eB.hom_inv_id_apply _
  have hEvalA (y : tateCohomology
      (Rep.trivial ℤ (N ≃ₐ[K] N) (ULift.{0} ℤ)) (-2)) :
      nakayamaMap A uK y =
        nakayamaCocycleMap A c (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huKrep]
    change nakayamaMap A
        (((TateCohomology.isoGroupCohomology 2).app A).inv
          (groupCohomology.H2π A c)) y = _
    exact nakayamaMap_apply_of_representative A c y
  have hEvalB (y : tateCohomology
      (Rep.trivial ℤ (N ≃ₐ[L] N) (ULift.{0} ℤ)) (-2)) :
      nakayamaMap B uL y =
        nakayamaCocycleMap B cB (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huLrep]
    change nakayamaMap B
        (((TateCohomology.isoGroupCohomology 2).app B).inv
          (groupCohomology.H2π B cB)) y = _
    exact nakayamaMap_apply_of_representative B cB y
  -- (★)-橋: S_c(φ σ) = 剰余類相対ノルム(S_{cB}(σ))
  have hbridge (σ : N ≃ₐ[L] N) :
      nakayamaCocycleSum A c (φ σ) =
        ∑ q : (N ≃ₐ[K] N) ⧸ H, A.ρ q.out (nakayamaCocycleSum B cB σ) := by
    have hres : nakayamaCocycleSum B cB σ =
        nakayamaCocycleSum (Rep.res H.subtype A)
          (groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A)) c)
          (e.symm σ) := by
      rw [nakayamaCocycleSum, nakayamaCocycleSum]
      rw [← Equiv.sum_comp e.toEquiv]
      apply Finset.sum_congr rfl
      intro h _
      show ψ.hom.toLinearMap (c (φ (e h), φ σ)) = c (((h : N ≃ₐ[K] N)), _)
      rw [compositumRestrictionHom_eq_val (K := K) (e h),
        compositumRestrictionHom_eq_val (K := K) σ]
      rw [e.symm_apply_apply]
      rfl
    rw [hres]
    rw [nakayamaCocycleSum_corestriction A H c (e.symm σ)]
    congr 1
    rw [compositumRestrictionHom_eq_val (K := K) σ]
  -- 生成元レベルの核心
  have hcore (σ : N ≃ₐ[L] N) :
      nakayamaCocycleMap A c (Additive.ofMul (Abelianization.of (φ σ))) =
        tateZeroUnitsCorestriction (K := K) (L := L) (N := N)
          (nakayamaCocycleMap B cB (Additive.ofMul (Abelianization.of σ))) := by
    -- 両辺を tateH0π-類として表示
    letI : Module ℤ A := A.hV2
    letI : Module ℤ B := B.hV2
    let xA : LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 A).g) :=
      ⟨nakayamaCocycleSum A c (φ σ), by
        rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants A c (φ σ)⟩
    let xB : LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 B).g) :=
      ⟨nakayamaCocycleSum B cB σ, by
        rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants B cB σ⟩
    have hnakA : nakayamaCocycleMap A c
        (Additive.ofMul (Abelianization.of (φ σ))) =
        Rep.TateLowDegree.tateH0π A xA := rfl
    have hnakB : nakayamaCocycleMap B cB
        (Additive.ofMul (Abelianization.of σ)) =
        Rep.TateLowDegree.tateH0π B xB := rfl
    rw [hnakA, hnakB]
    -- rep 公式
    obtain ⟨vK, hvKval, hvKcls⟩ :=
      tate_zero_units_iso_normQuotient_tateH0π_rep (k := K) (L := N) xA
    obtain ⟨vL, hvLval, hvLcls⟩ :=
      tate_zero_units_iso_normQuotient_tateH0π_rep (k := L) (L := N) xB
    -- 単数レベルの鍵: vK = N_{L/K}(vL)
    have hkey : vK = fieldNormUnits (k := K) (L := L) vL := by
      have hinj : Function.Injective
          (Units.map (algebraMap K N).toMonoidHom) := by
        intro a b hab
        apply Units.ext
        exact (algebraMap K N).injective (congrArg Units.val hab)
      apply hinj
      rw [hvKval]
      -- 右辺の像 = ∏_q q.out • ι_L(vL) = (★)-橋の右辺
      apply Units.ext
      have hC2 : ((Units.map (algebraMap K N).toMonoidHom
          (fieldNormUnits (k := K) (L := L) vL) : Nˣ) : N) =
          ∏ q : (N ≃ₐ[K] N) ⧸ H, q.out (algebraMap L N (vL : Lˣ)) := by
        show algebraMap K N (Algebra.norm K ((vL : Lˣ) : L)) = _
        exact (prod_quotient_out_algebraMap
          (K := K) (L := L) (N := N) ((vL : Lˣ) : L)).symm
      have hsum : ((show Additive Nˣ from xA.1).toMul : Nˣ) =
          ∏ q : (N ≃ₐ[K] N) ⧸ H,
            q.out • ((show Additive Nˣ from xB.1).toMul : Nˣ) :=
        congrArg Additive.toMul (hbridge σ)
      calc
        (((show Additive Nˣ from xA.1).toMul : Nˣ) : N) =
            ((∏ q : (N ≃ₐ[K] N) ⧸ H,
              q.out • ((show Additive Nˣ from xB.1).toMul : Nˣ) : Nˣ) : N) := by
          exact_mod_cast congrArg Units.val hsum
        _ = ∏ q : (N ≃ₐ[K] N) ⧸ H,
            ((q.out • ((show Additive Nˣ from xB.1).toMul : Nˣ) : Nˣ) : N) := by
          rw [← Units.coeHom_apply, map_prod]
          rfl
        _ = ∏ q : (N ≃ₐ[K] N) ⧸ H,
            q.out (algebraMap L N ((vL : Lˣ) : L)) := by
          apply Finset.prod_congr rfl
          intro q _
          rw [coe_galSMulUnits]
          congr 1
          have := congrArg (fun u : Nˣ => (u : N)) hvLval
          exact this.symm
        _ = ((Units.map (algebraMap K N).toMonoidHom
            (fieldNormUnits (k := K) (L := L) vL) : Nˣ) : N) := hC2.symm
    -- 類の等式へ
    apply (ModuleCat.mono_iff_injective
      (tate_zero_units_iso_normQuotient (k := K) (L := N)).hom).mp inferInstance
    rw [hvKcls, tateZeroUnitsCorestriction_normQuotient, hvLcls]
    show Additive.ofMul _ = Additive.ofMul
      (normQuotientCorestriction (K := K) (L := L) (N := N)
        ((QuotientGroup.mk' _) vL))
    rw [normQuotientCorestriction_mk, hkey]
    rfl
  -- 組立: hom_ext と生成元帰着
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change nakayamaMap A uK (tateMinusTwoTrivialMap φ y) =
    tateZeroUnitsCorestriction (K := K) (L := L) (N := N) (nakayamaMap B uL y)
  rw [hEvalA, hEvalB, tateMinusTwoTrivialIsoAbelianization_map]
  -- Abelianization.of は全射なので生成元計算 hcore に帰着
  obtain ⟨σ, hσ⟩ : ∃ σ : (N ≃ₐ[L] N),
      Abelianization.of σ =
        (tateMinusTwoTrivialIsoAbelianization y).toMul :=
    QuotientGroup.mk_surjective
      ((tateMinusTwoTrivialIsoAbelianization y).toMul)
  have hz : tateMinusTwoTrivialIsoAbelianization y =
      Additive.ofMul (Abelianization.of σ) := by
    rw [hσ]
    rfl
  rw [hz]
  have hmapof : (Abelianization.map φ).toAdditive
      (Additive.ofMul (Abelianization.of σ)) =
      Additive.ofMul (Abelianization.of (φ σ)) := by
    show Additive.ofMul ((Abelianization.map φ) (Abelianization.of σ)) = _
    rw [Abelianization.map_of]
  rw [hmapof]
  exact hcore σ

end IntegralCorestriction

/-! ## 任意の整数係数環上の corestriction 正方形 -/

section CorestrictionOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K L N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N] [ValuativeExtension K N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N] [ValuativeExtension L N]
  [IsScalarTower K L N]

/-- **屋根上の restriction 版 Nakayama 正方形（任意の整数係数環上）**: 包含に沿った `Ĥ⁻²` の
押し出しと Nakayama 写像の合成は、相対 Nakayama 写像と度 0 corestriction の合成に一致する。
これは `fundamentalClassGeneral_nakayamaMap_corestriction` の任意宇宙版。 -/
theorem fundamentalClassGeneralOfCoeff_nakayamaMap_corestriction :
    tateMinusTwoTrivialMapGeneral (R := R)
        (compositumRestrictionHom (k := K) (L := L) (U := N) (M := N)) ≫
      nakayamaMapGeneral (galUnitsOfCoeff R K N)
        (fundamentalClassGeneralOfCoeff_of_localField R K N) =
    nakayamaMapGeneral (galUnitsOfCoeff R L N)
        (fundamentalClassGeneralOfCoeff_of_localField R L N) ≫
      tateZeroUnitsCorestrictionOfCoeff R (K := K) (L := L) (N := N) := by
  classical
  let A := galUnitsOfCoeff R K N
  let B := galUnitsOfCoeff R L N
  let φ := compositumRestrictionHom (k := K) (L := L) (U := N) (M := N)
  let ψ := compositumUnitsHomOfCoeff R (k := K) (L := L) (U := N) (M := N)
  let uK := fundamentalClassGeneralOfCoeff_of_localField R K N
  let uL := fundamentalClassGeneralOfCoeff_of_localField R L N
  let eA := (TateCohomology.isoGroupCohomology 2).app A
  let eB := (TateCohomology.isoGroupCohomology 2).app B
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype ((N ≃ₐ[K] N) ⧸ H) := Fintype.ofFinite _
  -- u_{N/K} の代表 cocycle
  obtain ⟨c, hc, -⟩ := normalizedH2Representative_exists A (eA.hom uK)
  -- 制限 cocycle は u_{N/L} を代表する（要石）
  let cB := groupCohomology.mapCocycles₂ φ ψ c
  have hclassB : groupCohomology.H2π B cB = eB.hom uL := by
    have h1 := ConcreteCategory.congr_hom
      (groupCohomology.H2π_comp_map (f := φ) (φ := ψ)) c
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
    have h2 : groupCohomology.map φ ψ 2 (eA.hom uK) = eB.hom uL := by
      have hk := fundamentalClassGeneralOfCoeff_compositumTateRes R
        (k := K) (L := L) (M := N)
      have h3 := compositumTateResOfCoeff_toGroup R
        (k := K) (L := L) (U := N) (W := N) uK
      calc
        groupCohomology.map φ ψ 2 (eA.hom uK) =
            eB.hom (compositumTateResOfCoeff R
              (k := K) (L := L) (U := N) (W := N) uK) :=
          h3.symm
        _ = eB.hom uL := congrArg eB.hom hk
    calc
      groupCohomology.H2π B cB =
          groupCohomology.map φ ψ 2 (groupCohomology.H2π A c) := h1.symm
      _ = groupCohomology.map φ ψ 2 (eA.hom uK) := by rw [hc]
      _ = eB.hom uL := h2
  -- 評価補題
  have huKrep : eA.inv (groupCohomology.H2π A c) = uK := by
    rw [hc]
    exact eA.hom_inv_id_apply _
  have huLrep : eB.inv (groupCohomology.H2π B cB) = uL := by
    rw [hclassB]
    exact eB.hom_inv_id_apply _
  have hEvalA (y : tateCohomology
      (Rep.trivial R (N ≃ₐ[K] N) (ULift.{u} R)) (-2)) :
      nakayamaMapGeneral A uK y =
        nakayamaCocycleMap A c (tateMinusTwoTrivialIsoAbelianizationGeneral y) := by
    rw [← huKrep]
    change nakayamaMapGeneral A
        (((TateCohomology.isoGroupCohomology 2).app A).inv
          (groupCohomology.H2π A c)) y = _
    exact nakayamaMapGeneral_apply_of_representative A c y
  have hEvalB (y : tateCohomology
      (Rep.trivial R (N ≃ₐ[L] N) (ULift.{u} R)) (-2)) :
      nakayamaMapGeneral B uL y =
        nakayamaCocycleMap B cB (tateMinusTwoTrivialIsoAbelianizationGeneral y) := by
    rw [← huLrep]
    change nakayamaMapGeneral B
        (((TateCohomology.isoGroupCohomology 2).app B).inv
          (groupCohomology.H2π B cB)) y = _
    exact nakayamaMapGeneral_apply_of_representative B cB y
  -- (★)-橋: S_c(φ σ) = 剰余類相対ノルム(S_{cB}(σ))
  have hbridge (σ : N ≃ₐ[L] N) :
      nakayamaCocycleSum A c (φ σ) =
        ∑ q : (N ≃ₐ[K] N) ⧸ H, A.ρ q.out (nakayamaCocycleSum B cB σ) := by
    have hres : nakayamaCocycleSum B cB σ =
        nakayamaCocycleSum (Rep.res H.subtype A)
          (groupCohomology.mapCocycles₂ H.subtype (𝟙 (Rep.res H.subtype A)) c)
          (e.symm σ) := by
      rw [nakayamaCocycleSum, nakayamaCocycleSum]
      rw [← Equiv.sum_comp e.toEquiv]
      apply Finset.sum_congr rfl
      intro h _
      change ψ.hom.toLinearMap (c (φ (e h), φ σ)) = c (((h : N ≃ₐ[K] N)), _)
      rw [compositumRestrictionHom_eq_val (K := K) (e h),
        compositumRestrictionHom_eq_val (K := K) σ]
      rw [e.symm_apply_apply]
      rfl
    rw [hres]
    rw [nakayamaCocycleSum_corestriction A H c (e.symm σ)]
    congr 1
    rw [compositumRestrictionHom_eq_val (K := K) σ]
  -- 生成元レベルの核心
  have hcore (σ : N ≃ₐ[L] N) :
      nakayamaCocycleMap A c (Additive.ofMul (Abelianization.of (φ σ))) =
        tateZeroUnitsCorestrictionOfCoeff R (K := K) (L := L) (N := N)
          (nakayamaCocycleMap B cB (Additive.ofMul (Abelianization.of σ))) := by
    letI : Module R A := A.hV2
    letI : Module R B := B.hV2
    let xA : LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 A).g) :=
      ⟨nakayamaCocycleSum A c (φ σ), by
        rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants A c (φ σ)⟩
    let xB : LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 B).g) :=
      ⟨nakayamaCocycleSum B cB σ, by
        rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants B cB σ⟩
    have hnakA : nakayamaCocycleMap A c
        (Additive.ofMul (Abelianization.of (φ σ))) =
        Rep.TateLowDegree.tateH0π A xA := rfl
    have hnakB : nakayamaCocycleMap B cB
        (Additive.ofMul (Abelianization.of σ)) =
        Rep.TateLowDegree.tateH0π B xB := rfl
    rw [hnakA, hnakB]
    -- rep 公式
    obtain ⟨vK, hvKval, hvKcls⟩ :=
      tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff R (k := K) (L := N) xA
    obtain ⟨vL, hvLval, hvLcls⟩ :=
      tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff R (k := L) (L := N) xB
    -- 単数レベルの鍵: vK = N_{L/K}(vL)
    have hkey : vK = fieldNormUnits (k := K) (L := L) vL := by
      have hinj : Function.Injective
          (Units.map (algebraMap K N).toMonoidHom) := by
        intro a b hab
        apply Units.ext
        exact (algebraMap K N).injective (congrArg Units.val hab)
      apply hinj
      rw [hvKval]
      -- 右辺の像 = ∏_q q.out • ι_L(vL) = (★)-橋の右辺
      apply Units.ext
      have hC2 : ((Units.map (algebraMap K N).toMonoidHom
          (fieldNormUnits (k := K) (L := L) vL) : Nˣ) : N) =
          ∏ q : (N ≃ₐ[K] N) ⧸ H, q.out (algebraMap L N (vL : Lˣ)) := by
        change algebraMap K N (Algebra.norm K ((vL : Lˣ) : L)) = _
        exact (prod_quotient_out_algebraMap
          (K := K) (L := L) (N := N) ((vL : Lˣ) : L)).symm
      have hsum : (Additive.toMul (α := Nˣ) xA.1 : Nˣ) =
          ∏ q : (N ≃ₐ[K] N) ⧸ H,
            q.out • (Additive.toMul (α := Nˣ) xB.1 : Nˣ) :=
        congrArg (Additive.toMul (α := Nˣ)) (hbridge σ)
      calc
        ((Additive.toMul (α := Nˣ) xA.1 : Nˣ) : N) =
            ((∏ q : (N ≃ₐ[K] N) ⧸ H,
              q.out • (Additive.toMul (α := Nˣ) xB.1 : Nˣ) : Nˣ) : N) := by
          exact_mod_cast congrArg Units.val hsum
        _ = ∏ q : (N ≃ₐ[K] N) ⧸ H,
            ((q.out • (Additive.toMul (α := Nˣ) xB.1 : Nˣ) : Nˣ) : N) := by
          rw [← Units.coeHom_apply, map_prod]
          rfl
        _ = ∏ q : (N ≃ₐ[K] N) ⧸ H,
            q.out (algebraMap L N ((vL : Lˣ) : L)) := by
          apply Finset.prod_congr rfl
          intro q _
          rw [coe_galSMulUnits]
          congr 1
          have := congrArg (fun w : Nˣ => (w : N)) hvLval
          exact this.symm
        _ = ((Units.map (algebraMap K N).toMonoidHom
            (fieldNormUnits (k := K) (L := L) vL) : Nˣ) : N) := hC2.symm
    -- 類の等式へ
    apply (ModuleCat.mono_iff_injective
      (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)).hom).mp inferInstance
    rw [hvKcls, tateZeroUnitsCorestrictionOfCoeff_normQuotient, hvLcls]
    change Additive.ofMul _ = Additive.ofMul
      (normQuotientCorestriction (K := K) (L := L) (N := N)
        ((QuotientGroup.mk' _) vL))
    rw [normQuotientCorestriction_mk, hkey]
    rfl
  -- 組立: hom_ext と生成元帰着
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change nakayamaMapGeneral A uK
      (tateMinusTwoTrivialMapGeneral (R := R) φ y) =
    tateZeroUnitsCorestrictionOfCoeff R (K := K) (L := L) (N := N)
      (nakayamaMapGeneral B uL y)
  rw [hEvalA, hEvalB, tateMinusTwoTrivialIsoAbelianizationGeneral_map]
  -- Abelianization.of は全射なので生成元計算 hcore に帰着
  obtain ⟨σ, hσ⟩ : ∃ σ : (N ≃ₐ[L] N),
      Abelianization.of σ =
        Additive.toMul (α := Abelianization (N ≃ₐ[L] N))
          (tateMinusTwoTrivialIsoAbelianizationGeneral y) :=
    QuotientGroup.mk_surjective
      (Additive.toMul (α := Abelianization (N ≃ₐ[L] N))
        (tateMinusTwoTrivialIsoAbelianizationGeneral y))
  have hz : tateMinusTwoTrivialIsoAbelianizationGeneral y =
      Additive.ofMul (Abelianization.of σ) := by
    rw [hσ]
    rfl
  rw [hz]
  have hmapof : (Abelianization.map φ).toAdditive
      (Additive.ofMul (Abelianization.of σ)) =
      Additive.ofMul (Abelianization.of (φ σ)) := by
    change Additive.ofMul ((Abelianization.map φ) (Abelianization.of σ)) = _
    rw [Abelianization.map_of]
  rw [hmapof]
  exact hcore σ

end CorestrictionOfCoeff

end LocalFieldBasics
