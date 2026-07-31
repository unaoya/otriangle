import Otriangle.LFB.GaloisAction.LocalArtinDensity
import Otriangle.LFB.GaloisAction.FiniteArtinConeUnramified
import Otriangle.LFB.GaloisAction.AbsoluteInertiaUnramifiedRestriction
import Otriangle.LFB.GaloisAction.LocalArtinUnitInertia
import Otriangle.LFB.GaloisAction.LocalArtinUnitTopology
import Otriangle.LFB.GaloisAction.CanonicalUnramifiedFiniteAbelian

/-!
# Finite inertia coordinates represented by integer units

Every finite abelian coordinate of an abelianized inertia element is represented by an integer
unit under the finite Artin map.  The proof adjoins a canonical unramified layer of matching degree,
uses its Frobenius coordinate to detect divisibility of the order, and corrects an arbitrary Artin
representative by a power of an order-one element.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits
open ValuativeRel
open scoped ValuativeRel IsMulCommutative

noncomputable section

namespace LocalFieldBasics

universe u

/-- Recover canonical unramifiedness after installing the finite-extension local-field package. -/
private theorem canonicalFiniteAbelian_finiteExtensionPackage_unramified
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    let A := canonicalUnramifiedFiniteAbelian (k := k) d
    let P := finiteExtensionLocalPackage k A.1
    letI : ValuativeRel A.1 := P.valuativeRelE
    letI : TopologicalSpace A.1 := P.topologicalSpaceE
    letI : IsNonarchimedeanLocalField A.1 := P.localFieldE
    letI : ValuativeExtension k A.1 := P.valuativeExtensionKE
    IsUnramifiedLocalExt k A.1 := by
  dsimp only
  let A := canonicalUnramifiedFiniteAbelian (k := k) d
  let P := finiteExtensionLocalPackage k A.1
  letI : ValuativeRel A.1 := P.valuativeRelE
  letI : TopologicalSpace A.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField A.1 := P.localFieldE
  letI : ValuativeExtension k A.1 := P.valuativeExtensionKE
  exact (canonicalUnramifiedLayer_package (k := k) d).unramified

/-- The packaged canonical finite abelian layer has its prescribed degree. -/
private theorem canonicalFiniteAbelian_finrank
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (d : CanonicalUnramifiedDegree) :
    Module.finrank k
      (canonicalUnramifiedFiniteAbelian (k := k) d).1 = d.val := by
  exact (canonicalUnramifiedLayer_package (k := k) d).finrank_eq

/-- Finite-abelian restriction agrees pointwise with restriction from the ambient closure. -/
private theorem finiteAbelianGalFunctor_map_restrictNormal
    {k : Type u} [Field k]
    {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
    (h : E.1 ≤ M.1)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ((finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k)).map
      (homOfLE h).op) ((AlgEquiv.restrictNormalHom M.1) σ) =
        (AlgEquiv.restrictNormalHom E.1) σ := by
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsAbelianGalois k M.1 := M.2
  letI : Algebra E.1 M.1 :=
    RingHom.toAlgebra (Subsemiring.inclusion h)
  letI : IsScalarTower k E.1 M.1 :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsScalarTower k M.1 (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsScalarTower E.1 M.1 (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  change (AlgEquiv.restrictNormalHom E.1)
      ((AlgEquiv.restrictNormalHom M.1) σ) =
    (AlgEquiv.restrictNormalHom E.1) σ
  exact (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E.1 M.1 σ).symm

/-- Every finite abelian coordinate of an abelianized inertia element is represented by an
integer unit under the finite Artin map. -/
theorem finiteProjection_mem_integerUnitsArtin_image_of_mem_inertia
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))
    (y : TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    (hy : y ∈ inertiaImage (k := k)) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k) y) ∈
      (finiteLayerArtinHom (k := k) p E) ''
        Set.range (integerUnitsHom k) := by
  let n : CanonicalUnramifiedDegree :=
    { val := Module.finrank k E.1
      ne_zero := Module.finrank_pos.ne' }
  let U := canonicalUnramifiedFiniteAbelian (k := k) n
  let M := (finiteAbelian_sup E U).1
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsAbelianGalois k U.1 := U.2
  letI : IsAbelianGalois k M.1 := M.2
  letI : IsScalarTower k M.1 (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective y
  change topologicalAbelianizationMk σ = y at hσ
  let τM : M.1 ≃ₐ[k] M.1 := (AlgEquiv.restrictNormalHom M.1) σ
  obtain ⟨x, hx⟩ := finiteLayerArtinHom_surjective (k := k) p M
    τM
  have hUM : U.1 ≤ M.1 := (finiteAbelian_sup E U).2.2.1
  have hEM : E.1 ≤ M.1 := (finiteAbelian_sup E U).2.1
  have hArtinU : finiteLayerArtinHom (k := k) p U x =
      (AlgEquiv.restrictNormalHom U.1) σ := by
    let r := ((finiteAbelianGalFunctor
      (k := k) (K := AlgebraicClosure k)).map (homOfLE hUM).op)
    have hcompat : r (finiteLayerArtinHom (k := k) p M x) =
        finiteLayerArtinHom (k := k) p U x :=
      finiteLayerArtinHom_compatible (k := k) p hUM x
    have hmap : r (finiteLayerArtinHom (k := k) p M x) =
        r τM := congrArg r hx
    have hambient0 := finiteAbelianGalFunctor_map_restrictNormal
      (E := U) (M := M) hUM σ
    have hambient : r τM = (AlgEquiv.restrictNormalHom U.1) σ := by
      exact hambient0
    exact hcompat.symm.trans (hmap.trans hambient)
  have hArtinE : finiteLayerArtinHom (k := k) p E x =
      (limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k) y) := by
    have hrestrict : finiteLayerArtinHom (k := k) p E x =
        (AlgEquiv.restrictNormalHom E.1) σ := by
      let r := ((finiteAbelianGalFunctor
        (k := k) (K := AlgebraicClosure k)).map (homOfLE hEM).op)
      have hcompat : r (finiteLayerArtinHom (k := k) p M x) =
          finiteLayerArtinHom (k := k) p E x :=
        finiteLayerArtinHom_compatible (k := k) p hEM x
      have hmap : r (finiteLayerArtinHom (k := k) p M x) =
          r τM := congrArg r hx
      have hambient0 := finiteAbelianGalFunctor_map_restrictNormal
        (E := E) (M := M) hEM σ
      have hambient : r τM = (AlgEquiv.restrictNormalHom E.1) σ := by
        exact hambient0
      exact hcompat.symm.trans (hmap.trans hambient)
    calc
      finiteLayerArtinHom (k := k) p E x =
          (AlgEquiv.restrictNormalHom E.1) σ := hrestrict
      _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y) := by
        rw [← hσ]
        exact (absoluteAbelianizationToLimit_proj_mk E σ).symm
  have hfrob : frobProj (k := k) y = 1 := by
    exact hy
  have habs : absoluteResidueGalHom (k := k) σ = 1 := by
    rw [← hσ] at hfrob
    simpa only [frobProj_mk] using hfrob
  letI : IsGalois k
      ↥(canonicalUnramifiedLayer (k := k) n.val) :=
    (canonicalUnramifiedLayer_package (k := k) n).isGalois
  have hrestrictU : (AlgEquiv.restrictNormalHom U.1) σ = 1 := by
    change (AlgEquiv.restrictNormalHom
      ↥(canonicalUnramifiedLayer (k := k) n.val)) σ = 1
    exact canonicalUnramifiedRestriction_eq_one_of_absoluteResidue_eq_one
      p n σ habs
  have hArtinU_one : finiteLayerArtinHom (k := k) p U x = 1 :=
    hArtinU.trans hrestrictU
  let PU := finiteExtensionLocalPackage k U.1
  letI : ValuativeRel U.1 := PU.valuativeRelE
  letI : TopologicalSpace U.1 := PU.topologicalSpaceE
  letI : IsNonarchimedeanLocalField U.1 := PU.localFieldE
  letI : ValuativeExtension k U.1 := PU.valuativeExtensionKE
  letI : IsAbelianGalois k U.1 := U.2
  letI : IsScalarTower ℚ_[p] k U.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] U.1 :=
    FiniteDimensional.trans ℚ_[p] k U.1
  letI : ValuativeExtension ℚ_[p] U.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := U.1)
  have hUnram : IsUnramifiedLocalExt k U.1 := by
    exact canonicalFiniteAbelian_finiteExtensionPackage_unramified
      (k := k) n
  have hUdegree : Module.finrank k U.1 = n.val :=
    canonicalFiniteAbelian_finrank (k := k) n
  have hUnramFormula :=
    finiteArtinCone_apply_eq_arithFrobenius_zpow p U hUnram x
  have hFrobPow : arithFrobenius k U.1 hUnram ^
      Multiplicative.toAdd (ordHom k x) = 1 :=
    hUnramFormula.symm.trans hArtinU_one
  have hUnramCoord := congrArg (unramifiedGalZMod hUnram) hFrobPow
  rw [map_zpow] at hUnramCoord
  rw [unramifiedGalZMod_frobenius] at hUnramCoord
  have hmapOne : unramifiedGalZMod hUnram
      (1 : U.1 ≃ₐ[k] U.1) = 1 := (unramifiedGalZMod hUnram).map_one
  rw [hmapOne] at hUnramCoord
  have hordModU :
      (((Multiplicative.toAdd (ordHom k x) : ℤ) :
        ZMod (Module.finrank k U.1))) = 0 := by
    have h := congrArg Multiplicative.toAdd hUnramCoord
    simpa using h
  have hUdegree_dvd_ord : (Module.finrank k U.1 : ℤ) ∣
      Multiplicative.toAdd (ordHom k x) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd
      (Multiplicative.toAdd (ordHom k x))
        (Module.finrank k U.1)).mp hordModU
  have hn_dvd_ord : (n.val : ℤ) ∣
      Multiplicative.toAdd (ordHom k x) := by
    rw [← hUdegree]
    exact hUdegree_dvd_ord
  let m : ℤ := Multiplicative.toAdd (ordHom k x)
  obtain ⟨π, hπ⟩ := ordHom_surjective (L := k)
    (Multiplicative.ofAdd (1 : ℤ))
  let xunit : kˣ := x * π ^ (-m)
  have hxunit_ord : ordHom k xunit = 1 := by
    apply Multiplicative.toAdd.injective
    simp [xunit, m, hπ]
  have hxunit_range : xunit ∈ (integerUnitsHom k).range := by
    rw [integerUnitsHom_range_eq_ordHom_ker]
    exact MonoidHom.mem_ker.mpr hxunit_ord
  obtain ⟨u, hu⟩ := hxunit_range
  let g := finiteLayerArtinHom (k := k) p E π
  letI : Fintype (E.1 ≃ₐ[k] E.1) := Fintype.ofFinite _
  have hcard : Fintype.card (E.1 ≃ₐ[k] E.1) = n.val := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
  have hg_nat : g ^ n.val = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hg_int : g ^ (n.val : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hg_nat
  obtain ⟨q, hmq⟩ := hn_dvd_ord
  have hg_neg_m : g ^ (-m) = 1 := by
    have hm : m = (n.val : ℤ) * q := hmq
    rw [hm]
    rw [show -((n.val : ℤ) * q) = (n.val : ℤ) * (-q) by ring]
    rw [zpow_mul, hg_int, one_zpow]
  refine ⟨xunit, ⟨u, hu⟩, ?_⟩
  calc
    finiteLayerArtinHom (k := k) p E xunit =
        finiteLayerArtinHom (k := k) p E x * g ^ (-m) := by
      simp only [xunit, map_mul, map_zpow, g]
    _ = finiteLayerArtinHom (k := k) p E x := by rw [hg_neg_m, mul_one]
    _ = _ := hArtinE

/-- The finite Artin image of the integer units is exactly the coordinate image of abelianized
inertia. -/
theorem finiteLayerArtin_integerUnits_image_eq_inertiaProjection_image
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteLayerArtinHom (k := k) p E) ''
        Set.range (integerUnitsHom k) =
      (fun y : TopologicalAbelianization
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) =>
        (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y)) ''
        (inertiaImage (k := k) : Set _) := by
  ext z
  constructor
  · rintro ⟨x, hxunit, rfl⟩
    let y := localArtinMap (k := k) p x
    have hy : y ∈ inertiaImage (k := k) :=
      localArtinMap_integerUnits_image_subset_inertiaImage
        (k := k) p ⟨x, hxunit, rfl⟩
    refine ⟨y, hy, ?_⟩
    dsimp only [y]
    rw [show absoluteAbelianizationToLimit (k := k)
        (localArtinMap (k := k) p x) = finiteArtinConeLift (k := k) p x from
      DFunLike.congr_fun
        (absoluteAbelianizationToLimit_comp_localArtinMap (k := k) p) x]
    exact finiteArtinConeLift_π (k := k) p E x
  · rintro ⟨y, hy, rfl⟩
    exact finiteProjection_mem_integerUnitsArtin_image_of_mem_inertia
      (k := k) p E y hy

/-! ## Finite inertia coordinates over an arbitrary integer coefficient ring

The statements above pin the base field to `Type 0` through the finite Artin homomorphisms.  The
companions below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for a
base field in any universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Every finite abelian coordinate of an abelianized inertia element is represented by an
integer unit under the finite Artin map. -/
theorem finiteProjectionOfCoeff_mem_integerUnitsArtin_image_of_mem_inertia
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))
    (y : TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    (hy : y ∈ inertiaImage (k := k)) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k) y) ∈
      (finiteLayerArtinHomOfCoeff R (k := k) p E) ''
        Set.range (integerUnitsHom k) := by
  let n : CanonicalUnramifiedDegree :=
    { val := Module.finrank k E.1
      ne_zero := Module.finrank_pos.ne' }
  let U := canonicalUnramifiedFiniteAbelian (k := k) n
  let M := (finiteAbelian_sup E U).1
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsAbelianGalois k U.1 := U.2
  letI : IsAbelianGalois k M.1 := M.2
  letI : IsScalarTower k M.1 (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective y
  change topologicalAbelianizationMk σ = y at hσ
  let τM : M.1 ≃ₐ[k] M.1 := (AlgEquiv.restrictNormalHom M.1) σ
  obtain ⟨x, hx⟩ := finiteLayerArtinHomOfCoeff_surjective R (k := k) p M
    τM
  have hUM : U.1 ≤ M.1 := (finiteAbelian_sup E U).2.2.1
  have hEM : E.1 ≤ M.1 := (finiteAbelian_sup E U).2.1
  have hArtinU : finiteLayerArtinHomOfCoeff R (k := k) p U x =
      (AlgEquiv.restrictNormalHom U.1) σ := by
    let r := ((finiteAbelianGalFunctor
      (k := k) (K := AlgebraicClosure k)).map (homOfLE hUM).op)
    have hcompat : r (finiteLayerArtinHomOfCoeff R (k := k) p M x) =
        finiteLayerArtinHomOfCoeff R (k := k) p U x :=
      finiteLayerArtinHomOfCoeff_compatible R (k := k) p hUM x
    have hmap : r (finiteLayerArtinHomOfCoeff R (k := k) p M x) =
        r τM := congrArg r hx
    have hambient0 := finiteAbelianGalFunctor_map_restrictNormal
      (E := U) (M := M) hUM σ
    have hambient : r τM = (AlgEquiv.restrictNormalHom U.1) σ := by
      exact hambient0
    exact hcompat.symm.trans (hmap.trans hambient)
  have hArtinE : finiteLayerArtinHomOfCoeff R (k := k) p E x =
      (limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k) y) := by
    have hrestrict : finiteLayerArtinHomOfCoeff R (k := k) p E x =
        (AlgEquiv.restrictNormalHom E.1) σ := by
      let r := ((finiteAbelianGalFunctor
        (k := k) (K := AlgebraicClosure k)).map (homOfLE hEM).op)
      have hcompat : r (finiteLayerArtinHomOfCoeff R (k := k) p M x) =
          finiteLayerArtinHomOfCoeff R (k := k) p E x :=
        finiteLayerArtinHomOfCoeff_compatible R (k := k) p hEM x
      have hmap : r (finiteLayerArtinHomOfCoeff R (k := k) p M x) =
          r τM := congrArg r hx
      have hambient0 := finiteAbelianGalFunctor_map_restrictNormal
        (E := E) (M := M) hEM σ
      have hambient : r τM = (AlgEquiv.restrictNormalHom E.1) σ := by
        exact hambient0
      exact hcompat.symm.trans (hmap.trans hambient)
    calc
      finiteLayerArtinHomOfCoeff R (k := k) p E x =
          (AlgEquiv.restrictNormalHom E.1) σ := hrestrict
      _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y) := by
        rw [← hσ]
        exact (absoluteAbelianizationToLimit_proj_mk E σ).symm
  have hfrob : frobProj (k := k) y = 1 := by
    exact hy
  have habs : absoluteResidueGalHom (k := k) σ = 1 := by
    rw [← hσ] at hfrob
    simpa only [frobProj_mk] using hfrob
  letI : IsGalois k
      ↥(canonicalUnramifiedLayer (k := k) n.val) :=
    (canonicalUnramifiedLayer_package (k := k) n).isGalois
  have hrestrictU : (AlgEquiv.restrictNormalHom U.1) σ = 1 := by
    change (AlgEquiv.restrictNormalHom
      ↥(canonicalUnramifiedLayer (k := k) n.val)) σ = 1
    exact canonicalUnramifiedRestriction_eq_one_of_absoluteResidue_eq_one
      p n σ habs
  have hArtinU_one : finiteLayerArtinHomOfCoeff R (k := k) p U x = 1 :=
    hArtinU.trans hrestrictU
  let PU := finiteExtensionLocalPackage k U.1
  letI : ValuativeRel U.1 := PU.valuativeRelE
  letI : TopologicalSpace U.1 := PU.topologicalSpaceE
  letI : IsNonarchimedeanLocalField U.1 := PU.localFieldE
  letI : ValuativeExtension k U.1 := PU.valuativeExtensionKE
  letI : IsAbelianGalois k U.1 := U.2
  letI : IsScalarTower ℚ_[p] k U.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] U.1 :=
    FiniteDimensional.trans ℚ_[p] k U.1
  letI : ValuativeExtension ℚ_[p] U.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := U.1)
  have hUnram : IsUnramifiedLocalExt k U.1 := by
    exact canonicalFiniteAbelian_finiteExtensionPackage_unramified
      (k := k) n
  have hUdegree : Module.finrank k U.1 = n.val :=
    canonicalFiniteAbelian_finrank (k := k) n
  have hUnramFormula :=
    finiteArtinConeOfCoeff_apply_eq_arithFrobenius_zpow R p U hUnram x
  have hFrobPow : arithFrobenius k U.1 hUnram ^
      Multiplicative.toAdd (ordHom k x) = 1 :=
    hUnramFormula.symm.trans hArtinU_one
  have hUnramCoord := congrArg (unramifiedGalZMod hUnram) hFrobPow
  rw [map_zpow] at hUnramCoord
  rw [unramifiedGalZMod_frobenius] at hUnramCoord
  have hmapOne : unramifiedGalZMod hUnram
      (1 : U.1 ≃ₐ[k] U.1) = 1 := (unramifiedGalZMod hUnram).map_one
  rw [hmapOne] at hUnramCoord
  have hordModU :
      (((Multiplicative.toAdd (ordHom k x) : ℤ) :
        ZMod (Module.finrank k U.1))) = 0 := by
    have h := congrArg Multiplicative.toAdd hUnramCoord
    simpa using h
  have hUdegree_dvd_ord : (Module.finrank k U.1 : ℤ) ∣
      Multiplicative.toAdd (ordHom k x) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd
      (Multiplicative.toAdd (ordHom k x))
        (Module.finrank k U.1)).mp hordModU
  have hn_dvd_ord : (n.val : ℤ) ∣
      Multiplicative.toAdd (ordHom k x) := by
    rw [← hUdegree]
    exact hUdegree_dvd_ord
  let m : ℤ := Multiplicative.toAdd (ordHom k x)
  obtain ⟨π, hπ⟩ := ordHom_surjective (L := k)
    (Multiplicative.ofAdd (1 : ℤ))
  let xunit : kˣ := x * π ^ (-m)
  have hxunit_ord : ordHom k xunit = 1 := by
    apply Multiplicative.toAdd.injective
    simp [xunit, m, hπ]
  have hxunit_range : xunit ∈ (integerUnitsHom k).range := by
    rw [integerUnitsHom_range_eq_ordHom_ker]
    exact MonoidHom.mem_ker.mpr hxunit_ord
  obtain ⟨u, hu⟩ := hxunit_range
  let g := finiteLayerArtinHomOfCoeff R (k := k) p E π
  letI : Fintype (E.1 ≃ₐ[k] E.1) := Fintype.ofFinite _
  have hcard : Fintype.card (E.1 ≃ₐ[k] E.1) = n.val := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
  have hg_nat : g ^ n.val = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hg_int : g ^ (n.val : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hg_nat
  obtain ⟨q, hmq⟩ := hn_dvd_ord
  have hg_neg_m : g ^ (-m) = 1 := by
    have hm : m = (n.val : ℤ) * q := hmq
    rw [hm]
    rw [show -((n.val : ℤ) * q) = (n.val : ℤ) * (-q) by ring]
    rw [zpow_mul, hg_int, one_zpow]
  refine ⟨xunit, ⟨u, hu⟩, ?_⟩
  calc
    finiteLayerArtinHomOfCoeff R (k := k) p E xunit =
        finiteLayerArtinHomOfCoeff R (k := k) p E x * g ^ (-m) := by
      simp only [xunit, map_mul, map_zpow, g]
    _ = finiteLayerArtinHomOfCoeff R (k := k) p E x := by rw [hg_neg_m, mul_one]
    _ = _ := hArtinE

/-- The finite Artin image of the integer units is exactly the coordinate image of abelianized
inertia. -/
theorem finiteLayerArtinOfCoeff_integerUnits_image_eq_inertiaProjection_image
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteLayerArtinHomOfCoeff R (k := k) p E) ''
        Set.range (integerUnitsHom k) =
      (fun y : TopologicalAbelianization
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) =>
        (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) y)) ''
        (inertiaImage (k := k) : Set _) := by
  ext z
  constructor
  · rintro ⟨x, hxunit, rfl⟩
    let y := localArtinMapOfCoeff R (k := k) p x
    have hy : y ∈ inertiaImage (k := k) :=
      localArtinMapOfCoeff_integerUnits_image_subset_inertiaImage
        R (k := k) p ⟨x, hxunit, rfl⟩
    refine ⟨y, hy, ?_⟩
    dsimp only [y]
    rw [show absoluteAbelianizationToLimit (k := k)
        (localArtinMapOfCoeff R (k := k) p x) =
          finiteArtinConeLiftOfCoeff R (k := k) p x from
      DFunLike.congr_fun
        (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff R (k := k) p) x]
    exact finiteArtinConeLiftOfCoeff_π R (k := k) p E x
  · rintro ⟨y, hy, rfl⟩
    exact finiteProjectionOfCoeff_mem_integerUnitsArtin_image_of_mem_inertia
      R (k := k) p E y hy


end OfCoeff

end LocalFieldBasics
