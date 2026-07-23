import Otriangle.LFB.GaloisAction.FundamentalClassRestriction
import Otriangle.LFB.GaloisAction.CorestrictionEndpoints
import Otriangle.LFB.Tate.NakayamaTransfer
import Otriangle.LFB.Tate.TateTransport

/-!
# Transfer naturality of the fundamental-class Nakayama map

This module proves the transfer side of the Nakayama square on a finite Galois roof
`K ⊂ L ⊂ N`.  The literal fixing subgroup of `Gal(N/K)` is transported to `Gal(N/L)`, while
degree-zero Tate classes are expressed in the corresponding field-norm quotient coordinates.

## Main results

* `LocalFieldBasics.tateZeroUnitsBaseInclusion`: base-field inclusion on degree-zero unit Tate
  cohomology.
* `LocalFieldBasics.tateZeroUnitsBaseInclusion_normQuotient`: its field-norm quotient formula.
* `LocalFieldBasics.fundamentalClassGeneral_nakayamaMap_transfer`: the finite-roof transfer
  square for the canonical local fundamental class.
-/

open CategoryTheory Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

/-- The finite structure on the literal fixing subgroup used throughout the finite-roof
transport. -/
private noncomputable local instance nakayamaTransferRelativeFixingSubgroupFintype
    {K L N : Type} [Field K] [Field L] [Field N]
    [Algebra K L] [Algebra K N] [FiniteDimensional K N]
    [Algebra L N] [IsScalarTower K L N] :
    Fintype (relativeFixingSubgroup (K := K) (L := L) (N := N)) :=
  Fintype.ofFinite _

/-- The finite structure on the quotient by the literal fixing subgroup used by restriction in
low Tate degrees. -/
private noncomputable local instance nakayamaTransferRelativeFixingQuotientFintype
    {K L N : Type} [Field K] [Field L] [Field N]
    [Algebra K L] [Algebra K N] [FiniteDimensional K N]
    [Algebra L N] [IsScalarTower K L N] :
    Fintype ((N ≃ₐ[K] N) ⧸
      relativeFixingSubgroup (K := K) (L := L) (N := N)) :=
  Fintype.ofFinite _

section RelativeTransport

variable {K L N : Type}
  [Field K] [Field L] [Field N]
  [Algebra K L]
  [Algebra K N] [FiniteDimensional K N]
  [Algebra L N] [FiniteDimensional L N]
  [IsScalarTower K L N]

/-- The coefficient morphism from the restricted absolute Galois-unit representation to the
relative Galois-unit representation; its carrier map is the identity on `Additive Nˣ`. -/
private noncomputable def relativeGalUnitsHom :
    Rep.res
        (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)).symm.toMonoidHom
        (Rep.res
          (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
          (galUnits K N)) ⟶
      galUnits L N := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  rfl

/-- Tate cohomology transport from the literal fixing subgroup to the relative Galois group in
an arbitrary integral degree. -/
private noncomputable def relativeGalUnitsTateIso (n : ℤ) :
    tateCohomology
        (Rep.res
          (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
          (galUnits K N)) n ≅
      tateCohomology (galUnits L N) n :=
  tateIsoOfMulEquiv
    (Rep.res
      (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
      (galUnits K N))
    (galUnits L N)
    (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N))
    (LinearEquiv.refl ℤ (Additive Nˣ)) (by intro h x; rfl) n

/-- The positive-degree specialization of fixing-subgroup transport, expressed directly through
ordinary group cohomology to avoid the integral-degree recursion wrapper. -/
private noncomputable def relativeGalUnitsH2Iso :
    tateCohomology
        (Rep.res
          (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
          (galUnits K N)) 2 ≅
      tateCohomology (galUnits L N) 2 :=
  (TateCohomology.isoGroupCohomology 2).app
      (Rep.res
        (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
        (galUnits K N)) ≪≫
    groupCohomology.mapIso
      (A := galUnits L N)
      (B := Rep.res
        (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
        (galUnits K N))
      (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N))
      (LinearEquiv.refl ℤ (Additive Nˣ))
      (by intro h; apply LinearMap.ext; intro x; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology 2).app (galUnits L N)).symm

/-- Transport a degree-two cocycle from the literal fixing subgroup to the relative Galois
group. -/
private noncomputable def relativeGalUnitsCocycle
    (c : groupCohomology.cocycles₂
      (Rep.res
        (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
        (galUnits K N))) :
    groupCohomology.cocycles₂ (galUnits L N) :=
  groupCohomology.mapCocycles₂
    (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)).symm.toMonoidHom
    (relativeGalUnitsHom (K := K) (L := L) (N := N)) c

/-- The transported chosen cocycle represents the image under the positive-degree Tate
transport.

Proved by combining `groupCohomology.H2π_comp_map_apply` with the defining property of
`tateH2Representative`. -/
private theorem relativeGalUnitsCocycle_represents
    (uH : tateCohomology
      (Rep.res
        (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
        (galUnits K N)) 2) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits L N)).inv
        (groupCohomology.H2π (galUnits L N)
          (relativeGalUnitsCocycle (K := K) (L := L) (N := N)
            (tateH2Representative
              (Rep.res
                (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
                (galUnits K N)) uH))) =
      (relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom uH := by
  let A := Rep.res
    (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype (galUnits K N)
  let B := galUnits L N
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  let ψ := relativeGalUnitsHom (K := K) (L := L) (N := N)
  let c : groupCohomology.cocycles₂ A :=
    (tateH2Representative A uH : groupCohomology.cocycles₂ A)
  apply congrArg ((TateCohomology.isoGroupCohomology 2).app B).inv
  change groupCohomology.H2π B
      (relativeGalUnitsCocycle (K := K) (L := L) (N := N) c) =
    groupCohomology.map e.symm.toMonoidHom ψ 2
      ((TateCohomology.isoGroupCohomology 2).hom.app A uH)
  calc
    groupCohomology.H2π B
        (relativeGalUnitsCocycle (K := K) (L := L) (N := N) c) =
        groupCohomology.map e.symm.toMonoidHom ψ 2
          (groupCohomology.H2π A c) := by
      symm
      simpa only [relativeGalUnitsCocycle, A, B, e, ψ] using
        (groupCohomology.H2π_comp_map_apply
          (f := e.symm.toMonoidHom) (φ := ψ) c)
    _ = groupCohomology.map e.symm.toMonoidHom ψ 2
        ((TateCohomology.isoGroupCohomology 2).hom.app A uH) := by
      rw [(tateH2Representative A uH).property]

/-- The Nakayama map commutes with transport from the literal fixing subgroup to the relative
Galois group.

Proved by combining `nakayamaMap_apply_of_representative`, transport of the chosen degree-two
cocycle, the degree-zero endpoint `tateIsoOfMulEquiv_zero_tateH0π`, and reindexing the defining
cocycle sum along `relativeFixingSubgroupEquiv`. -/
private theorem relativeGalUnits_nakayamaMap_transport
    (uH : tateCohomology
      (Rep.res
        (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
        (galUnits K N)) 2) :
    tateMinusTwoTrivialMap
        (relativeFixingSubgroupEquiv
          (K := K) (L := L) (N := N)).toMonoidHom ≫
      nakayamaMap (galUnits L N)
        ((relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom uH) =
    nakayamaMap
        (Rep.res
          (relativeFixingSubgroup (K := K) (L := L) (N := N)).subtype
          (galUnits K N)) uH ≫
      (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom := by
  classical
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let A := Rep.res H.subtype (galUnits K N)
  let B := galUnits L N
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  let c : groupCohomology.cocycles₂ A :=
    (tateH2Representative A uH : groupCohomology.cocycles₂ A)
  let cB := relativeGalUnitsCocycle (K := K) (L := L) (N := N) c
  let eA := (TateCohomology.isoGroupCohomology 2).app A
  let eB := (TateCohomology.isoGroupCohomology 2).app B
  have huHrep : eA.inv (groupCohomology.H2π A c) = uH := by
    rw [(tateH2Representative A uH).property]
    exact eA.hom_inv_id_apply _
  have huBrep : eB.inv (groupCohomology.H2π B cB) =
      (relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom uH := by
    exact relativeGalUnitsCocycle_represents (K := K) (L := L) (N := N) uH
  have hEvalA (y : tateCohomology
      (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2)) :
      nakayamaMap A uH y =
        nakayamaCocycleMap A c
          (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huHrep]
    change nakayamaMap A
        (((TateCohomology.isoGroupCohomology 2).app A).inv
          (groupCohomology.H2π A c)) y = _
    exact nakayamaMap_apply_of_representative A c y
  have hEvalB (y : tateCohomology
      (Rep.trivial ℤ (N ≃ₐ[L] N) (ULift.{0} ℤ)) (-2)) :
      nakayamaMap B
          ((relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom uH) y =
        nakayamaCocycleMap B cB
          (tateMinusTwoTrivialIsoAbelianization y) := by
    rw [← huBrep]
    change nakayamaMap B
        (((TateCohomology.isoGroupCohomology 2).app B).inv
          (groupCohomology.H2π B cB)) y = _
    exact nakayamaMap_apply_of_representative B cB y
  have hcore (h : H) :
      nakayamaCocycleMap B cB
          (Additive.ofMul (Abelianization.of (e h))) =
        (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom
          (nakayamaCocycleMap A c
            (Additive.ofMul (Abelianization.of h))) := by
    letI : Module ℤ A := A.hV2
    letI : Module ℤ B := B.hV2
    let xA : LinearMap.ker
        (ModuleCat.Hom.hom (shortComplexH0 A).g) :=
      ⟨nakayamaCocycleSum A c h, by
        rw [tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants A c h⟩
    let xB : LinearMap.ker
        (ModuleCat.Hom.hom (shortComplexH0 B).g) :=
      ⟨nakayamaCocycleSum B cB (e h), by
        rw [tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants B cB (e h)⟩
    have hnakA : nakayamaCocycleMap A c
        (Additive.ofMul (Abelianization.of h)) =
        tateH0π A xA := rfl
    have hnakB : nakayamaCocycleMap B cB
        (Additive.ofMul (Abelianization.of (e h))) =
        tateH0π B xB := rfl
    rw [hnakA, hnakB]
    symm
    apply tateIsoOfMulEquiv_zero_tateH0π
      A B e (LinearEquiv.refl ℤ (Additive Nˣ)) (by intro g x; rfl) xA xB
    change (∑ k : H, c (k, h)) =
      ∑ g : (N ≃ₐ[L] N), c (e.symm g, e.symm (e h))
    rw [e.symm_apply_apply]
    exact (Equiv.sum_comp e.symm.toEquiv (fun k : H => c (k, h))).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change nakayamaMap B
      ((relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom uH)
        (tateMinusTwoTrivialMap e.toMonoidHom y) =
    (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom
      (nakayamaMap A uH y)
  rw [hEvalB, hEvalA, tateMinusTwoTrivialIsoAbelianization_map]
  obtain ⟨h, hh⟩ : ∃ h : H,
      Abelianization.of h =
        (tateMinusTwoTrivialIsoAbelianization y).toMul :=
    QuotientGroup.mk_surjective
      ((tateMinusTwoTrivialIsoAbelianization y).toMul)
  have hz : tateMinusTwoTrivialIsoAbelianization y =
      Additive.ofMul (Abelianization.of h) := by
    rw [hh]
    rfl
  rw [hz]
  have hmapof : (Abelianization.map e.toMonoidHom).toAdditive
      (Additive.ofMul (Abelianization.of h)) =
      Additive.ofMul (Abelianization.of (e h)) := by
    show Additive.ofMul
      ((Abelianization.map e.toMonoidHom) (Abelianization.of h)) = _
    rw [Abelianization.map_of]
    rfl
  rw [hmapof]
  exact hcore h

end RelativeTransport

section RelativeH2Restriction

variable {K L N : Type}
  [Field K] [Field L] [Field N]
  [Algebra K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [Algebra L N] [FiniteDimensional L N]
  [IsScalarTower K L N]

/-- Literal subgroup restriction followed by relative-group transport is the compositum Tate
restriction in degree two.

Proved by combining `groupCohomology.map_comp`, `groupCohomology.map_congr`, and
`compositumRestrictionHom_commutes`. -/
private theorem relativeGalUnitsH2Iso_tateRes2
    (x : tateCohomology (galUnits K N) 2) :
    (relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom
        (tateRes2 (galUnits K N)
          (relativeFixingSubgroup (K := K) (L := L) (N := N)) x) =
      compositumTateRes (k := K) (L := L) (U := N) (W := N) x := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  let eH := (TateCohomology.isoGroupCohomology 2).app
    (Rep.res H.subtype (galUnits K N))
  let eL := (TateCohomology.isoGroupCohomology 2).app (galUnits L N)
  let eK := (TateCohomology.isoGroupCohomology 2).app (galUnits K N)
  change eL.inv
      (groupCohomology.map e.symm.toMonoidHom
        (relativeGalUnitsHom (K := K) (L := L) (N := N)) 2
        (eH.hom (eH.inv
          (groupCohomology.map H.subtype (𝟙 _) 2 (eK.hom x))))) =
    eL.inv
      (groupCohomology.map
        (compositumRestrictionHom (k := K) (L := L) (U := N) (M := N))
        (compositumUnitsHom (k := K) (L := L) (U := N) (M := N)) 2
        (eK.hom x))
  rw [Iso.inv_hom_id_apply]
  apply congrArg (fun z => eL.inv z)
  change groupCohomology.map e.symm.toMonoidHom
      (relativeGalUnitsHom (K := K) (L := L) (N := N)) 2
      (groupCohomology.map H.subtype (𝟙 _) 2 (eK.hom x)) = _
  rw [← ConcreteCategory.comp_apply, ← groupCohomology.map_comp]
  apply ConcreteCategory.congr_hom
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro g
    apply AlgEquiv.ext
    intro y
    simpa [H, e, relativeFixingSubgroupEquiv] using
      (compositumRestrictionHom_commutes
        (k := K) (L := L) (U := N) (W := N) g y).symm
  · ext z
    rfl

end RelativeH2Restriction

section NormEndpoint

variable {K L N : Type}
  [Field K] [Field L] [Field N]
  [Algebra K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
  [IsScalarTower K L N]

/-- Base-field inclusion sends every norm from `N` to `K` into the norm subgroup from `N` to
`L`.

Proved by combining the transversal witness `tateHm1ResAux`, `norm_tateHm1ResAux`, reindexing
along `relativeFixingSubgroupEquiv`, and `repNorm_eq_algebraNorm` over both base fields. -/
private theorem fieldNormUnits_baseInclusion_mem_range (y : Nˣ) :
    Units.map (algebraMap K L).toMonoidHom
        (fieldNormUnits (k := K) (L := N) y) ∈
      (fieldNormUnits (k := L) (L := N)).range := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  let z := tateHm1ResAux (galUnits K N) H (Additive.ofMul y)
  refine ⟨z.toMul, ?_⟩
  have hnormReindex :
      Representation.norm (Rep.res H.subtype (galUnits K N)).ρ z =
        Representation.norm (galUnits L N).ρ z := by
    rw [Representation.norm, Representation.norm]
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    calc
      (∑ h : H, (galUnits K N).ρ (h : N ≃ₐ[K] N) z) =
          ∑ h : H, (galUnits L N).ρ (e h) z := by
            apply Finset.sum_congr rfl
            intro h _
            rfl
      _ = ∑ σ : N ≃ₐ[L] N, (galUnits L N).ρ σ z :=
        Equiv.sum_comp e.toEquiv
          (fun σ : N ≃ₐ[L] N => (galUnits L N).ρ σ z)
  have hnormK := repNorm_eq_algebraNorm (k := K) (L := N) y
  change Representation.norm (galUnits K N).ρ (Additive.ofMul y) =
    Additive.ofMul
      (Units.map (algebraMap K N).toMonoidHom
        (fieldNormUnits (k := K) (L := N) y)) at hnormK
  have hnormL := repNorm_eq_algebraNorm (k := L) (L := N) z.toMul
  change Representation.norm (galUnits L N).ρ z =
    Additive.ofMul
      (Units.map (algebraMap L N).toMonoidHom
        (fieldNormUnits (k := L) (L := N) z.toMul)) at hnormL
  have hnormTransversal :
      Representation.norm (galUnits K N).ρ (Additive.ofMul y) =
        Representation.norm (Rep.res H.subtype (galUnits K N)).ρ z :=
    (norm_tateHm1ResAux (galUnits K N) H (Additive.ofMul y)).symm
  have hnormTower :
      Additive.ofMul
          (Units.map (algebraMap L N).toMonoidHom
            (Units.map (algebraMap K L).toMonoidHom
              (fieldNormUnits (k := K) (L := N) y))) =
        Additive.ofMul
          (Units.map (algebraMap K N).toMonoidHom
            (fieldNormUnits (k := K) (L := N) y)) := by
    apply Additive.toMul.injective
    apply Units.ext
    change algebraMap L N
        (algebraMap K L
          ((fieldNormUnits (k := K) (L := N) y : Kˣ) : K)) =
      algebraMap K N
        ((fieldNormUnits (k := K) (L := N) y : Kˣ) : K)
    exact (IsScalarTower.algebraMap_apply K L N _).symm
  have hnorm :
      Additive.ofMul
          (Units.map (algebraMap L N).toMonoidHom
            (Units.map (algebraMap K L).toMonoidHom
              (fieldNormUnits (k := K) (L := N) y))) =
        Additive.ofMul
          (Units.map (algebraMap L N).toMonoidHom
            (fieldNormUnits (k := L) (L := N) z.toMul)) :=
    hnormTower.trans
      (hnormK.symm.trans
        (hnormTransversal.trans (hnormReindex.trans hnormL)))
  apply Units.ext
  apply (algebraMap L N).injective
  exact congrArg (fun u : Additive Nˣ => (u.toMul : N)) hnorm.symm

/-- The homomorphism on field-norm quotients induced by base-field inclusion `Kˣ → Lˣ`. -/
private noncomputable def normQuotientBaseInclusion :
    (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) →*
      (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range) :=
  QuotientGroup.map
    (fieldNormUnits (k := K) (L := N)).range
    (fieldNormUnits (k := L) (L := N)).range
    (Units.map (algebraMap K L).toMonoidHom) (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact fieldNormUnits_baseInclusion_mem_range (K := K) (L := L) y)

/-- The quotient homomorphism induced by base-field inclusion sends a represented element to the
quotient class of the included unit.

Proved by the defining representative formula for `QuotientGroup.map`. -/
private theorem normQuotientBaseInclusion_mk (x : Kˣ) :
    normQuotientBaseInclusion (K := K) (L := L) (N := N)
        (QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := N)).range x) =
      QuotientGroup.mk'
        (fieldNormUnits (k := L) (L := N)).range
        (Units.map (algebraMap K L).toMonoidHom x) := by
  rfl

/-- The integral linearization of base-field inclusion on field-norm quotients. -/
private noncomputable def normQuotientBaseInclusionModule :
    ModuleCat.of ℤ
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range)) ⟶
      ModuleCat.of ℤ
        (Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range)) :=
  ModuleCat.ofHom
    (normQuotientBaseInclusion
      (K := K) (L := L) (N := N)).toAdditive.toIntLinearMap

/-- Base-field inclusion on degree-zero Galois-unit Tate cohomology, expressed through the two
field-norm quotient coordinates. -/
noncomputable def tateZeroUnitsBaseInclusion :
    tateCohomology (galUnits K N) 0 ⟶
      tateCohomology (galUnits L N) 0 :=
  (tate_zero_units_iso_normQuotient (k := K) (L := N)).hom ≫
    normQuotientBaseInclusionModule (K := K) (L := L) (N := N) ≫
    (tate_zero_units_iso_normQuotient (k := L) (L := N)).inv

/-- Under the field-norm quotient isomorphisms, degree-zero base inclusion is the linearized
quotient homomorphism.

Proved by combining the definition of `tateZeroUnitsBaseInclusion` with
`Iso.inv_hom_id_apply`. -/
@[simp]
theorem tateZeroUnitsBaseInclusion_normQuotient
    (x : tateCohomology (galUnits K N) 0) :
    (tate_zero_units_iso_normQuotient (k := L) (L := N)).hom
        (tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N) x) =
      normQuotientBaseInclusionModule (K := K) (L := L) (N := N)
        ((tate_zero_units_iso_normQuotient (k := K) (L := N)).hom x) := by
  change (tate_zero_units_iso_normQuotient (k := L) (L := N)).hom
      ((tate_zero_units_iso_normQuotient (k := L) (L := N)).inv _) = _
  exact Iso.inv_hom_id_apply _ _

/-- Literal degree-zero subgroup restriction followed by relative-group transport is base-field
inclusion in field-norm quotient coordinates.

Proved by combining `tateH0Res_π`, `tateIsoOfMulEquiv_zero_tateH0π`, the representative formula
`tate_zero_units_iso_normQuotient_tateH0π_rep`, and injectivity of `algebraMap L N`. -/
private theorem tateH0Res_relativeGalUnitsTateIso :
    tateH0Res (galUnits K N)
        (relativeFixingSubgroup (K := K) (L := L) (N := N)) ≫
      (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom =
    tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N) := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let e := relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)
  rw [← cancel_epi (tateH0π (galUnits K N))]
  ext x
  simp only [Category.assoc, ConcreteCategory.comp_apply]
  change (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom
      (tateH0Res (galUnits K N) H (tateH0π (galUnits K N) x)) =
    tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
      (tateH0π (galUnits K N) x)
  rw [tateH0Res_π]
  let xH := tateH0ResKer (galUnits K N) H x
  let xL : LinearMap.ker
      (ModuleCat.Hom.hom (shortComplexH0 (galUnits L N)).g) := ⟨x.1, by
    rw [tateH0_ker_eq_invariants]
    intro σ
    have hxH : xH.1 ∈ (Rep.res H.subtype (galUnits K N)).ρ.invariants := by
      rw [← tateH0_ker_eq_invariants]
      exact xH.2
    change (galUnits K N).ρ ((e.symm σ : H) : N ≃ₐ[K] N) xH.1 = xH.1
    exact hxH (e.symm σ)⟩
  change (relativeGalUnitsTateIso (K := K) (L := L) (N := N) 0).hom
      (tateH0π (Rep.res H.subtype (galUnits K N)) xH) =
    tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
      (tateH0π (galUnits K N) x)
  change (tateIsoOfMulEquiv
      (Rep.res H.subtype (galUnits K N)) (galUnits L N) e
      (LinearEquiv.refl ℤ (Additive Nˣ)) (by intro h z; rfl) 0).hom
      (tateH0π (Rep.res H.subtype (galUnits K N)) xH) =
    tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
      (tateH0π (galUnits K N) x)
  rw [tateIsoOfMulEquiv_zero_tateH0π
    (Rep.res H.subtype (galUnits K N)) (galUnits L N) e
    (LinearEquiv.refl ℤ (Additive Nˣ)) (by intro h z; rfl)
    xH xL (by rfl)]
  apply (tate_zero_units_iso_normQuotient
    (k := L) (L := N)).toLinearEquiv.injective
  change (tate_zero_units_iso_normQuotient (k := L) (L := N)).hom
      (tateH0π (galUnits L N) xL) =
    (tate_zero_units_iso_normQuotient (k := L) (L := N)).hom
      (tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N)
        (tateH0π (galUnits K N) x))
  obtain ⟨uK, huK, hcoordK⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_rep (k := K) (L := N) x
  obtain ⟨uL, huL, hcoordL⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_rep (k := L) (L := N) xL
  have hmaps :
      Units.map (algebraMap K N).toMonoidHom uK =
        Units.map (algebraMap L N).toMonoidHom uL := by
    calc
      Units.map (algebraMap K N).toMonoidHom uK =
          (show Additive Nˣ from x.1).toMul := huK
      _ = Units.map (algebraMap L N).toMonoidHom uL := by
        simpa [xL] using huL.symm
  have hbase : Units.map (algebraMap K L).toMonoidHom uK = uL := by
    apply Units.ext
    apply (algebraMap L N).injective
    change algebraMap L N (algebraMap K L (uK : K)) =
      algebraMap L N (uL : L)
    rw [← IsScalarTower.algebraMap_apply K L N]
    exact congrArg Units.val hmaps
  rw [hcoordL, tateZeroUnitsBaseInclusion_normQuotient, hcoordK]
  change Additive.ofMul
      (QuotientGroup.mk'
        (fieldNormUnits (k := L) (L := N)).range uL) =
    Additive.ofMul
      (normQuotientBaseInclusion (K := K) (L := L) (N := N)
        (QuotientGroup.mk'
          (fieldNormUnits (k := K) (L := N)).range uK))
  rw [normQuotientBaseInclusion_mk, hbase]

end NormEndpoint

section FundamentalClassTransfer

variable {K L N : Type}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field N] [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [Algebra K L] [FiniteDimensional K L] [ValuativeExtension K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N] [ValuativeExtension K N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N] [ValuativeExtension L N]
  [IsScalarTower K L N]

/-- The finite-roof transfer square for the canonical local fundamental class: transfer in
degree minus two followed by the relative Nakayama map agrees with the absolute Nakayama map
followed by base-field inclusion in degree zero.

Proved by combining `nakayamaMap_transfer_restriction`, transport from the literal fixing
subgroup to the relative Galois group, restriction compatibility of
`fundamentalClassGeneral`, and the degree-zero field-norm quotient endpoint. -/
theorem fundamentalClassGeneral_nakayamaMap_transfer
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] N]
    [IsScalarTower ℚ_[p] K L] [IsScalarTower ℚ_[p] K N]
    [IsScalarTower ℚ_[p] L N]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] L] [ValuativeExtension ℚ_[p] N] :
    let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
    letI : Fintype H := Fintype.ofFinite H
    letI : Fintype ((N ≃ₐ[K] N) ⧸ H) := Fintype.ofFinite _
    tateMinusTwoTrivialTransferOfMulEquiv H
        (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)) ≫
      nakayamaMap (galUnits L N)
        (fundamentalClassGeneral (k := L) (L := N) p) =
    nakayamaMap (galUnits K N)
        (fundamentalClassGeneral (k := K) (L := N) p) ≫
      tateZeroUnitsBaseInclusion (K := K) (L := L) (N := N) := by
  dsimp only
  let A := galUnits K N
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let uK := fundamentalClassGeneral (k := K) (L := N) p
  let uL := fundamentalClassGeneral (k := L) (L := N) p
  have hclass :
      (relativeGalUnitsH2Iso (K := K) (L := L) (N := N)).hom
          (tateRes2 A H uK) = uL := by
    rw [relativeGalUnitsH2Iso_tateRes2]
    exact fundamentalClassGeneral_compositumTateRes
      (k := K) (L := L) (M := N) p
  have hTransport := relativeGalUnits_nakayamaMap_transport
    (K := K) (L := L) (N := N) (tateRes2 A H uK)
  rw [hclass] at hTransport
  have hTransfer := nakayamaMap_transfer_restriction A uK H
  change (tateMinusTwoTrivialTransfer H ≫
      tateMinusTwoTrivialMap
        (relativeFixingSubgroupEquiv
          (K := K) (L := L) (N := N)).toMonoidHom) ≫
      nakayamaMap (galUnits L N) uL = _
  rw [Category.assoc, hTransport, ← Category.assoc, hTransfer,
    Category.assoc, tateH0Res_relativeGalUnitsTateIso]

end FundamentalClassTransfer

end LocalFieldBasics
