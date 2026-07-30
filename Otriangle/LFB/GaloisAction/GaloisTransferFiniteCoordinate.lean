import Otriangle.LFB.GaloisAction.GaloisTransfer
import Otriangle.LFB.GaloisAction.AbsoluteAbelian
import Otriangle.LFB.GaloisAction.TowerQuotientUnits
import Otriangle.LFB.GaloisAction.CorestrictionEndpoints

/-!
# Finite Galois coordinates of absolute transfer

This module compares absolute Galois transfer with transfer on a canonical finite Galois roof.
For a finite abelian layer `M/L`, the roof is the normal closure of `M` over the smaller base
field inside `AlgebraicClosure L`.  Thus the tower `k ⊂ L ⊂ M ⊂ N` remains literal, while an
algebraic-closure comparison embeds `N` into `AlgebraicClosure k`.

## Main results

* `absoluteGaloisRestrictionHomOfEquiv_range_eq_roof_comap`: the absolute restriction range is
  the comap of the relative fixing subgroup at the finite roof.
* `absoluteFiniteLayerCoefficient_roof_factor`: the finite-layer coefficient factors through
  the roof restriction and its relative fixing subgroup.
* `absoluteFiniteGaloisAbelianizedCoordinate`: the coordinate of the absolute topological
  abelianization in the abelianization of a finite Galois group.
* `finiteGaloisAbelianizationTransfer`: transfer between abelianized finite Galois groups.
* `galAbelianizationTransferHomOfEquiv_finiteCoordinate_roof`: finite coordinates of absolute
  transfer agree with finite-roof transfer.
-/

open CategoryTheory Opposite CategoryTheory.Limits

noncomputable section

namespace LocalFieldBasics

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-! ## The canonical finite Galois roof -/

/-- The normal closure over `k` of a finite abelian layer over `L`, formed inside
`AlgebraicClosure L`. -/
noncomputable abbrev transferFiniteGaloisRoof
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IntermediateField k (AlgebraicClosure L) :=
  IntermediateField.normalClosure k M.1 (AlgebraicClosure L)

/-- The field type underlying `transferFiniteGaloisRoof`. -/
abbrev TransferFiniteGaloisRoofType
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :=
  ↥(transferFiniteGaloisRoof (k := k) M)

/-- Embed the canonical finite Galois roof into `AlgebraicClosure k` using the chosen comparison
of algebraic closures. -/
noncomputable def transferFiniteGaloisRoofEmbedding
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    transferFiniteGaloisRoof (k := k) M →ₐ[k] AlgebraicClosure k :=
  ι.toAlgHom.comp (transferFiniteGaloisRoof (k := k) M).val

/-- The tower `k ⊂ M ⊂ AlgebraicClosure L` induced from the literal inclusions. -/
local instance roofTowerKMAlgebraicClosure
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IsScalarTower k M.1 (AlgebraicClosure L) :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

/-- The literal inclusion `L ⊂ M ⊂ N` supplies the `L`-algebra structure on the roof. -/
noncomputable local instance roofAlgebraLM
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    Algebra L (TransferFiniteGaloisRoofType (k := k) M) :=
  RingHom.toAlgebra
    ((algebraMap M.1 (TransferFiniteGaloisRoofType (k := k) M)).comp
      (algebraMap L M.1))

/-- The literal tower `L ⊂ M ⊂ N`. -/
local instance roofTowerLM
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IsScalarTower L M.1 (TransferFiniteGaloisRoofType (k := k) M) :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

/-- The literal tower `k ⊂ L ⊂ N`. -/
local instance roofTowerKL
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IsScalarTower k L (TransferFiniteGaloisRoofType (k := k) M) :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

/-- On the literal copy of `L`, the roof embedding agrees with the algebraic-closure comparison. -/
private theorem transferFiniteGaloisRoofEmbedding_algebraMap
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L))
    (x : L) :
    transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
        (algebraMap L (TransferFiniteGaloisRoofType (k := k) M) x) =
      ι (algebraMap L (AlgebraicClosure L) x) := by
  rfl

/-- On the literal copy of `M`, the roof embedding agrees with the algebraic-closure comparison. -/
private theorem transferFiniteGaloisRoofEmbedding_algebraMap_M
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L))
    (x : M.1) :
    transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
        (algebraMap M.1 (TransferFiniteGaloisRoofType (k := k) M) x) =
      ι (M.1.val x) := by
  rfl

variable [FiniteDimensional k L] [CharZero k]

/-- The layer `M` is finite over the smaller base field `k`. -/
local instance roofFiniteDimensionalKM
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    FiniteDimensional k M.1 :=
  FiniteDimensional.trans k L M.1

/-- The canonical roof is finite over `k`. -/
local instance roofFiniteDimensional
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    FiniteDimensional k (TransferFiniteGaloisRoofType (k := k) M) := by
  infer_instance

/-- The canonical roof is Galois over `k`. -/
local instance roofIsGalois
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IsGalois k (TransferFiniteGaloisRoofType (k := k) M) := by
  letI : IsGalois k (AlgebraicClosure L) := by infer_instance
  infer_instance

/-- The canonical roof is finite over `L`. -/
local instance roofFiniteDimensionalL
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    FiniteDimensional L (TransferFiniteGaloisRoofType (k := k) M) :=
  FiniteDimensional.right k L _

/-- The canonical roof is Galois over `L`. -/
local instance roofIsGaloisL
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    IsGalois L (TransferFiniteGaloisRoofType (k := k) M) :=
  IsGalois.tower_top_of_isGalois k L _

/-! ## The absolute range as a finite-roof comap -/

/-- Restriction from the absolute Galois group of `k` to the canonical finite roof. -/
noncomputable def transferFiniteGaloisRoofRestrictionHom
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      (TransferFiniteGaloisRoofType (k := k) M ≃ₐ[k]
        TransferFiniteGaloisRoofType (k := k) M) :=
  towerAutHom (transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M)

/-- The subgroup of the roof Galois group fixing the literal copy of `L`. -/
noncomputable def transferFiniteGaloisRoofRelativeSubgroup
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    Subgroup (TransferFiniteGaloisRoofType (k := k) M ≃ₐ[k]
      TransferFiniteGaloisRoofType (k := k) M) :=
  relativeFixingSubgroup (K := k) (L := L)
    (N := TransferFiniteGaloisRoofType (k := k) M)

/-- Restriction along a finite Galois embedding commutes with that embedding. -/
private theorem towerAutHom_commutes_finiteCoordinate
    {K E N : Type u} [Field K] [Field E] [Field N]
    [Algebra K E] [Algebra K N]
    [FiniteDimensional K E] [IsGalois K E]
    (i : E →ₐ[K] N) (g : N ≃ₐ[K] N) (x : E) :
    i (towerAutHom i g x) = g (i x) := by
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  simp only [towerAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.autCongr_apply]
  change ((i.equivFieldRange
      (i.equivFieldRange.symm
        ((AlgEquiv.restrictNormalHom i.fieldRange g)
          (i.equivFieldRange x))) : i.fieldRange) : N) = _
  rw [i.equivFieldRange.apply_symm_apply]
  exact AlgEquiv.restrictNormalHom_apply i.fieldRange g (i.equivFieldRange x)

/-- The absolute restriction range is the comap of the roof subgroup fixing `L`.

Proved by combining:
- `absoluteGaloisRestrictionHomOfEquiv_range`, identifying the absolute range as a fixing subgroup;
- `towerAutHom_commutes_finiteCoordinate`, comparing both fixing conditions through the roof
  embedding. -/
theorem absoluteGaloisRestrictionHomOfEquiv_range_eq_roof_comap
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι).range =
      (transferFiniteGaloisRoofRelativeSubgroup (k := k) (L := L) M).comap
        (transferFiniteGaloisRoofRestrictionHom (k := k) (L := L) ι M) := by
  rw [absoluteGaloisRestrictionHomOfEquiv_range]
  ext σ
  simp only [Subgroup.mem_comap]
  constructor
  · intro hσ
    change (towerAutHom
      (transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M) σ) ∈
        relativeFixingSubgroup (K := k) (L := L)
          (N := TransferFiniteGaloisRoofType (k := k) M)
    intro z
    rcases z with ⟨z, hz⟩
    rcases hz with ⟨l, hl⟩
    change towerAutHom
      (transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M) σ z = z
    rw [← hl]
    let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
    apply i.injective
    calc
      i (towerAutHom i σ
          (algebraMap L (TransferFiniteGaloisRoofType (k := k) M) l)) =
          σ (i (algebraMap L
            (TransferFiniteGaloisRoofType (k := k) M) l)) :=
        towerAutHom_commutes_finiteCoordinate i σ _
      _ = σ (ι (algebraMap L (AlgebraicClosure L) l)) :=
        congrArg σ
          (transferFiniteGaloisRoofEmbedding_algebraMap
            (k := k) (L := L) ι M l)
      _ = ι (algebraMap L (AlgebraicClosure L) l) :=
        hσ ⟨_, ⟨l, rfl⟩⟩
      _ = i (algebraMap L
          (TransferFiniteGaloisRoofType (k := k) M) l) :=
        (transferFiniteGaloisRoofEmbedding_algebraMap
          (k := k) (L := L) ι M l).symm
  · intro hσ z
    rcases z with ⟨z, hz⟩
    rcases hz with ⟨l, hl⟩
    change σ z = z
    rw [← hl]
    have hfix := relativeFixingSubgroup_fixes
      (K := k) (L := L)
      (N := TransferFiniteGaloisRoofType (k := k) M) hσ l
    let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
    change towerAutHom i σ
        (algebraMap L (TransferFiniteGaloisRoofType (k := k) M) l) =
      algebraMap L (TransferFiniteGaloisRoofType (k := k) M) l at hfix
    calc
      σ (ι (algebraMap L (AlgebraicClosure L) l)) =
          σ (i (algebraMap L
            (TransferFiniteGaloisRoofType (k := k) M) l)) :=
        congrArg σ
          (transferFiniteGaloisRoofEmbedding_algebraMap
            (k := k) (L := L) ι M l).symm
      _ = i (towerAutHom i σ
          (algebraMap L (TransferFiniteGaloisRoofType (k := k) M) l)) :=
        (towerAutHom_commutes_finiteCoordinate i σ _).symm
      _ = i (algebraMap L
          (TransferFiniteGaloisRoofType (k := k) M) l) := congrArg i hfix
      _ = ι (algebraMap L (AlgebraicClosure L) l) :=
        transferFiniteGaloisRoofEmbedding_algebraMap
          (k := k) (L := L) ι M l

/-! ## Factorization of finite-layer coefficients -/

/-- Restrict an element of the relative fixing subgroup first to `Gal(N/L)` and then to the
finite abelian layer `M/L`. -/
noncomputable def transferFiniteGaloisRoofCoefficient
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    transferFiniteGaloisRoofRelativeSubgroup (k := k) (L := L) M →*
      (M.1 ≃ₐ[L] M.1) :=
  (towerAutHom (IsScalarTower.toAlgHom L M.1
    (TransferFiniteGaloisRoofType (k := k) M))).comp
      (relativeFixingSubgroupEquiv (K := k) (L := L)
        (N := TransferFiniteGaloisRoofType (k := k) M)).toMonoidHom

/-- The `M/L` restriction coefficient on the range of the absolute Galois inclusion. -/
noncomputable def absoluteFiniteLayerCoefficient
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι).range →*
      (M.1 ≃ₐ[L] M.1) :=
  (AlgEquiv.restrictNormalHom M.1).comp
    (absoluteGaloisRestrictionRangeEquiv
      (k := k) (L := L) ι).symm.toMonoidHom

/-- The absolute finite-layer coefficient factors through restriction to the canonical roof.

Proved by comparing both automorphisms on each element of `M` after embedding first into
`AlgebraicClosure L` and then through the algebraic-closure comparison. -/
theorem absoluteFiniteLayerCoefficient_roof_factor
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : σ ∈
      (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι).range) :
    let hrange :=
      absoluteGaloisRestrictionHomOfEquiv_range_eq_roof_comap
        (k := k) (L := L) ι M
    absoluteFiniteLayerCoefficient (k := k) (L := L) ι M ⟨σ, hσ⟩ =
      transferFiniteGaloisRoofCoefficient (k := k) (L := L) M
        ((transferFiniteGaloisRoofRestrictionHom (k := k) (L := L) ι M).subgroupComap
          (transferFiniteGaloisRoofRelativeSubgroup (k := k) (L := L) M)
            ⟨σ, hrange ▸ hσ⟩) := by
  dsimp only
  apply AlgEquiv.ext
  intro m
  apply M.1.val.injective
  apply ι.injective
  let τ := (absoluteGaloisRestrictionRangeEquiv
    (k := k) (L := L) ι).symm ⟨σ, hσ⟩
  have hraw :
      absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι τ = σ := by
    have h := (absoluteGaloisRestrictionRangeEquiv
      (k := k) (L := L) ι).apply_symm_apply ⟨σ, hσ⟩
    exact congrArg Subtype.val h
  let N := TransferFiniteGaloisRoofType (k := k) M
  let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
  let j := IsScalarTower.toAlgHom L M.1 N
  let f := transferFiniteGaloisRoofRestrictionHom (k := k) (L := L) ι M
  let H := transferFiniteGaloisRoofRelativeSubgroup (k := k) (L := L) M
  let hcomap : H.comap f := ⟨σ,
    absoluteGaloisRestrictionHomOfEquiv_range_eq_roof_comap
      (k := k) (L := L) ι M ▸ hσ⟩
  let hH : H := f.subgroupComap H hcomap
  let ρ := relativeFixingSubgroupEquiv (K := k) (L := L) (N := N) hH
  change ι (M.1.val (AlgEquiv.restrictNormalHom M.1 τ m)) =
    ι (M.1.val (towerAutHom j ρ m))
  have haction : ι (τ (M.1.val m)) = σ (ι (M.1.val m)) := by
    have hm := congrArg
      (fun g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k =>
        g (ι (M.1.val m))) hraw
    simpa [absoluteGaloisRestrictionHomOfEquiv,
      absoluteGaloisRestrictScalarsHom, AlgEquiv.autCongr_apply] using hm
  calc
    ι (M.1.val (AlgEquiv.restrictNormalHom M.1 τ m)) =
        ι (τ (M.1.val m)) :=
      congrArg ι (AlgEquiv.restrictNormal_commutes τ M.1 m)
    _ = σ (ι (M.1.val m)) := haction
    _ = σ (i (algebraMap M.1 N m)) := by
      exact congrArg σ
        (transferFiniteGaloisRoofEmbedding_algebraMap_M
          (k := k) (L := L) ι M m).symm
    _ = i (towerAutHom i σ (algebraMap M.1 N m)) :=
      (towerAutHom_commutes_finiteCoordinate i σ _).symm
    _ = i (ρ (algebraMap M.1 N m)) := by
      rfl
    _ = i (algebraMap M.1 N (towerAutHom j ρ m)) := by
      exact congrArg i (towerAutHom_commutes_finiteCoordinate j ρ m).symm
    _ = ι (M.1.val (towerAutHom j ρ m)) :=
      transferFiniteGaloisRoofEmbedding_algebraMap_M
        (k := k) (L := L) ι M _

/-! ## Abelianized finite Galois coordinates and transfer -/

/-- Restriction along a finite Galois embedding into an algebraic closure is continuous. -/
private theorem towerAutHom_continuous_finiteCoordinate
    {K E : Type u} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (i : E →ₐ[K] AlgebraicClosure K) :
    Continuous (towerAutHom i) := by
  let F := i.fieldRange
  let e : E ≃ₐ[K] F := i.equivFieldRange
  letI : FiniteDimensional K F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  letI : IsGalois K F := IsGalois.of_algEquiv e
  change Continuous
    ((AlgEquiv.autCongr e.symm).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom F))
  have hcongr : Continuous
      (fun σ : F ≃ₐ[K] F => (AlgEquiv.autCongr e.symm) σ) :=
    continuous_of_discreteTopology
  exact hcongr.comp (InfiniteGalois.restrictNormalHom_continuous
    (k := K) (K := AlgebraicClosure K) F)

/-- The coordinate of an absolute topological abelianization in the abelianization of a finite
Galois group.  The finite target is given its discrete topology only inside this construction. -/
noncomputable def absoluteFiniteGaloisAbelianizedCoordinate
    {K N : Type u} [Field K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N]
    (i : N →ₐ[K] AlgebraicClosure K) :
    TopologicalAbelianization
        (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      Abelianization (N ≃ₐ[K] N) := by
  letI : TopologicalSpace (Abelianization (N ≃ₐ[K] N)) := ⊥
  letI : DiscreteTopology (Abelianization (N ≃ₐ[K] N)) := ⟨rfl⟩
  let raw : ContinuousMonoidHom
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (Abelianization (N ≃ₐ[K] N)) :=
    { toMonoidHom :=
        (Abelianization.of (G := N ≃ₐ[K] N)).comp (towerAutHom i)
      continuous_toFun := by
        have hof : Continuous
            (Abelianization.of (G := N ≃ₐ[K] N)) :=
          continuous_of_discreteTopology
        exact hof.comp (towerAutHom_continuous_finiteCoordinate i) }
  exact (topologicalAbelianizationLift raw).1.toMonoidHom

/-- Evaluation of `absoluteFiniteGaloisAbelianizedCoordinate` on a quotient representative. -/
theorem absoluteFiniteGaloisAbelianizedCoordinate_mk
    {K N : Type u} [Field K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N]
    (i : N →ₐ[K] AlgebraicClosure K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    absoluteFiniteGaloisAbelianizedCoordinate i
        (topologicalAbelianizationMk σ) =
      Abelianization.of (towerAutHom i σ) := by
  letI : TopologicalSpace (Abelianization (N ≃ₐ[K] N)) := ⊥
  letI : DiscreteTopology (Abelianization (N ≃ₐ[K] N)) := ⟨rfl⟩
  let raw : ContinuousMonoidHom
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (Abelianization (N ≃ₐ[K] N)) :=
    { toMonoidHom :=
        (Abelianization.of (G := N ≃ₐ[K] N)).comp (towerAutHom i)
      continuous_toFun := by
        have hof : Continuous
            (Abelianization.of (G := N ≃ₐ[K] N)) :=
          continuous_of_discreteTopology
        exact hof.comp (towerAutHom_continuous_finiteCoordinate i) }
  change (topologicalAbelianizationLift raw).1
      (topologicalAbelianizationMk σ) = raw σ
  exact topologicalAbelianizationLift_apply_mk raw σ

/-- Transfer from the abelianization of `Gal(N/K)` to that of `Gal(N/L)`, formed by transfer to
the relative fixing subgroup followed by its canonical equivalence with `Gal(N/L)`. -/
noncomputable def finiteGaloisAbelianizationTransfer
    {K L N : Type u} [Field K] [Field L] [Field N]
    [Algebra K L] [FiniteDimensional K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]
    [IsGalois L N] :
    Abelianization (N ≃ₐ[K] N) →* Abelianization (N ≃ₐ[L] N) := by
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : H.FiniteIndex := by infer_instance
  exact (Abelianization.map
      (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)).toMonoidHom).comp
    (Abelianization.lift
      (MonoidHom.transfer (Abelianization.of (G := H))))

/-- After mapping to an abelian target, finite abelianized transfer is ordinary transfer with the
relative-fixing-subgroup coefficient. -/
theorem finiteGaloisAbelianizationTransfer_map_of
    {K L N A : Type u} [Field K] [Field L] [Field N]
    [Algebra K L] [FiniteDimensional K L]
    [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
    [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]
    [IsGalois L N] [CommGroup A]
    (q : (N ≃ₐ[L] N) →* A) (g : N ≃ₐ[K] N) :
    Abelianization.map q
        (finiteGaloisAbelianizationTransfer
          (K := K) (L := L) (N := N) (Abelianization.of g)) =
      Abelianization.of
        (MonoidHom.transfer
          (q.comp (relativeFixingSubgroupEquiv
            (K := K) (L := L) (N := N)).toMonoidHom) g) := by
  classical
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  letI : H.FiniteIndex := by infer_instance
  let T : H.LeftTransversal := default
  simp only [finiteGaloisAbelianizationTransfer, MonoidHom.comp_apply,
    Abelianization.lift_apply_of]
  rw [MonoidHom.transfer_def (Abelianization.of (G := H)) T g,
    MonoidHom.transfer_def
      (q.comp (relativeFixingSubgroupEquiv
        (K := K) (L := L) (N := N)).toMonoidHom) T g]
  simp [Subgroup.leftTransversals.diff]
  rfl

/-! ## The finite-coordinate comparison -/

/-- Projection from the absolute topological abelianization of `L` to the finite layer `M`. -/
private noncomputable def finiteAbelianLayerCoordinate
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →*
      (M.1 ≃ₐ[L] M.1) where
  toFun σ :=
    (limit.π
      (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := L) σ)
  map_one' := by
    rw [map_one, map_one]
    rfl
  map_mul' σ τ := by
    rw [map_mul, map_mul]
    rfl

/-- Evaluation of the private finite-layer coordinate on an absolute Galois representative. -/
private theorem finiteAbelianLayerCoordinate_mk
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L))
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :
    finiteAbelianLayerCoordinate M (topologicalAbelianizationMk σ) =
      AlgEquiv.restrictNormalHom M.1 σ := by
  exact absoluteAbelianizationToLimit_proj_mk M σ

/-- Postcomposing the absolute transfer coefficient with the `M`-coordinate gives the explicit
finite-layer coefficient. -/
private theorem finiteAbelianLayerCoordinate_absoluteCoefficient
    {K E : Type u} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E]
    (ι : AlgebraicClosure E ≃ₐ[K] AlgebraicClosure K)
    (M : FiniteAbelianIntermediateField E (AlgebraicClosure E)) :
    (finiteAbelianLayerCoordinate M).comp
        ((topologicalAbelianizationMk (G :=
          AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)).toMonoidHom.comp
          (absoluteGaloisRestrictionRangeEquiv
            (k := K) (L := E) ι).symm.toMonoidHom) =
      absoluteFiniteLayerCoefficient (k := K) (L := E) ι M := by
  apply MonoidHom.ext
  intro x
  exact finiteAbelianLayerCoordinate_mk M
    ((absoluteGaloisRestrictionRangeEquiv
      (k := K) (L := E) ι).symm x)

/-- Finite coordinates of absolute Galois transfer agree with transfer on the canonical finite
Galois roof.

Proved by combining:
- `transfer_postcomp`, moving finite-layer projection into the transfer coefficient;
- `transfer_congr`, using the absolute-range/comap identification;
- `transfer_comap_surjective`, descending transfer along the surjective roof restriction;
- `finiteGaloisAbelianizationTransfer_map_of`, identifying the resulting finite transfer. -/
theorem galAbelianizationTransferHomOfEquiv_finiteCoordinate_roof
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L))
    (σ : TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :
    Abelianization.of
      ((limit.π
        (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := L)
          (galAbelianizationTransferHomOfEquiv
            (k := k) (L := L) ι σ))) =
      Abelianization.map
        (towerAutHom (IsScalarTower.toAlgHom L M.1
          (TransferFiniteGaloisRoofType (k := k) M)))
        (finiteGaloisAbelianizationTransfer
          (K := k) (L := L)
          (N := TransferFiniteGaloisRoofType (k := k) M)
          (absoluteFiniteGaloisAbelianizedCoordinate
            (transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M) σ)) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (commutator (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)).topologicalClosure σ
  change Abelianization.of
      (finiteAbelianLayerCoordinate M
        (galAbelianizationTransferHomOfEquiv
          (k := k) (L := L) ι (topologicalAbelianizationMk g))) =
    Abelianization.map
      (towerAutHom (IsScalarTower.toAlgHom L M.1
        (TransferFiniteGaloisRoofType (k := k) M)))
      (finiteGaloisAbelianizationTransfer
        (K := k) (L := L)
        (N := TransferFiniteGaloisRoofType (k := k) M)
        (absoluteFiniteGaloisAbelianizedCoordinate
          (transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M)
          (topologicalAbelianizationMk g)))
  rw [galAbelianizationTransferHomOfEquiv_mk,
    absoluteFiniteGaloisAbelianizedCoordinate_mk]
  letI : IsAbelianGalois L M.1 := M.2
  letI : CommGroup (M.1 ≃ₐ[L] M.1) :=
    { (inferInstance : Group (M.1 ≃ₐ[L] M.1)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let R :=
    (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι).range
  letI hR : R.FiniteIndex :=
    (absoluteGaloisRestrictionHom_injective_and_finiteIndex
      (k := k) (L := L) ι).2.1
  let a : R →*
      TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :=
    (topologicalAbelianizationMk (G :=
      AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).toMonoidHom.comp
      (absoluteGaloisRestrictionRangeEquiv
        (k := k) (L := L) ι).symm.toMonoidHom
  let c := finiteAbelianLayerCoordinate M
  let N := TransferFiniteGaloisRoofType (k := k) M
  let i := transferFiniteGaloisRoofEmbedding (k := k) (L := L) ι M
  let f := transferFiniteGaloisRoofRestrictionHom (k := k) (L := L) ι M
  let H := transferFiniteGaloisRoofRelativeSubgroup (k := k) (L := L) M
  let j := IsScalarTower.toAlgHom L M.1 N
  let b := absoluteFiniteLayerCoefficient (k := k) (L := L) ι M
  let d := transferFiniteGaloisRoofCoefficient (k := k) (L := L) M
  let hrange : R = H.comap f :=
    absoluteGaloisRestrictionHomOfEquiv_range_eq_roof_comap
      (k := k) (L := L) ι M
  letI hH : H.FiniteIndex := by infer_instance
  letI hcomap : (H.comap f).FiniteIndex := hrange ▸ hR
  have hca : c.comp a = b := by
    exact finiteAbelianLayerCoordinate_absoluteCoefficient
      (K := k) (E := L) ι M
  have hfactor : ∀ (x : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (hx : x ∈ R),
      b ⟨x, hx⟩ =
        (d.comp (f.subgroupComap H)) ⟨x, hrange ▸ hx⟩ := by
    intro x hx
    exact absoluteFiniteLayerCoefficient_roof_factor
      (k := k) (L := L) ι M x hx
  have hf : Function.Surjective f := by
    exact towerAutHom_surjective i
  change Abelianization.of (c (MonoidHom.transfer a g)) =
    Abelianization.map (towerAutHom j)
      (finiteGaloisAbelianizationTransfer
        (K := k) (L := L) (N := N) (Abelianization.of (f g)))
  calc
    Abelianization.of (c (MonoidHom.transfer a g)) =
        Abelianization.of (MonoidHom.transfer (c.comp a) g) :=
      congrArg Abelianization.of
        (DFunLike.congr_fun (transfer_postcomp a c) g)
    _ = Abelianization.of (MonoidHom.transfer b g) := by rw [hca]
    _ = Abelianization.of
        (MonoidHom.transfer (d.comp (f.subgroupComap H)) g) := by
      exact congrArg Abelianization.of
        (transfer_congr hrange b (d.comp (f.subgroupComap H)) hfactor g)
    _ = Abelianization.of (MonoidHom.transfer d (f g)) := by
      exact congrArg Abelianization.of
        (transfer_comap_surjective f hf d g)
    _ = Abelianization.map (towerAutHom j)
        (finiteGaloisAbelianizationTransfer
          (K := k) (L := L) (N := N) (Abelianization.of (f g))) := by
      exact (finiteGaloisAbelianizationTransfer_map_of
        (K := k) (L := L) (N := N) (towerAutHom j) (f g)).symm

end LocalFieldBasics
