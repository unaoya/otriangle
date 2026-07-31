import Otriangle.LFB.GaloisAction.LocalArtinMap
import Otriangle.LFB.GaloisAction.LocalArtinInjectivity
import Otriangle.LFB.GaloisAction.LocalArtinDensity
import Otriangle.LFB.GaloisAction.LocalArtinUnitInertiaEquality
import Otriangle.LFB.GaloisAction.LocalArtinFrobeniusProjection
import Otriangle.LFB.GaloisAction.FrobeniusProjection
import Otriangle.LFB.GaloisAction.AbelianizedInertiaExactSequence
import Otriangle.LFB.GaloisAction.AbsoluteAbelian
import Otriangle.LFB.GaloisAction.AbsoluteGaloisEquiv
import Otriangle.LFB.GaloisAction.GaloisRestriction
import Otriangle.LFB.GaloisAction.GaloisTransfer
import Otriangle.LFB.GaloisAction.GaloisTransferFiniteCoordinate
import Otriangle.LFB.GaloisAction.ArtinTransferFiniteCoordinate
import Otriangle.LFB.GaloisAction.FiniteArtinEquivariance
import Otriangle.LFB.GaloisAction.FiniteArtinNaturality
import Otriangle.LFB.GaloisAction.FiniteArtinContinuity
import Otriangle.LFB.GaloisAction.FiniteArtinBaseChange
import Otriangle.LFB.GaloisAction.FiniteAbelianBaseChange
import Otriangle.LFB.GaloisAction.FiniteNormIntersection
import Otriangle.LFB.GaloisAction.NormIntersectionValuation
import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.GaloisAction.FieldNormOrder
import Otriangle.LFB.Auxiliary.TopologicalAbelianization

/-!
# Local class field theory capstones

The statement-level packaging of the local Artin map and its functoriality, extracted from the
`LocalFieldBasics` blueprint (`Blueprint/Reciprocity.lean`, sorry-free part only).  Every proof
delegates to the vendored production lemmas; no blueprint tooling is required.
-/

open CategoryTheory
open CategoryTheory.Limits
open ValuativeRel LocalFieldBasics
open IsLocalRing

noncomputable section

namespace LocalFieldBasics.Blueprint

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- **有限 Artin cone のデータ束**: 各有限アーベル層の Artin 準同型と連続性・
制限整合性を一括する。 -/
structure FiniteArtinConeData (k : Type) [Field k] [TopologicalSpace k] where
  /-- The finite-layer component of the cone. -/
  hom : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
    kˣ →* (E.1 ≃ₐ[k] E.1)
  /-- Every finite-layer component is continuous. -/
  continuous : ∀ E, Continuous (hom E)
  /-- Naturality under restriction along an inclusion of finite abelian layers. -/
  compatible : ∀ {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
      (h : E ≤ M) (x : kˣ),
    ((finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k)).map
      (homOfLE h).op) (hom M x) = hom E x

/-- **The compatible finite Artin cone**: `finiteArtinHom` at every finite abelian layer,
with continuity and norm/restriction naturality packaged as one object. -/
noncomputable def finiteArtinCone (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    FiniteArtinConeData k := by
  let c := LocalFieldBasics.finiteArtinCone (k := k) p
  exact
    { hom := c.hom
      continuous := c.continuous
      compatible := c.compatible }

/-- **Lift of the finite Artin cone to the inverse limit**: the componentwise continuous
family induces a single continuous homomorphism into the profinite limit. -/
noncomputable def finiteArtinConeLift (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      ↥(limit (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp) : ProfiniteGrp) :=
  LocalFieldBasics.finiteArtinConeLift (k := k) p

/-- **v2・全有限アーベル塔の整合系**：直接構成した `localArtinMap` を
`Nonempty` interface に包む後方互換 wrapper。 -/
theorem artinTower (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Nonempty (ContinuousMonoidHom kˣ
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))) :=
  LocalFieldBasics.artinTower (k := k) p

/-- **A1-1 `recip`（局所 Artin 写像・v2 本体）**：有限 Artin cone を profinite
逆極限へ持ち上げ、`absoluteAbelianizationIsoLimit.symm` で直接構成した連続準同型
`kˣ →ₜ* G_k^ab`。IUT 出口 A1 の `recip` フィールド。 -/
noncomputable def localArtinMap (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ContinuousMonoidHom kˣ
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
  LocalFieldBasics.localArtinMap (k := k) p

/-- **A1-2 `recip_injective`（v2）**：`recip` は単射（`kˣ ↪ G_k^ab`）。
有限座標の kernel を `finiteAbelianNormIntersection` と同定し、内部可除性、高次単数群への包含、
Krull 交叉を経てこの共通部分が `⊥` であることまで production 化した定理を参照する。 -/
theorem localArtinMap_injective (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    Function.Injective (localArtinMap (k := k) p) :=
  LocalFieldBasics.localArtinMap_injective (k := k) p

/-- **A1-3 `recip_denseRange`（v2）**：`recip` の像は稠密（profinite 完備化後に同型）。
有限 Artin 成分の全射性から inverse limit の各 basic open set を満たし、chosen limit と
absolute abelianization の同型を通じて密度を輸送する。 -/
theorem localArtinMap_denseRange (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    DenseRange (localArtinMap (k := k) p) :=
  LocalFieldBasics.localArtinMap_denseRange (k := k) p

/-- **A1-7 `units_compat`（v2）**：単数群の recip 像 = 惰性像
（`recip(𝒪ˣ) = inertiaImage`・単数→惰性）。惰性部分は分岐拡大を経由するため v2 が必要。 -/
theorem units_compat (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (inertiaImage (k := k)).carrier =
      (localArtinMap (k := k) p) ''
        (Set.range (Units.map (algebraMap 𝒪[k] k).toMonoidHom)) := by
  change (inertiaImage (k := k) : Set _) =
    (LocalFieldBasics.localArtinMap (k := k) p) ''
      Set.range (Units.map (algebraMap 𝒪[k] k).toMonoidHom)
  simpa only [LocalFieldBasics.integerUnitsHom, Algebra.algebraMap_ofSubring] using
    (LocalFieldBasics.localArtinMap_integerUnits_image_eq_inertiaImage
      (k := k) p).symm

/-- **A1-8 `ord_compat`（v1 で主張可能）**：局所 Artin 写像の ambient Frobenius
射影公式。`ordHom` の符号規約は `localArtinMap_frobProj_eq` に集約する。 -/
theorem ord_compat (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]] (x : kˣ) :
    (frobProj (k := k)) ((localArtinMap (k := k) p) x) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] (AlgebraicClosure 𝓀[k]))
        ^ (Multiplicative.toAdd (ordHom k x)) :=
  LocalFieldBasics.localArtinMap_frobProj_eq (k := k) p x

/-! ## Layer 4-v3：局所 Artin 写像の関手性

Milne, *Class Field Theory* III, Theorem 3.1・Lemma 3.2・§3.3--3.4 の
restriction/corestriction 図式を、有限座標で検証して絶対アーベル化へ持ち上げる。
Serre, *Local Fields* XIII の class-formation 経路に従い、Lubin--Tate は用いない。

既存 `finiteArtin_norm_restrict` は固定基礎体上の塔の自然性であり、
`Art_k ∘ N_{L/k}` に必要な cross-base 定理ではない。以下では両者を明確に分離し、
有限座標 extensionality、absolute restriction、cross-base norm、transfer、
field-equivalence equivariance の順に proof program を固定する。 -/

section ArtinFunctorialityV3

variable {k : Type} [Field k]

/-! ## U — finite-coordinate extensionality and uniqueness -/

section FiniteCoordinateExtensionality

universe u

variable {k : Type u} [Field k]

/-- **U0 — finite-coordinate extensionality.** Two elements of the topological
abelianization of the absolute Galois group are equal when their images in every finite
abelian Galois quotient agree.  This is the inverse-limit separation principle used by all
three functoriality capstones; compare Serre, *Local Fields*, XIII §1.

The statement is universe-polymorphic in the base field: no coefficient ring occurs, and the
underlying `absoluteAbelianizationToLimit_injective` is already stated at any universe. -/
theorem absoluteAbelianization_eq_of_finiteCoordinates
    [CharZero k]
    {σ τ : TopologicalAbelianization
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)}
    (h : ∀ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      (limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k) σ) =
        (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
            (absoluteAbelianizationToLimit (k := k) τ)) :
    σ = τ := by
  apply absoluteAbelianizationToLimit_injective (k := k)
  let D := finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
    forget₂ FiniteGrp ProfiniteGrp
  let explicitLimit : LimitCone D :=
    ⟨ProfiniteGrp.limitCone D, ProfiniteGrp.limitConeIsLimit D⟩
  let comparison : (limit D : ProfiniteGrp) ≅ ProfiniteGrp.limit D :=
    limit.isoLimitCone explicitLimit
  have hcomparison :
      comparison.hom.hom (absoluteAbelianizationToLimit (k := k) σ) =
        comparison.hom.hom (absoluteAbelianizationToLimit (k := k) τ) := by
    apply Subtype.ext
    funext E
    have hcoord (y : ↥(limit D : ProfiniteGrp)) :
        (comparison.hom.hom y : ProfiniteGrp.limit D).1 E =
          (limit.π D E).hom y := by
      exact ConcreteCategory.congr_hom
        (limit.isoLimitCone_hom_π explicitLimit E) y
    exact (hcoord _).trans <| (h E.unop).trans <| (hcoord _).symm
  have hinv := congrArg comparison.inv.hom hcomparison
  exact (ConcreteCategory.congr_hom comparison.hom_inv_id _).symm.trans <|
    hinv.trans (ConcreteCategory.congr_hom comparison.hom_inv_id _)

end FiniteCoordinateExtensionality

variable [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- A continuous homomorphism has the canonical finite Artin coordinate at every finite
abelian layer.  This helper is intentionally not a Blueprint node: U1 and U2 are the
statement-level nodes. -/
def HasFiniteArtinCoordinates
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (f : ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))) : Prop :=
  ∀ (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) (x : kˣ),
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k) (f x)) =
      finiteLayerArtinHom (k := k) p E x

/-- **U1 — finite coordinates of the constructed Artin map.** Every finite projection of
`localArtinMap` is the canonical finite Artin homomorphism.  This is the precise inverse-limit
normalization used in place of a circular “norm-compatible uniqueness” premise; compare
Milne, *Class Field Theory*, III §3. -/
theorem localArtinMap_hasFiniteArtinCoordinates
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    HasFiniteArtinCoordinates (k := k) p (localArtinMap (k := k) p) := by
  intro E x
  have hcomp :
      absoluteAbelianizationToLimit (k := k)
          (LocalFieldBasics.localArtinMap (k := k) p x) =
        finiteArtinConeLift (k := k) p x :=
    DFunLike.congr_fun
      (absoluteAbelianizationToLimit_comp_localArtinMap (k := k) p) x
  calc
    _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
        (LocalFieldBasics.finiteArtinConeLift (k := k) p x) := congrArg _ hcomp
    _ = _ := by
      simpa only [LocalFieldBasics.finiteArtinCone] using
        finiteArtinConeLift_π (k := k) p E x

/-- **U2 — uniqueness from finite Artin coordinates.** A continuous map into `G_k^ab`
whose every finite abelian coordinate is the canonical finite Artin map is exactly
`localArtinMap`.  This formulation is non-circular and is the common final step for the
functoriality proofs; compare Serre, *Local Fields*, XIII §1. -/
theorem localArtinMap_unique
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (f : ContinuousMonoidHom kˣ
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)))
    (hf : HasFiniteArtinCoordinates (k := k) p f) :
    f = localArtinMap (k := k) p := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  apply ContinuousMonoidHom.ext
  intro x
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := k)
  intro E
  exact (hf E x).trans
    (localArtinMap_hasFiniteArtinCoordinates (k := k) p E x).symm

/-! ## R — restriction on absolute abelianized Galois groups -/

variable {L : Type}
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]


/-! ## N — norm/restriction functoriality -/

/-- **N0 — genuine cross-base finite Artin norm compatibility.** For each finite abelian
`E/k`, restriction from `Gal(EL/L)` to `Gal(E/k)` carries the finite Artin image of `x ∈ Lˣ`
to the finite Artin image of `N_{L/k}(x)`.  This is not the landed theorem
`finiteArtin_norm_restrict`, whose domain remains `kˣ`; compare Serre, *Local Fields*, XIII §3,
and Milne, *Class Field Theory*, III §3. -/
theorem finiteArtin_baseNorm_restrict
    (p : ℕ) [Fact p.Prime] [CharZero k]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    (finiteAbelianLayerRestriction (k := k) (L := L) ι E).comp
        (finiteLayerArtinHom (k := L) p
          (finiteAbelianLayerBaseChange (k := k) (L := L) ι E)) =
      (finiteLayerArtinHom (k := k) p E).comp
        (fieldNormUnits (k := k) (L := L)) :=
  LocalFieldBasics.finiteArtin_baseNorm_restrict (k := k) (L := L) p ι E

/-- **N1 — norm compatibility of local reciprocity.** Abelianized restriction carries
`Art_L(x)` to `Art_k(N_{L/k}x)`.  U0 reduces the absolute equality to R5 and N0 at every
finite abelian layer; compare Serre, *Local Fields*, XIII §3. -/
theorem artin_norm_compat_ofEquiv
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (x : Lˣ) :
    galAbelianizationRestrictionHomOfEquiv (k := k) (L := L) ι
        (localArtinMap (k := L) p x) =
      localArtinMap (k := k) p (fieldNormUnits (k := k) (L := L) x) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := k)
  intro E
  have hleft :
      ((limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (galAbelianizationRestrictionHomOfEquiv (k := k) (L := L) ι
              (localArtinMap (k := L) p x))) : E.1 ≃ₐ[k] E.1) =
        finiteLayerArtinHom (k := k) p E
          (fieldNormUnits (k := k) (L := L) x) := by
    calc
      _ = finiteAbelianLayerRestriction (k := k) (L := L) ι E
        ((limit.π
          (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op (finiteAbelianLayerBaseChange (k := k) (L := L) ι E))).hom
          (absoluteAbelianizationToLimit (k := L)
            (localArtinMap (k := L) p x))) :=
        galAbelianizationRestrictionHom_finiteCoordinate
          (k := k) (L := L) ι E (localArtinMap (k := L) p x)
      _ = finiteAbelianLayerRestriction (k := k) (L := L) ι E
        (finiteLayerArtinHom (k := L) p
          (finiteAbelianLayerBaseChange (k := k) (L := L) ι E) x) :=
        congrArg (finiteAbelianLayerRestriction (k := k) (L := L) ι E)
          (localArtinMap_hasFiniteArtinCoordinates (k := L) p
            (finiteAbelianLayerBaseChange (k := k) (L := L) ι E) x)
      _ = finiteLayerArtinHom (k := k) p E
        (fieldNormUnits (k := k) (L := L) x) :=
        DFunLike.congr_fun
          (finiteArtin_baseNorm_restrict (k := k) (L := L) p ι E) x
  have hright :
      ((limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (localArtinMap (k := k) p
              (fieldNormUnits (k := k) (L := L) x))) : E.1 ≃ₐ[k] E.1) =
        finiteLayerArtinHom (k := k) p E
          (fieldNormUnits (k := k) (L := L) x) :=
    localArtinMap_hasFiniteArtinCoordinates (k := k) p E
      (fieldNormUnits (k := k) (L := L) x)
  exact hleft.trans hright.symm

/-- **N2 — canonical norm compatibility.** Canonical abelianized restriction carries
`Art_L(x)` to `Art_k(N_{L/k}x)`. -/
theorem artin_norm_compat
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (x : Lˣ) :
    galAbelianizationRestrictionHom (k := k) (L := L)
        (localArtinMap (k := L) p x) =
      localArtinMap (k := k) p (fieldNormUnits (k := k) (L := L) x) :=
  artin_norm_compat_ofEquiv (k := k) (L := L) p
    (algebraicClosureTowerEquiv (k := k) (L := L)) x

/-! ## T — transfer functoriality -/

section TransferFunctoriality

variable [CharZero k]

/-- **T3 — finite-coordinate transfer formula.** At every finite abelian layer `M/L`,
the coordinate of transfer applied to `Art_k(x)` is the finite Artin symbol of the scalar
inclusion of `x` into `Lˣ`.  This is the finite class-formation core of transfer
functoriality; compare Serre, *Local Fields*, XIII §3. -/
theorem artin_transfer_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (M : FiniteAbelianIntermediateField L (AlgebraicClosure L)) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op M)).hom
        (absoluteAbelianizationToLimit (k := L)
          (galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
            (localArtinMap (k := k) p x))) =
      finiteLayerArtinHom (k := L) p M
        (Units.map (algebraMap k L).toMonoidHom x) := by
  exact LocalFieldBasics.artin_transfer_finiteCoordinate
    (k := k) (L := L) p ι M x

/-- **T4 — transfer compatibility of local reciprocity.** Scalar inclusion on
multiplicative groups corresponds to group-theoretic transfer on abelianized absolute Galois
groups.  U0 reduces the equality to T3 at every finite layer; compare Serre,
*Local Fields*, XIII §3. -/
theorem artin_transfer_compat_ofEquiv
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ) :
    localArtinMap (k := L) p
        (Units.map (algebraMap k L).toMonoidHom x) =
      galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
        (localArtinMap (k := k) p x) := by
  letI : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := L)
  intro M
  exact
    (localArtinMap_hasFiniteArtinCoordinates (k := L) p M
      (Units.map (algebraMap k L).toMonoidHom x)).trans
      (artin_transfer_finiteCoordinate (k := k) (L := L) p ι M x).symm

/-- **T8 — canonical transfer compatibility.** Scalar inclusion on multiplicative groups
corresponds to canonical group-theoretic transfer on absolute abelianized Galois groups. -/
theorem artin_transfer_compat
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (x : kˣ) :
    localArtinMap (k := L) p
        (Units.map (algebraMap k L).toMonoidHom x) =
      galAbelianizationTransferHom (k := k) (L := L)
        (localArtinMap (k := k) p x) :=
  artin_transfer_compat_ofEquiv (k := k) (L := L) p
    (algebraicClosureTowerEquiv (k := k) (L := L)) x

end TransferFunctoriality

/-! ## E — field-equivalence and conjugation equivariance -/

section Equivariance

variable {k' : Type}
  [Field k'] [ValuativeRel k'] [TopologicalSpace k']
  [IsNonarchimedeanLocalField k']

/-- **E2 — finite Artin equivariance.** Every finite coordinate of the transported Artin
symbol is the finite Artin symbol after mapping units through the p-adic field equivalence.
This is the finite fundamental-class naturality core; compare Milne, *Class Field Theory*,
III §3. -/
theorem artin_equiv_finiteCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] k']
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k')
    (E : FiniteAbelianIntermediateField k' (AlgebraicClosure k')) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k') (K := AlgebraicClosure k') ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k')
          (galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e
            (localArtinMap (k := k) p x))) =
      finiteLayerArtinHom (k := k') p E (Units.map e.toMonoidHom x) := by
  exact LocalFieldBasics.artin_equiv_finiteCoordinate (k := k) (k' := k') p e E x

/-- **E3 — field-equivalence equivariance of local reciprocity.** Transporting
`Art_k(x)` through the induced equivalence of abelianized absolute Galois groups equals
`Art_{k'}(e(x))`; compare Serre, *Local Fields*, XIII §3. -/
theorem artin_algEquiv_equivariant
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] k']
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k') (x : kˣ) :
    galAbelianizationEquivOfAlgEquiv (k := k) (k' := k') p e
        (localArtinMap (k := k) p x) =
      localArtinMap (k := k') p (Units.map e.toMonoidHom x) := by
  letI : CharZero k' :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k').injective
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := k')
  intro E
  exact (artin_equiv_finiteCoordinate (k := k) (k' := k') p e E x).trans
    (localArtinMap_hasFiniteArtinCoordinates (k := k') p E
      (Units.map e.toMonoidHom x)).symm

/-- **E4 — automorphism equivariance.** The field-equivalence theorem specialized to a
`ℚ_[p]`-algebra automorphism of `k`.  This is deliberately named `aut`, reserving
`conj` for a future statement about an explicitly specified inner-conjugation action. -/
theorem artin_aut_equivariant
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (e : k ≃ₐ[ℚ_[p]] k) (x : kˣ) :
    galAbelianizationEquivOfAlgEquiv (k := k) (k' := k) p e
        (localArtinMap (k := k) p x) =
      localArtinMap (k := k) p (Units.map e.toMonoidHom x) :=
  artin_algEquiv_equivariant (k := k) (k' := k) p e x

end Equivariance

end ArtinFunctorialityV3

/-! ## Layer 4-v3 over an arbitrary integer coefficient ring

The capstones above pin the base fields to `Type 0` through the local Artin map.  The companions
below run the same arguments over an arbitrary `IsIntegerCoeffRing`, and hence for base fields in
any universe.  Only the nodes consumed by the `Otriangle.LCFTImpl` bridge are duplicated: U1
(finite Artin coordinates of the constructed map), N1 (norm compatibility) and T4 (transfer
compatibility).  U0 needs no companion — `absoluteAbelianization_eq_of_finiteCoordinates` is
already stated at any universe. -/

section ArtinFunctorialityV3OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- **U1 over an arbitrary integer coefficient ring.** Every finite projection of
`localArtinMapOfCoeff` is the canonical finite Artin homomorphism over the same coefficient ring.
This is `localArtinMap_hasFiniteArtinCoordinates` for a base field in any universe. -/
theorem localArtinMapOfCoeff_finiteArtinCoordinate
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) (x : kˣ) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k)
          (LocalFieldBasics.localArtinMapOfCoeff R (k := k) p x)) =
      LocalFieldBasics.finiteLayerArtinHomOfCoeff R (k := k) p E x := by
  have hcomp :
      absoluteAbelianizationToLimit (k := k)
          (LocalFieldBasics.localArtinMapOfCoeff R (k := k) p x) =
        LocalFieldBasics.finiteArtinConeLiftOfCoeff R (k := k) p x :=
    DFunLike.congr_fun
      (absoluteAbelianizationToLimit_comp_localArtinMapOfCoeff R (k := k) p) x
  calc
    _ = (limit.π
          (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op E)).hom
        (LocalFieldBasics.finiteArtinConeLiftOfCoeff R (k := k) p x) := congrArg _ hcomp
    _ = _ := by
      simpa only [LocalFieldBasics.finiteArtinConeOfCoeff] using
        finiteArtinConeLiftOfCoeff_π R (k := k) p E x

variable {L : Type u}
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [ValuativeExtension k L]

/-- **N1 over an arbitrary integer coefficient ring.** Abelianized restriction carries
`Art_L(x)` to `Art_k(N_{L/k}x)`.  This is `artin_norm_compat_ofEquiv` for base fields in any
universe. -/
theorem artinOfCoeff_norm_compat_ofEquiv
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (x : Lˣ) :
    galAbelianizationRestrictionHomOfEquiv (k := k) (L := L) ι
        (LocalFieldBasics.localArtinMapOfCoeff R (k := L) p x) =
      LocalFieldBasics.localArtinMapOfCoeff R (k := k) p
        (fieldNormUnits (k := k) (L := L) x) := by
  letI : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := k)
  intro E
  have hleft :
      ((limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (galAbelianizationRestrictionHomOfEquiv (k := k) (L := L) ι
              (LocalFieldBasics.localArtinMapOfCoeff R (k := L) p x))) :
            E.1 ≃ₐ[k] E.1) =
        LocalFieldBasics.finiteLayerArtinHomOfCoeff R (k := k) p E
          (fieldNormUnits (k := k) (L := L) x) := by
    calc
      _ = finiteAbelianLayerRestriction (k := k) (L := L) ι E
        ((limit.π
          (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op (finiteAbelianLayerBaseChange (k := k) (L := L) ι E))).hom
          (absoluteAbelianizationToLimit (k := L)
            (LocalFieldBasics.localArtinMapOfCoeff R (k := L) p x))) :=
        galAbelianizationRestrictionHom_finiteCoordinate
          (k := k) (L := L) ι E (LocalFieldBasics.localArtinMapOfCoeff R (k := L) p x)
      _ = finiteAbelianLayerRestriction (k := k) (L := L) ι E
        (LocalFieldBasics.finiteLayerArtinHomOfCoeff R (k := L) p
          (finiteAbelianLayerBaseChange (k := k) (L := L) ι E) x) :=
        congrArg (finiteAbelianLayerRestriction (k := k) (L := L) ι E)
          (localArtinMapOfCoeff_finiteArtinCoordinate R (k := L) p
            (finiteAbelianLayerBaseChange (k := k) (L := L) ι E) x)
      _ = LocalFieldBasics.finiteLayerArtinHomOfCoeff R (k := k) p E
        (fieldNormUnits (k := k) (L := L) x) :=
        DFunLike.congr_fun
          (finiteArtinOfCoeff_baseNorm_restrict R (k := k) (L := L) p ι E) x
  have hright :
      ((limit.π
        (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
          forget₂ FiniteGrp ProfiniteGrp)
        (Opposite.op E)).hom
          (absoluteAbelianizationToLimit (k := k)
            (LocalFieldBasics.localArtinMapOfCoeff R (k := k) p
              (fieldNormUnits (k := k) (L := L) x))) : E.1 ≃ₐ[k] E.1) =
        LocalFieldBasics.finiteLayerArtinHomOfCoeff R (k := k) p E
          (fieldNormUnits (k := k) (L := L) x) :=
    localArtinMapOfCoeff_finiteArtinCoordinate R (k := k) p E
      (fieldNormUnits (k := k) (L := L) x)
  exact hleft.trans hright.symm

/-- **T4 over an arbitrary integer coefficient ring.** Scalar inclusion on multiplicative
groups corresponds to group-theoretic transfer on abelianized absolute Galois groups.  This is
`artin_transfer_compat_ofEquiv` for base fields in any universe. -/
theorem artinOfCoeff_transfer_compat_ofEquiv
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (x : kˣ) :
    LocalFieldBasics.localArtinMapOfCoeff R (k := L) p
        (Units.map (algebraMap k L).toMonoidHom x) =
      galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
        (LocalFieldBasics.localArtinMapOfCoeff R (k := k) p x) := by
  letI : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  apply absoluteAbelianization_eq_of_finiteCoordinates (k := L)
  intro M
  exact
    (localArtinMapOfCoeff_finiteArtinCoordinate R (k := L) p M
      (Units.map (algebraMap k L).toMonoidHom x)).trans
      (artinOfCoeff_transfer_finiteCoordinate R (k := k) (L := L) p ι M x).symm

end ArtinFunctorialityV3OfCoeff

end LocalFieldBasics.Blueprint
