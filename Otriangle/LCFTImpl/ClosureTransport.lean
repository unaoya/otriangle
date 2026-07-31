import Otriangle.LCFTImpl.PadicStructure
import Otriangle.LFB.GaloisAction.LocalArtinMap
import Otriangle.LFB.GaloisAction.LocalArtinInjectivity
import Otriangle.LFB.GaloisAction.LocalArtinUnitInertiaEquality
import Otriangle.LFB.GaloisAction.FrobeniusProjection
import Otriangle.LFB.LocalField.OrdHom

/-!
# Transport between the two absolute Galois-group presentations

The vendored `LocalFieldBasics` local Artin map lands in the topological abelianization of
`AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, computed with Mathlib's algebraic closure, while
`Anabelian.LCFT` presents the absolute Galois group through the algebraic closure fixed by the
pointing, `K.algebraicClosure`.  This file constructs the comparison isomorphisms between the two
presentations and transports the local Artin map together with its injectivity, continuity and
the identification of the image of the integer units with the abelianized inertia subgroup.

## Main definitions

* `Anabelian.LCFT.closureEquiv`: a fixed `K`-algebra equivalence
  `AlgebraicClosure K ≃ₐ[K] K.algebraicClosure`.
* `Anabelian.LCFT.galoisGroupEquiv`: the induced isomorphism of absolute Galois groups, with
  continuity in both directions (`galoisGroupContinuousEquiv`).
* `Anabelian.LCFT.abelianizedGaloisGroupEquiv`: the induced isomorphism of topological
  abelianizations.
* `Anabelian.LCFT.artinMap`: the `LocalFieldBasics` local Artin map transported to the pointed
  presentation, with `artinMap_injective`, `artinMap_continuous` and
  `artinMap_integerUnits_image`.

## Universe note

Everything below is stated for `PointedMixedCharLocalField.{u}` at an arbitrary universe `u`.
The vendored `LocalFieldBasics` local Artin map is used through its `…OfCoeff` companions at the
integer coefficient ring `ULift.{u} ℤ`, which are available for a base field in any universe.
-/

noncomputable section

open ValuativeRel

namespace Anabelian
namespace LCFT

open OTriangle
open scoped commutatorElement

/-! ### Topological-abelianization transport

Replicated (with attribution) from `Otriangle/MonoAnabelian/GroupTransport.lean`
(`Anabelian.OTriangle.TopologicalAbelianization.map` and `.congr`), so that `LCFTImpl` does not
pull in the heavy `MonoAnabelian` import chain. -/

/-- A continuous group homomorphism descends to topological abelianizations.
Replicated from `Otriangle/MonoAnabelian/GroupTransport.lean`
(`TopologicalAbelianization.map`). -/
private noncomputable def abelianizationTransportMap
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    TopologicalAbelianization G →* TopologicalAbelianization H :=
  QuotientGroup.map (Subgroup.topologicalClosure (commutator G))
    (Subgroup.topologicalClosure (commutator H)) f (by
      apply Subgroup.topologicalClosure_minimal
        (t := Subgroup.comap f (Subgroup.topologicalClosure (commutator H)))
      · change ⁅(⊤ : Subgroup G), ⊤⁆ ≤
          Subgroup.comap f (Subgroup.topologicalClosure (commutator H))
        rw [Subgroup.commutator_le]
        intro g _ h _
        change f ⁅g, h⁆ ∈ Subgroup.topologicalClosure (commutator H)
        rw [map_commutatorElement]
        exact Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      · change IsClosed (f ⁻¹' (Subgroup.topologicalClosure (commutator H) : Set H))
        exact (Subgroup.isClosed_topologicalClosure _).preimage hf)

/-- The descended homomorphism on topological abelianizations is continuous: continuity descends
along the quotient map on the source. -/
private theorem abelianizationTransportMap_continuous
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    Continuous (abelianizationTransportMap f hf) := by
  apply (QuotientGroup.isQuotientMap_mk
    (Subgroup.topologicalClosure (commutator G))).continuous_iff.2
  exact (QuotientGroup.continuous_mk.comp hf).congr fun g => rfl

/-- A continuous group equivalence induces an equivalence of topological abelianizations.
Replicated from `Otriangle/MonoAnabelian/GroupTransport.lean`
(`TopologicalAbelianization.congr`). -/
private noncomputable def abelianizationCongr
    {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) :
    TopologicalAbelianization G ≃* TopologicalAbelianization H where
  toFun := abelianizationTransportMap e.toMulEquiv.toMonoidHom e.continuous
  invFun := abelianizationTransportMap e.symm.toMulEquiv.toMonoidHom e.symm.continuous
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ g => exact congrArg (QuotientGroup.mk'
        (Subgroup.topologicalClosure (commutator G))) (e.symm_apply_apply g)
  right_inv y := by
    induction y using Quotient.inductionOn with
    | _ h => exact congrArg (QuotientGroup.mk'
        (Subgroup.topologicalClosure (commutator H))) (e.apply_symm_apply h)
  map_mul' := (abelianizationTransportMap e.toMulEquiv.toMonoidHom e.continuous).map_mul

/-! ### Krull-topology continuity of conjugation transport -/

/-- Conjugating automorphisms by an algebra equivalence is continuous for the Krull topologies.
Replicated from `Otriangle/LCFT.lean` (`continuous_autCongr`, `private` there). -/
private theorem continuous_autCongr
    {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Continuous (AlgEquiv.autCongr e : (A ≃ₐ[k] A) → (B ≃ₐ[k] B)) := by
  apply continuous_of_tendsto_nhds_one (AlgEquiv.autCongr e).toMonoidHom
  rw [Filter.tendsto_def]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff k B] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  letI : FiniteDimensional k E := hE
  let F : IntermediateField k A := E.map e.symm.toAlgHom
  have hF : FiniteDimensional k F := by
    exact Module.Finite.equiv
      (IntermediateField.equivMap E e.symm.toAlgHom).toLinearEquiv
  rw [krullTopology_mem_nhds_one_iff k A]
  refine ⟨F, hF, ?_⟩
  intro σ hσ
  apply hEs
  change σ ∈ F.fixingSubgroup at hσ
  change AlgEquiv.autCongr e σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  change e (σ (e.symm x)) = x
  rw [hσ]
  · exact e.apply_symm_apply x
  · exact ⟨x, hx, rfl⟩

/-! ### The comparison of the two presentations -/

universe u

variable (K : PointedMixedCharLocalField.{u})

/-- The comparison between Mathlib's algebraic closure of `K` and the algebraic closure fixed by
the pointing.  Both are algebraic closures of `K.carrier`, so `IsAlgClosure.equiv` supplies a
`K`-algebra equivalence; this definition fixes one such equivalence once and for all. -/
noncomputable def closureEquiv : AlgebraicClosure K ≃ₐ[K] K.algebraicClosure :=
  IsAlgClosure.equiv K (AlgebraicClosure K) K.algebraicClosure

/-- Conjugation transport of automorphisms along `closureEquiv`, identifying the
`LocalFieldBasics` presentation of the absolute Galois group with the pointed presentation. -/
noncomputable def galoisGroupEquiv :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ≃* AbsoluteGaloisGroup K :=
  AlgEquiv.autCongr (closureEquiv K)

/-- The Galois-group comparison is continuous for the Krull topologies. -/
theorem galoisGroupEquiv_continuous : Continuous (galoisGroupEquiv K) :=
  continuous_autCongr (closureEquiv K)

/-- The inverse Galois-group comparison is continuous for the Krull topologies. -/
theorem galoisGroupEquiv_symm_continuous : Continuous (galoisGroupEquiv K).symm := by
  unfold galoisGroupEquiv
  rw [AlgEquiv.autCongr_symm]
  exact continuous_autCongr (closureEquiv K).symm

/-- `galoisGroupEquiv` packaged as a continuous multiplicative equivalence for the Krull
topologies. -/
noncomputable def galoisGroupContinuousEquiv :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ≃ₜ* AbsoluteGaloisGroup K where
  toMulEquiv := galoisGroupEquiv K
  continuous_toFun := galoisGroupEquiv_continuous K
  continuous_invFun := galoisGroupEquiv_symm_continuous K

/-- The equivalence of topological abelianizations induced by the Galois-group comparison. -/
noncomputable def abelianizedGaloisGroupEquiv :
    TopologicalAbelianization (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ≃*
      AbelianizedAbsoluteGaloisGroup K :=
  abelianizationCongr (galoisGroupContinuousEquiv K)

/-- Computation rule for the abelianized comparison on quotient representatives. -/
@[simp]
theorem abelianizedGaloisGroupEquiv_mk
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    abelianizedGaloisGroupEquiv K
        (QuotientGroup.mk' (Subgroup.topologicalClosure
          (commutator (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) σ) =
      abelianizationMk K (galoisGroupEquiv K σ) :=
  rfl

/-- The abelianized comparison is continuous for the quotient topologies. -/
theorem abelianizedGaloisGroupEquiv_continuous :
    Continuous (abelianizedGaloisGroupEquiv K) :=
  abelianizationTransportMap_continuous
    (galoisGroupContinuousEquiv K).toMulEquiv.toMonoidHom
    (galoisGroupContinuousEquiv K).continuous

/-! ### The transported local Artin map -/

/-- The `LocalFieldBasics` local Artin map of `K`, transported to the pointed presentation of the
abelianized absolute Galois group.  The canonical `ℚ_p`-structure of `K` from
`Otriangle.LCFTImpl.PadicStructure` supplies the instances demanded by
`LocalFieldBasics.localArtinMap`. -/
noncomputable def artinMap : Kˣ →* AbelianizedAbsoluteGaloisGroup K := by
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  exact (abelianizedGaloisGroupEquiv K).toMonoidHom.comp
    (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar).toMonoidHom

/-- The transported local Artin map is injective. -/
theorem artinMap_injective : Function.Injective (artinMap K) := by
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  exact (abelianizedGaloisGroupEquiv K).injective.comp
    (LocalFieldBasics.localArtinMapOfCoeff_injective (ULift.{u} ℤ) (k := K.carrier)
      K.residueChar)

/-- The transported local Artin map is continuous. -/
theorem artinMap_continuous : Continuous (artinMap K) := by
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  exact (abelianizedGaloisGroupEquiv_continuous K).comp
    (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar).continuous

/-- The transported local Artin map carries the integer units of `K` exactly onto the transported
abelianized inertia subgroup. -/
theorem artinMap_integerUnits_image :
    artinMap K '' Set.range (Units.map (algebraMap 𝒪[K] K).toMonoidHom) =
      abelianizedGaloisGroupEquiv K ''
        (LocalFieldBasics.inertiaImage (k := K.carrier) : Set _) := by
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  have hrange : Set.range (Units.map (algebraMap 𝒪[K] K).toMonoidHom) =
      Set.range (LocalFieldBasics.integerUnitsHom K.carrier) := by
    simp only [LocalFieldBasics.integerUnitsHom, Algebra.algebraMap_ofSubring]
  have hcoe : ⇑(artinMap K) = ⇑(abelianizedGaloisGroupEquiv K) ∘
      ⇑(LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar) := rfl
  rw [hrange, hcoe, Set.image_comp,
    LocalFieldBasics.localArtinMapOfCoeff_integerUnits_image_eq_inertiaImage
      (ULift.{u} ℤ) (k := K.carrier) K.residueChar]

end LCFT
end Anabelian
