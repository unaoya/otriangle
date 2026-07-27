import Otriangle.LFB.Extension.CanonicalLayerInstances
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Canonical finite residue Galois components

This file isolates the package-heavy construction of the canonical maps from the absolute Galois
group to finite Galois residue layers.  Its public API exposes evaluation, continuity, and named
restriction primitives without requiring downstream proofs to unfold the canonical unramified
layer packages.

## Main results

* `LocalFieldBasics.canonicalResidueComponent`: the component at a finite residue layer.
* `LocalFieldBasics.canonicalResidueComponent_apply`: its stable inner-component evaluation formula.
* `LocalFieldBasics.canonicalResidueComponent_continuous`: continuity of each component.
* `LocalFieldBasics.canonicalResidueTransition_comp`: functoriality of actual residue restriction.
-/

open ValuativeRel CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The restriction homomorphism between two finite Galois residue layers, with the categorical
functor coercions hidden behind a named monoid homomorphism. -/
noncomputable def canonicalResidueRestriction
    {F : Type*} [Field F]
    {E M : FiniteGaloisIntermediateField F (AlgebraicClosure F)} (h : E ≤ M) :
    (M ≃ₐ[F] M) →* (E ≃ₐ[F] E) :=
  ((finGaloisGroupFunctor F (AlgebraicClosure F)).map (homOfLE h).op).hom.hom

/-- The named finite residue restriction acts by the usual normal restriction. -/
theorem canonicalResidueRestriction_apply
    {F : Type*} [Field F]
    {E M : FiniteGaloisIntermediateField F (AlgebraicClosure F)}
    (h : E ≤ M) (τ : M ≃ₐ[F] M) :
    letI : Algebra E M := RingHom.toAlgebra (IntermediateField.inclusion h)
    letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    canonicalResidueRestriction h τ = τ.restrictNormal E := by
  rfl

/-! ## Named residue restriction in finite local towers -/

/-- The valuation on a finite local overfield restricts to the valuation on an intermediate local
field.  The proof uses the integral-closure descriptions of the two valuation rings. -/
theorem finiteLocalTowerValuativeExtension
    {k L M : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] :
    ValuativeExtension L M := by
  have isIntegral_map_iff (x : L) :
      IsIntegral (Valuation.integer (valuation k)) (algebraMap L M x) ↔
        IsIntegral (Valuation.integer (valuation k)) x := by
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      apply (algebraMap L M).injective
      rw [map_zero, Polynomial.hom_eval₂]
      simpa only [IsScalarTower.algebraMap_eq
        (Valuation.integer (valuation k)) L M] using hpx
    · intro hx
      exact hx.map (IsScalarTower.toAlgHom k L M)
  have algebraMap_mem_integer_iff (x : L) :
      algebraMap L M x ∈ Valuation.integer (valuation M) ↔
        x ∈ Valuation.integer (valuation L) := by
    rw [← integralClosure_eq_integer k M, ← integralClosure_eq_integer k L]
    exact isIntegral_map_iff x
  exact
    ⟨fun a b ↦ by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [← ValuativeRel.div_vle_one_iff ((map_ne_zero (algebraMap L M)).mpr hb),
          ← ValuativeRel.div_vle_one_iff hb, ← map_div₀]
        rw [Valuation.Compatible.vle_iff_le (v := valuation M),
          Valuation.Compatible.vle_iff_le (v := valuation L)]
        simp only [map_one]
        have hmemM : ∀ y : M, y ∈ Valuation.integer (valuation M) ↔ valuation M y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        have hmemL : ∀ y : L, y ∈ Valuation.integer (valuation L) ↔ valuation L y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        rw [← hmemM, ← hmemL]
        exact algebraMap_mem_integer_iff (a / b)⟩

/-- The residue-field algebra maps in a finite local tower form a scalar tower. -/
theorem finiteLocalTowerResidueScalarTower
    {k L M : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] :
    letI : ValuativeExtension L M :=
      finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
    IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M))) := by
  letI : ValuativeExtension L M :=
    finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply congrArg (Ideal.Quotient.mk
    (IsLocalRing.maximalIdeal (Valuation.integer (valuation M))))
  apply Subtype.ext
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq k L M) x.1

/-- In a finite local tower, the named residue Galois maps commute with the actual normal
restriction homomorphisms on both the local fields and their residue fields. -/
private theorem residueGalHom_restrictNormal
    {k L M : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] :
    letI : ValuativeExtension L M :=
      finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
    letI : IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M))) :=
        finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
    (AlgEquiv.restrictNormalHom
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))).comp
        (residueGalHom k M) =
      (residueGalHom k L).comp (AlgEquiv.restrictNormalHom L) := by
  letI : ValuativeExtension L M :=
    finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
  letI : IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M))) :=
    finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
  ext σ x
  simp only [MonoidHom.comp_apply]
  apply (algebraMap
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))).injective
  change algebraMap
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))
      ((residueGalHom k M σ).restrictNormal
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L))) x) = _
  rw [AlgEquiv.restrictNormal_commutes]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hresM (tau : M ≃ₐ[k] M) (y : Valuation.integer (valuation M)) :
      residueGalHom k M tau
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
            (Valuation.integer (valuation M))) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal
          (Valuation.integer (valuation M))) (tau • y) := rfl
  have hresL (tau : L ≃ₐ[k] L) (y : Valuation.integer (valuation L)) :
      residueGalHom k L tau
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
            (Valuation.integer (valuation L))) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal
          (Valuation.integer (valuation L))) (tau • y) := rfl
  have halg (y : Valuation.integer (valuation L)) :
      algebraMap
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
            (Valuation.integer (valuation L))) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal
          (Valuation.integer (valuation M)))
          (algebraMap (Valuation.integer (valuation L))
            (Valuation.integer (valuation M)) y) := rfl
  rw [halg, hresM, hresL, halg]
  apply congrArg (Ideal.Quotient.mk
    (IsLocalRing.maximalIdeal (Valuation.integer (valuation M))))
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ L (x : L)).symm

/-! ## Canonical residue objects -/

/-- The positive degree attached to a finite Galois residue subfield. -/
def canonicalResidueDegree {F : Type*} [Field F]
    (E : FiniteGaloisIntermediateField F (AlgebraicClosure F)) :
    CanonicalUnramifiedDegree :=
  { val := Module.finrank F E
    ne_zero := (Module.finrank_pos (R := F) (M := E)).ne' }

/-- Inclusion of finite Galois subfields induces divisibility of their canonical residue degrees. -/
theorem canonicalResidueDegree_mono
    {F : Type*} [Field F] [Finite F]
    {E M : FiniteGaloisIntermediateField F (AlgebraicClosure F)} (h : E ≤ M) :
    canonicalResidueDegree E ≤ canonicalResidueDegree M := by
  letI : Algebra F E := E.algebra'
  letI : Algebra F M := M.algebra'
  letI : Finite M := Module.finite_of_finite F
  exact FiniteField.nonempty_algHom_iff_finrank_dvd.mp
    ⟨IntermediateField.inclusion h⟩

/-- The finite residue-layer functor underlying the canonical unramified-layer identification,
named separately so downstream types do not reduce the imported structure projection. -/
noncomputable def canonicalResidueFunctor
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    CategoryTheory.Functor CanonicalUnramifiedDegree
      (FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :=
  (canonicalUnramifiedLayer_residueIdentification (k := k)).residueFunctor

/-- The finite Galois residue object at one canonical unramified degree, named separately from the
reducible `Functor.obj` projection. -/
noncomputable def canonicalResidueObject
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]) :=
  (canonicalResidueFunctor (k := k)).obj n

/-- Divisibility of canonical degrees induces inclusion of the named finite residue objects. -/
theorem canonicalResidueObject_mono
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    canonicalResidueObject (k := k) m ≤ canonicalResidueObject (k := k) n :=
  ((canonicalResidueFunctor (k := k)).map (homOfLE h)).le

/-- The residue-field identification at one canonical unramified degree, named separately so its
type exposes only the stable functor API rather than the imported structure projection. -/
noncomputable def canonicalResidueIdentification
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) n.val))) ≃ₐ[𝓀[k]]
      canonicalResidueObject (k := k) n := by
  exact (canonicalUnramifiedLayer_residueIdentification (k := k)).identification n

/-! ## Canonical transition maps -/

/-- The actual inclusion algebra of two canonical unramified layers. -/
@[reducible] noncomputable def canonicalLayerAlgebra
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    Algebra ↥(canonicalUnramifiedLayer (k := k) m.val)
      ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  RingHom.toAlgebra
    (IntermediateField.inclusion
      (canonicalUnramifiedLayer_mono (k := k) h)).toRingHom

/-- Restriction from a larger canonical layer to a divisor layer, expressed using the literal
inclusion algebra and the global canonical-layer instances. -/
noncomputable def canonicalLayerTransition
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    (↥(canonicalUnramifiedLayer (k := k) n.val) ≃ₐ[k]
        ↥(canonicalUnramifiedLayer (k := k) n.val)) →*
      (↥(canonicalUnramifiedLayer (k := k) m.val) ≃ₐ[k]
        ↥(canonicalUnramifiedLayer (k := k) m.val)) :=
  @AlgEquiv.restrictNormalHom
    k inferInstance
    ↥(canonicalUnramifiedLayer (k := k) n.val) inferInstance inferInstance
    ↥(canonicalUnramifiedLayer (k := k) m.val) inferInstance inferInstance
    (canonicalLayerAlgebra (k := k) h)
    (@IsScalarTower.of_algebraMap_eq
      k ↥(canonicalUnramifiedLayer (k := k) m.val)
        ↥(canonicalUnramifiedLayer (k := k) n.val)
      inferInstance inferInstance inferInstance inferInstance
      (canonicalLayerAlgebra (k := k) h) inferInstance
      (fun x => congrFun rfl x))
    inferInstance

/-- A larger canonical layer is finite-dimensional over every divisor layer. -/
theorem canonicalLayerRelativeFiniteDimensional
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    @Module.Finite
      ↥(canonicalUnramifiedLayer (k := k) m.val)
      ↥(canonicalUnramifiedLayer (k := k) n.val)
      inferInstance inferInstance
      (@Algebra.toModule
        ↥(canonicalUnramifiedLayer (k := k) m.val)
        ↥(canonicalUnramifiedLayer (k := k) n.val)
        inferInstance inferInstance (canonicalLayerAlgebra (k := k) h)) :=
  @Module.Finite.of_restrictScalars_finite
    k
    ↥(canonicalUnramifiedLayer (k := k) m.val)
    ↥(canonicalUnramifiedLayer (k := k) n.val)
    inferInstance inferInstance inferInstance inferInstance
    (@Algebra.toModule
      ↥(canonicalUnramifiedLayer (k := k) m.val)
      ↥(canonicalUnramifiedLayer (k := k) n.val)
      inferInstance inferInstance (canonicalLayerAlgebra (k := k) h))
    inferInstance
    (@IsScalarTower.of_algebraMap_eq
      k ↥(canonicalUnramifiedLayer (k := k) m.val)
        ↥(canonicalUnramifiedLayer (k := k) n.val)
      inferInstance inferInstance inferInstance inferInstance
      (canonicalLayerAlgebra (k := k) h) inferInstance
      (fun x => congrFun rfl x))
    inferInstance

/-- The embedding between actual residue fields of canonical layers, transported through their
canonical identifications into the fixed residue-field algebraic closure. -/
noncomputable def canonicalResidueEmbedding
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) m.val)))) →ₐ[𝓀[k]]
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val)))) :=
  (canonicalResidueIdentification (k := k) n).symm.toAlgHom.comp
      ((IntermediateField.inclusion (canonicalResidueObject_mono (k := k) h)).comp
        (canonicalResidueIdentification (k := k) m).toAlgHom)

/-- The transported residue embeddings obey the divisibility-transition composition law. -/
theorem canonicalResidueEmbedding_comp
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {l m n : CanonicalUnramifiedDegree} (hlm : l ≤ m) (hmn : m ≤ n) :
    (canonicalResidueEmbedding (k := k) hmn).comp
        (canonicalResidueEmbedding (k := k) hlm) =
      canonicalResidueEmbedding (k := k) (hlm.trans hmn) := by
  apply AlgHom.ext
  intro x
  simp [canonicalResidueEmbedding]

/-- The algebra carried by the transported embedding of actual residue fields. -/
@[reducible] noncomputable def canonicalResidueAlgebra
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    Algebra
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val))))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val)))) :=
  RingHom.toAlgebra (canonicalResidueEmbedding (k := k) h).toRingHom

/-- Restriction between automorphism groups of the actual residue fields, using the global
canonical-layer instances and explicit residue algebra. -/
noncomputable def canonicalResidueTransition
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    ((IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val)))) ≃ₐ[𝓀[k]]
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
          ↥(canonicalUnramifiedLayer (k := k) n.val))))) →*
      ((IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val)))) ≃ₐ[𝓀[k]]
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
          ↥(canonicalUnramifiedLayer (k := k) m.val))))) :=
  @AlgEquiv.restrictNormalHom
    𝓀[k] inferInstance
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) n.val)))) inferInstance inferInstance
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) m.val)))) inferInstance inferInstance
    (canonicalResidueAlgebra (k := k) h)
    (@IsScalarTower.of_algebraMap_eq
      𝓀[k]
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val))))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val))))
      inferInstance inferInstance inferInstance inferInstance
      (canonicalResidueAlgebra (k := k) h) inferInstance
      (fun x => by
        exact (canonicalResidueEmbedding (k := k) h).commutes x |>.symm))
    inferInstance

/-- Restriction along a transported residue embedding commutes with evaluation. -/
theorem canonicalResidueTransition_commutes
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n)
    (σ : (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val)))) ≃ₐ[𝓀[k]]
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
          ↥(canonicalUnramifiedLayer (k := k) n.val)))))
    (x : IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) m.val)))) :
    canonicalResidueEmbedding (k := k) h
        (canonicalResidueTransition (k := k) h σ x) =
      σ (canonicalResidueEmbedding (k := k) h x) := by
  simp only [canonicalResidueTransition, AlgEquiv.restrictNormalHom,
    MonoidHom.mk'_apply]
  change
    (@algebraMap
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val))))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val))))
      inferInstance inferInstance (canonicalResidueAlgebra (k := k) h)) _ =
    σ ((@algebraMap
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val))))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val))))
      inferInstance inferInstance (canonicalResidueAlgebra (k := k) h)) x)
  rw [AlgEquiv.restrictNormal_commutes]

/-- The actual residue-field restriction maps satisfy the functor composition law. -/
theorem canonicalResidueTransition_comp
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {l m n : CanonicalUnramifiedDegree} (hlm : l ≤ m) (hmn : m ≤ n) :
    canonicalResidueTransition (k := k) (hlm.trans hmn) =
      (canonicalResidueTransition (k := k) hlm).comp
        (canonicalResidueTransition (k := k) hmn) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  simp only [MonoidHom.comp_apply]
  apply (canonicalResidueEmbedding (k := k) (hlm.trans hmn)).injective
  calc
    canonicalResidueEmbedding (k := k) (hlm.trans hmn)
        (canonicalResidueTransition (k := k) (hlm.trans hmn) σ x) =
        σ (canonicalResidueEmbedding (k := k) (hlm.trans hmn) x) :=
      canonicalResidueTransition_commutes (k := k) (hlm.trans hmn) σ x
    _ = σ (canonicalResidueEmbedding (k := k) hmn
        (canonicalResidueEmbedding (k := k) hlm x)) :=
      congrArg σ (DFunLike.congr_fun
        (canonicalResidueEmbedding_comp (k := k) hlm hmn) x).symm
    _ = canonicalResidueEmbedding (k := k) hmn
        (canonicalResidueTransition (k := k) hmn σ
          (canonicalResidueEmbedding (k := k) hlm x)) :=
      (canonicalResidueTransition_commutes (k := k) hmn σ
        (canonicalResidueEmbedding (k := k) hlm x)).symm
    _ = canonicalResidueEmbedding (k := k) hmn
        (canonicalResidueEmbedding (k := k) hlm
          (canonicalResidueTransition (k := k) hlm
            (canonicalResidueTransition (k := k) hmn σ) x)) :=
      congrArg (canonicalResidueEmbedding (k := k) hmn)
        (canonicalResidueTransition_commutes (k := k) hlm
          (canonicalResidueTransition (k := k) hmn σ) x).symm
    _ = canonicalResidueEmbedding (k := k) (hlm.trans hmn)
        (canonicalResidueTransition (k := k) hlm
          (canonicalResidueTransition (k := k) hmn σ) x) :=
      DFunLike.congr_fun
        (canonicalResidueEmbedding_comp (k := k) hlm hmn) _

/-- Two finite Galois subfields of a finite field's algebraic closure with equal degree coincide. -/
private theorem finiteResidueIntermediate_eq_of_finrank_eq {F : Type*}
    [Field F] [Finite F]
    (E M : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (hfin : Module.finrank F E = Module.finrank F M) : E = M := by
  letI : Algebra F E := E.algebra'
  letI : Algebra F M := M.algebra'
  letI : Finite M := Module.finite_of_finite F
  have hd : Module.finrank F E ∣ Module.finrank F M := hfin ▸ dvd_refl _
  let φ : E →ₐ[F] M := Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd hd)
  let g : E →ₐ[F] AlgebraicClosure F := M.1.val.comp φ
  let σ : E ≃ₐ[F] E :=
    Normal.algHomEquivAut F (AlgebraicClosure F) (E := E) g
  have hle : E.1 ≤ M.1 := by
    intro x hx
    let xE : E := ⟨x, hx⟩
    let y : E := σ.symm xE
    have hinv :=
      (Normal.algHomEquivAut F (AlgebraicClosure F) (E := E)).symm_apply_apply g
    have hgy : g y = x := by
      have happ := DFunLike.congr_fun hinv y
      rw [← happ]
      change ((σ y : E) : AlgebraicClosure F) = x
      exact congrArg Subtype.val (σ.apply_symm_apply xE)
    dsimp [g] at hgy
    rw [← hgy]
    exact (φ y).property
  apply FiniteGaloisIntermediateField.val_injective
  exact IntermediateField.eq_of_le_of_finrank_eq hle hfin

/-- The concrete canonical residue functor has, at the degree of `E`, exactly the subfield `E`.
This is finite-field uniqueness by degree, with the degree of the functor value read through the
packaged residue identification. -/
theorem canonicalResidueFunctor_obj_eq
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (AlgebraicClosure
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))) :
    canonicalResidueObject (k := k) (canonicalResidueDegree E) = E := by
  let d := canonicalResidueDegree E
  let P := canonicalUnramifiedLayer_package (k := k) d
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let e := canonicalResidueIdentification (k := k) d
  apply finiteResidueIntermediate_eq_of_finrank_eq
  calc
    Module.finrank
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
        (canonicalResidueObject (k := k) d) =
        Module.finrank
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
          (IsLocalRing.ResidueField ↥(Valuation.integer (valuation U))) :=
      (LinearEquiv.finrank_eq e.toLinearEquiv).symm
    _ = Module.finrank k U := P.unramified
    _ = d.val := P.finrank_eq
    _ = Module.finrank
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))) E := rfl

/-- The canonical residue object of the degree of `E`, transported to the literal subfield `E`.
Naming this equivalence prevents downstream proofs from reducing the dependent `equivOfEq` term. -/
noncomputable def canonicalResidueObjectEquiv
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    (canonicalResidueObject (k := k) (canonicalResidueDegree E)).1 ≃ₐ[𝓀[k]] E.1 :=
  IntermediateField.equivOfEq
    (congrArg FiniteGaloisIntermediateField.toIntermediateField
      (canonicalResidueFunctor_obj_eq E))

/-- Conjugating finite-field automorphisms by arbitrary base-field equivalences commutes with
restriction.  Every finite-field automorphism is a power of Frobenius, and algebra equivalences
preserve that power formula. -/
theorem finiteField_autCongr_restrict
    {F A B : Type*} [Field F] [Finite F] [Fact (ringChar F).Prime]
    [Field A] [Algebra F A] [IsGalois F A]
    [Field B] [Algebra F B] [Algebra A B]
    [IsScalarTower F A B] [Finite B]
    {E M : FiniteGaloisIntermediateField F (AlgebraicClosure F)} (h : E ≤ M)
    (eM : B ≃ₐ[F] M) (eE : A ≃ₐ[F] E)
    (tauM : B ≃ₐ[F] B) (tauE : A ≃ₐ[F] A)
    (htau : tauM.restrictNormal A = tauE) :
    letI : Algebra E M := RingHom.toAlgebra (IntermediateField.inclusion h)
    letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    (AlgEquiv.autCongr eM tauM).restrictNormal E = AlgEquiv.autCongr eE tauE := by
  letI : Algebra E M := RingHom.toAlgebra (IntermediateField.inclusion h)
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  obtain ⟨i, hiM⟩ :=
    FiniteField.exists_forall_apply_eq_pow F (ringChar F) B tauM
  have hiE (x : A) : tauE x = x ^ (Nat.card F ^ i) := by
    apply (algebraMap A B).injective
    calc
      algebraMap A B (tauE x) =
          algebraMap A B (tauM.restrictNormal A x) :=
        congrArg (algebraMap A B) (DFunLike.congr_fun htau x).symm
      _ = tauM (algebraMap A B x) := AlgEquiv.restrictNormal_commutes tauM A x
      _ = (algebraMap A B x) ^ (Nat.card F ^ i) := hiM _
      _ = algebraMap A B (x ^ (Nat.card F ^ i)) :=
        (map_pow (algebraMap A B) x (Nat.card F ^ i)).symm
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E M).injective
  rw [AlgEquiv.restrictNormal_commutes]
  change eM (tauM (eM.symm (algebraMap E M x))) =
    algebraMap E M (eE (tauE (eE.symm x)))
  rw [hiM, hiE, map_pow, map_pow, eM.apply_symm_apply,
    eE.apply_symm_apply, map_pow]

/-- A base-field embedding between finite extensions intertwines two automorphisms whenever the
larger automorphism restricts to the smaller one.  This is independent of the chosen embedding
because finite-field automorphisms are powers of Frobenius. -/
theorem finiteField_embedding_equivariant_of_restrict
    {F A B : Type*} [Field F] [Finite F] [Fact (ringChar F).Prime]
    [Field A] [Algebra F A] [IsGalois F A]
    [Field B] [Algebra F B] [Algebra A B]
    [IsScalarTower F A B] [Finite B]
    (e : A →ₐ[F] B) (τB : B ≃ₐ[F] B) (τA : A ≃ₐ[F] A)
    (hτ : τB.restrictNormal A = τA) (x : A) :
    e (τA x) = τB (e x) := by
  obtain ⟨i, hiB⟩ := FiniteField.exists_forall_apply_eq_pow F (ringChar F) B τB
  have hiA (y : A) : τA y = y ^ (Nat.card F ^ i) := by
    apply (algebraMap A B).injective
    calc
      algebraMap A B (τA y) = algebraMap A B (τB.restrictNormal A y) :=
        congrArg (algebraMap A B) (DFunLike.congr_fun hτ y).symm
      _ = τB (algebraMap A B y) := AlgEquiv.restrictNormal_commutes τB A y
      _ = (algebraMap A B y) ^ (Nat.card F ^ i) := hiB _
      _ = algebraMap A B (y ^ (Nat.card F ^ i)) :=
        (map_pow (algebraMap A B) y (Nat.card F ^ i)).symm
  rw [hiA, hiB, map_pow]

/-- Transporting a residue automorphism to the fixed residue-field algebraic closure commutes
with restriction along a canonical residue embedding. -/
theorem canonicalResidueGalHom_transportSquare
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n)
    (σ : ↥(canonicalUnramifiedLayer (k := k) n.val) ≃ₐ[k]
      ↥(canonicalUnramifiedLayer (k := k) n.val)) :
    canonicalResidueRestriction (canonicalResidueObject_mono (k := k) h)
        (AlgEquiv.autCongr (canonicalResidueIdentification (k := k) n)
          (residueGalHom k ↥(canonicalUnramifiedLayer (k := k) n.val) σ)) =
      AlgEquiv.autCongr (canonicalResidueIdentification (k := k) m)
        (canonicalResidueTransition (k := k) h
          (residueGalHom k ↥(canonicalUnramifiedLayer (k := k) n.val) σ)) := by
  rw [canonicalResidueRestriction_apply]
  exact @finiteField_autCongr_restrict
    𝓀[k]
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) m.val))))
    (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
      ↥(canonicalUnramifiedLayer (k := k) n.val))))
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance (canonicalResidueAlgebra (k := k) h)
    (@IsScalarTower.of_algebraMap_eq
      𝓀[k]
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) m.val))))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation
        ↥(canonicalUnramifiedLayer (k := k) n.val))))
      inferInstance inferInstance inferInstance inferInstance
      (canonicalResidueAlgebra (k := k) h) inferInstance
      (fun x => (canonicalResidueEmbedding (k := k) h).commutes x |>.symm))
    inferInstance
    (canonicalResidueObject (k := k) m) (canonicalResidueObject (k := k) n)
    (canonicalResidueObject_mono (k := k) h)
    (canonicalResidueIdentification (k := k) n)
    (canonicalResidueIdentification (k := k) m)
    (residueGalHom k ↥(canonicalUnramifiedLayer (k := k) n.val) σ)
    (canonicalResidueTransition (k := k) h
      (residueGalHom k ↥(canonicalUnramifiedLayer (k := k) n.val) σ))
    rfl

/-- The inner finite residue component before transport from the named canonical residue object to
the specified literal subfield. -/
noncomputable def canonicalResidueInnerComponent
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (AlgebraicClosure
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      (canonicalResidueObject (k := k) (canonicalResidueDegree E) ≃ₐ[
        IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))]
          canonicalResidueObject (k := k) (canonicalResidueDegree E)) := by
  let d := canonicalResidueDegree E
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  exact
    (AlgEquiv.autCongr (canonicalResidueIdentification (k := k) d)).toMonoidHom.comp
      ((residueGalHom k U).comp (AlgEquiv.restrictNormalHom U))

/-- Evaluation of the inner canonical residue component at an absolute Galois automorphism. -/
theorem canonicalResidueInnerComponent_apply
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
    (AlgebraicClosure
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    let d := canonicalResidueDegree E
    let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
    canonicalResidueInnerComponent E σ =
      AlgEquiv.autCongr (canonicalResidueIdentification (k := k) d)
        (residueGalHom k U (AlgEquiv.restrictNormalHom U σ)) := by
  rfl

/-- The inner canonical residue component is continuous. -/
theorem canonicalResidueInnerComponent_continuous
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (AlgebraicClosure
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))))) :
    Continuous (canonicalResidueInnerComponent E) := by
  let d := canonicalResidueDegree E
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let post : (U ≃ₐ[k] U) →*
      (canonicalResidueObject (k := k) d ≃ₐ[
        IsLocalRing.ResidueField ↥(Valuation.integer (valuation k))]
          canonicalResidueObject (k := k) d) :=
    (AlgEquiv.autCongr (canonicalResidueIdentification (k := k) d)).toMonoidHom.comp
      (residueGalHom k U)
  change Continuous (post.comp (AlgEquiv.restrictNormalHom U))
  exact (continuous_of_discreteTopology : Continuous post).comp
    (InfiniteGalois.restrictNormalHom_continuous
      (k := k) (K := AlgebraicClosure k)
      (canonicalUnramifiedLayer (k := k) d.val))

/-- The finite residue component obtained by transporting the inner component to the specified
literal finite Galois residue subfield. -/
noncomputable def canonicalResidueComponent
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →* (E ≃ₐ[𝓀[k]] E) :=
  (AlgEquiv.autCongr (canonicalResidueObjectEquiv E)).toMonoidHom.comp
    (canonicalResidueInnerComponent E)

/-- Evaluation of a canonical residue component through the stable inner-component API. -/
theorem canonicalResidueComponent_apply
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    canonicalResidueComponent E σ =
      AlgEquiv.autCongr (canonicalResidueObjectEquiv E)
        (canonicalResidueInnerComponent E σ) := by
  rfl

/-- Each canonical finite residue component is continuous. -/
theorem canonicalResidueComponent_continuous
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    Continuous (canonicalResidueComponent E) := by
  exact (continuous_of_discreteTopology : Continuous
    (AlgEquiv.autCongr (canonicalResidueObjectEquiv E)).toMonoidHom).comp
      (canonicalResidueInnerComponent_continuous E)

/-- Restricting a normal automorphism through two nested fields agrees with direct restriction,
provided the two algebra-map paths into the ambient field agree. -/
private theorem restrictNormal_eq_of_algebraMap_eq
    {F K₁ K₂ K₃ : Type*}
    [Field F] [Field K₁] [Field K₂] [Field K₃]
    [Algebra F K₁] [Algebra F K₂] [Algebra F K₃]
    [Algebra K₁ K₂] [Algebra K₁ K₃] [Algebra K₂ K₃]
    [IsScalarTower F K₁ K₂] [IsScalarTower F K₂ K₃]
    [IsScalarTower F K₁ K₃]
    [Normal F K₁] [Normal F K₂]
    (halg : ∀ x : K₁,
      algebraMap K₁ K₃ x = algebraMap K₂ K₃ (algebraMap K₁ K₂ x))
    (σ : K₃ ≃ₐ[F] K₃) :
    ((AlgEquiv.restrictNormalHom K₂) σ).restrictNormal K₁ =
      (AlgEquiv.restrictNormalHom K₁) σ := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap K₁ K₃).injective
  calc
    algebraMap K₁ K₃
        ((((AlgEquiv.restrictNormalHom K₂) σ).restrictNormal K₁) x) =
        algebraMap K₂ K₃
          (algebraMap K₁ K₂
            ((((AlgEquiv.restrictNormalHom K₂) σ).restrictNormal K₁) x)) :=
      halg _
    _ = algebraMap K₂ K₃
        (((AlgEquiv.restrictNormalHom K₂) σ) (algebraMap K₁ K₂ x)) :=
      congrArg (algebraMap K₂ K₃)
        (AlgEquiv.restrictNormal_commutes
          ((AlgEquiv.restrictNormalHom K₂) σ) K₁ x)
    _ = σ (algebraMap K₂ K₃ (algebraMap K₁ K₂ x)) :=
      AlgEquiv.restrictNormal_commutes σ K₂ (algebraMap K₁ K₂ x)
    _ = σ (algebraMap K₁ K₃ x) := congrArg σ (halg x).symm
    _ = algebraMap K₁ K₃ ((AlgEquiv.restrictNormalHom K₁) σ x) :=
      (AlgEquiv.restrictNormal_commutes σ K₁ x).symm

/-- Restriction from an ambient normal automorphism commutes with the residue Galois maps in a
finite local tower.  This packages the valuation and residue scalar-tower instances separately
from the finite-field transport used by the canonical cone. -/
theorem residueGalHom_restrictNormal_ambient
    {k L M A : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Field A]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra k A] [Algebra L A] [Algebra M A]
    [IsScalarTower k L A] [IsScalarTower k M A] [IsScalarTower L M A]
    [IsLocalHom (algebraMap L M)] (σ : A ≃ₐ[k] A) :
    letI : ValuativeExtension L M :=
      finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
    letI : IsScalarTower
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M))) :=
      finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
    (residueGalHom k M (AlgEquiv.restrictNormalHom M σ)).restrictNormal
        (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L))) =
      residueGalHom k L (AlgEquiv.restrictNormalHom L σ) := by
  letI : ValuativeExtension L M :=
    finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
  letI : IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M))) :=
    finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
  have hσ : ((AlgEquiv.restrictNormalHom M σ).restrictNormal L) =
      AlgEquiv.restrictNormalHom L σ := by
    exact restrictNormal_eq_of_algebraMap_eq
      (F := k) (K₁ := L) (K₂ := M) (K₃ := A)
      (fun x => DFunLike.congr_fun (IsScalarTower.algebraMap_eq L M A) x) σ
  have hsquare := congrArg (fun f => f (AlgEquiv.restrictNormalHom M σ))
    (residueGalHom_restrictNormal (k := k) (L := L) (M := M))
  simp only [MonoidHom.comp_apply] at hsquare
  exact hsquare.trans (congrArg (residueGalHom k L) hσ)

/-- Any residue-field embedding over the base residue field intertwines the residue actions
induced by one ambient automorphism on two nested finite local fields. -/
theorem residueGalHom_restrictNormal_ambient_embedding
    {k L M A : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Field A]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [Algebra k A] [Algebra L A] [Algebra M A]
    [IsScalarTower k L A] [IsScalarTower k M A] [IsScalarTower L M A]
    [IsLocalHom (algebraMap L M)]
    (e : 𝓀[L] →ₐ[𝓀[k]] 𝓀[M]) (σ : A ≃ₐ[k] A) (x : 𝓀[L]) :
    e (residueGalHom k L (AlgEquiv.restrictNormalHom L σ) x) =
      residueGalHom k M (AlgEquiv.restrictNormalHom M σ) (e x) := by
  letI : ValuativeExtension L M :=
    finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
  letI : IsScalarTower 𝓀[k] 𝓀[L] 𝓀[M] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
  exact finiteField_embedding_equivariant_of_restrict e
    (residueGalHom k M (AlgEquiv.restrictNormalHom M σ))
    (residueGalHom k L (AlgEquiv.restrictNormalHom L σ))
    (residueGalHom_restrictNormal_ambient
      (k := k) (L := L) (M := M) (A := A) σ) x

attribute [irreducible] canonicalResidueRestriction canonicalResidueFunctor
  canonicalResidueObject canonicalResidueIdentification canonicalResidueObjectEquiv
  canonicalResidueInnerComponent canonicalResidueComponent

end LocalFieldBasics
