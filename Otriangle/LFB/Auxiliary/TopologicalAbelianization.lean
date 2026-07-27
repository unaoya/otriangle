import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization

/-!
# Topological abelianization bridges

This file supplies the canonical continuous quotient map from a topological group to its
topological abelianization.

## Main results

* `LocalFieldBasics.topologicalAbelianizationMk`: the continuous homomorphism from a topological
  group to the quotient by the closure of its commutator subgroup.
* `LocalFieldBasics.topologicalAbelianizationLift`: the canonical continuous lift of a continuous
  homomorphism to a Hausdorff commutative topological group through the topological abelianization.
* `LocalFieldBasics.isMulCommutative_of_forall_finite_quotient`: commutativity of an infinite
  Galois group detected on all finite Galois intermediate layers.
-/

noncomputable section

namespace LocalFieldBasics

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical continuous quotient homomorphism from a topological group `G` to its
topological abelianization. -/
noncomputable def topologicalAbelianizationMk :
    ContinuousMonoidHom G (TopologicalAbelianization G) where
  toMonoidHom := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- The continuous universal property of the topological abelianization: a continuous homomorphism
to a Hausdorff commutative topological group has a canonical continuous lift through the quotient. -/
noncomputable def topologicalAbelianizationLift (f : ContinuousMonoidHom G A) :
    { lift : ContinuousMonoidHom (TopologicalAbelianization G) A //
      lift.comp topologicalAbelianizationMk = f } := by
  have hkerClosed : IsClosed (f.toMonoidHom.ker : Set G) := by
    change IsClosed (f ⁻¹' {1})
    exact isClosed_singleton.preimage f.continuous
  have hcommutator : commutator G ≤ f.toMonoidHom.ker :=
    Abelianization.commutator_subset_ker f.toMonoidHom
  have hclosure : (commutator G).topologicalClosure ≤ f.toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _ hcommutator hkerClosed
  let liftMonoidHom : TopologicalAbelianization G →* A :=
    QuotientGroup.lift _ f.toMonoidHom hclosure
  let lift : ContinuousMonoidHom (TopologicalAbelianization G) A :=
    { toMonoidHom := liftMonoidHom
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 <| by
        exact f.continuous.congr fun g =>
          (QuotientGroup.lift_mk' _ hclosure g).symm }
  refine ⟨lift, ?_⟩
  ext g
  exact QuotientGroup.lift_mk' _ hclosure g

/-- If every finite Galois intermediate layer has commutative automorphism group, then the full
Galois group is commutative.  The proof transports multiplication through the standard profinite
inverse-limit comparison and checks commutativity at every coordinate.

Proved by combining:
- `InfiniteGalois.continuousMulEquivToLimit`: the Galois group as the inverse limit of its finite
  Galois quotients.
- coordinatewise multiplication in the profinite inverse limit.
- the assumed `IsMulCommutative` instance at each finite layer. -/
theorem isMulCommutative_of_forall_finite_quotient
    {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    (h : ∀ K : FiniteGaloisIntermediateField F E,
      IsMulCommutative (K ≃ₐ[F] K)) :
    IsMulCommutative (E ≃ₐ[F] E) := by
  apply IsMulCommutative.of_comm
  intro σ τ
  apply (InfiniteGalois.continuousMulEquivToLimit F E).injective
  apply Subtype.ext
  funext K
  rw [map_mul, map_mul]
  change
    ((InfiniteGalois.continuousMulEquivToLimit F E σ).1 K) *
        ((InfiniteGalois.continuousMulEquivToLimit F E τ).1 K) =
      ((InfiniteGalois.continuousMulEquivToLimit F E τ).1 K) *
        ((InfiniteGalois.continuousMulEquivToLimit F E σ).1 K)
  exact (h K.unop).is_comm.comm _ _



/-- Evaluation of the canonical continuous lift on quotient representatives.  Stated in the
abstract topological-group context so that downstream uses over concrete Galois groups apply
this lemma instead of re-unfolding the lift construction. -/
theorem topologicalAbelianizationLift_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] (f : ContinuousMonoidHom G A) (g : G) :
    (topologicalAbelianizationLift f).1 (topologicalAbelianizationMk g) = f g :=
  DFunLike.congr_fun (topologicalAbelianizationLift f).2 g

/-- Two continuous homomorphisms out of the topological abelianization agree once their
compositions with the canonical quotient map agree. -/
theorem topologicalAbelianization_lift_unique {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : Type*} [CommGroup A] [TopologicalSpace A]
    (f g : ContinuousMonoidHom (TopologicalAbelianization G) A)
    (h : f.comp topologicalAbelianizationMk = g.comp topologicalAbelianizationMk) :
    f = g := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact DFunLike.congr_fun h y

/-- Conjugation is invisible in the topological abelianization. -/
theorem topologicalAbelianizationMk_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g x : G) :
    topologicalAbelianizationMk (G := G) (g * x * g⁻¹) =
      topologicalAbelianizationMk (G := G) x := by
  have hcomm : g * x * g⁻¹ * x⁻¹ ∈ (commutator G).topologicalClosure :=
    (commutator G).le_topologicalClosure
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))
  have h1 : topologicalAbelianizationMk (G := G) (g * x * g⁻¹ * x⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm
  calc topologicalAbelianizationMk (G := G) (g * x * g⁻¹)
      = topologicalAbelianizationMk (G := G) ((g * x * g⁻¹ * x⁻¹) * x) := by
        congr 1; group
    _ = topologicalAbelianizationMk (G := G) x := by
        rw [map_mul, h1, one_mul]

/-- The topological abelianization of a topological group is Hausdorff: the closure of the
commutator subgroup is closed, and quotients of topological groups by closed normal subgroups
are Hausdorff. -/
instance topologicalAbelianization_t2Space {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : T2Space (TopologicalAbelianization G) := by
  haveI : IsClosed ((commutator G).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  infer_instance

end LocalFieldBasics
