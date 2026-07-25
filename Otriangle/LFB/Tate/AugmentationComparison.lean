import Otriangle.LFB.Tate.VerlagerungKey

/-!
# Comparison of augmentation dimension-shift frames

This file identifies the explicit augmentation ideal used by the Verlagerung calculation with
the categorical kernel used by the class-module construction.  The comparison is canonical from
the universal property of the two kernels, extends to an isomorphism of augmentation short
complexes, and is compatible with the degree-minus-two connecting morphisms before and after
restriction to a subgroup.

The file is stated over an arbitrary commutative coefficient ring in an arbitrary universe;
instantiating `R := ℤ` at `Type 0` recovers the former integral statements.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

universe u

section AmbientComparison

variable {R : Type u} [CommRing R] (G : Type u) [Group G]

/-- The canonical identification of the explicit and categorical integral augmentation ideals. -/
noncomputable def augmentationIdealComparisonIso :
    augmentationIdealRep R G ≅ groupRingAugmentationIdeal G := by
  let e := IsLimit.conePointUniqueUpToIso
    (augmentationShortComplex_shortExact R G).fIsKernel
    (groupRingAugmentationShortExact G).fIsKernel
  exact e

/-- The canonical augmentation-ideal comparison commutes with the two kernel inclusions. -/
theorem augmentationIdealComparisonIso_hom_comp :
    (augmentationIdealComparisonIso G).hom ≫
        (groupRingAugmentationShortComplex G).f =
      (augmentationShortComplex R G).f := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (augmentationShortComplex_shortExact R G).fIsKernel
    (groupRingAugmentationShortExact G).fIsKernel
    WalkingParallelPair.zero
  change (augmentationIdealComparisonIso G).hom ≫
      (groupRingAugmentationShortComplex G).f =
    (augmentationShortComplex R G).f at h
  exact h

/-- The comparison sends the explicit basic cycle to the categorical augmentation difference
after applying the categorical kernel inclusion. -/
theorem augmentationIdealComparisonIso_hom_augmentationCycle (g : G) :
    (groupRingAugmentationShortComplex G).f.hom
        ((augmentationIdealComparisonIso G).hom.hom (augmentationCycle R g)) =
      MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1 := by
  have h := congrArg
    (fun f : augmentationIdealRep R G ⟶ Rep.leftRegular R G =>
      f.hom (augmentationCycle R g))
    (augmentationIdealComparisonIso_hom_comp G)
  exact h

/-- The canonical isomorphism between the explicit and categorical augmentation short
complexes. -/
noncomputable def augmentationShortComplexComparisonIso :
    augmentationShortComplex R G ≅ groupRingAugmentationShortComplex G :=
  ShortComplex.isoMk
    (augmentationIdealComparisonIso G)
    (Iso.refl (Rep.leftRegular R G))
    (Iso.refl (Rep.trivial R G R))
    (augmentationIdealComparisonIso_hom_comp G)
    (by
      change 𝟙 (Rep.leftRegular R G) ≫ augmentationHom R G =
        augmentationHom R G ≫ 𝟙 (Rep.trivial R G R)
      simp only [Category.id_comp, Category.comp_id])

variable [Fintype G]

/-- The degree-minus-two connecting morphism for the explicit augmentation sequence agrees
with the categorical one after applying the canonical ideal comparison. -/
theorem augmentation_delta_comparison :
    TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2) ≫
        (tateCohomologyFunctor (-1)).map (augmentationIdealComparisonIso G).hom =
      TateCohomology.δ (groupRingAugmentationShortExact G) (-2) := by
  have h := TateCohomology.δ_naturality
    (augmentationShortComplex_shortExact R G)
    (groupRingAugmentationShortExact G)
    (augmentationShortComplexComparisonIso G).hom (-2)
  change TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2) ≫
      (tateCohomologyFunctor (-1)).map (augmentationIdealComparisonIso G).hom =
    (tateCohomologyFunctor (-2)).map (𝟙 _) ≫
      TateCohomology.δ (groupRingAugmentationShortExact G) (-2) at h
  simpa using h

/-- On degree-minus-one Tate classes, the explicit basic augmentation cycle maps to the
class-module augmentation generator. -/
theorem augmentationIdealComparisonIso_map_augmentationCycle (g : G) :
    ((tateCohomologyFunctor (-1)).map (augmentationIdealComparisonIso G).hom)
        (Rep.TateLowDegree.tateHm1π (augmentationIdealRep R G)
          ⟨augmentationCycle R g, augmentationCycle_norm g⟩) =
      augmentationHm1Generator g := by
  rw [← augmentation_delta_raw_generator_v3 g]
  rw [← augmentation_delta_raw_generator g]
  change (TateCohomology.δ
      (augmentationShortComplex_shortExact R G) (-2) ≫
      (tateCohomologyFunctor (-1)).map (augmentationIdealComparisonIso G).hom) _ = _
  rw [augmentation_delta_comparison G]
  rfl

end AmbientComparison

section RestrictedComparison

variable {R : Type u} [CommRing R] (G : Type u) [Group G]
variable (H : Subgroup G)

/-- The canonical augmentation-ideal comparison restricted from `G` to `H`. -/
noncomputable def resAugmentationIdealComparisonIso :
    Rep.res H.subtype (augmentationIdealRep R G) ≅
      Rep.res H.subtype (groupRingAugmentationIdeal G) :=
  (Rep.resFunctor H.subtype).mapIso (augmentationIdealComparisonIso G)

/-- The canonical augmentation short-complex comparison after restriction from `G` to `H`. -/
noncomputable def resAugmentationShortComplexComparisonIso :
    (augmentationShortComplex R G).map (Rep.resFunctor H.subtype) ≅
      (groupRingAugmentationShortComplex G).map (Rep.resFunctor H.subtype) :=
  ShortComplex.isoMk
    (resAugmentationIdealComparisonIso G H)
    (Iso.refl (Rep.res H.subtype (Rep.leftRegular R G)))
    (Iso.refl (Rep.res H.subtype (Rep.trivial R G R)))
    (by
      change (Rep.resFunctor H.subtype).map
            (augmentationIdealComparisonIso G).hom ≫
          (Rep.resFunctor H.subtype).map
            (groupRingAugmentationShortComplex G).f =
        (Rep.resFunctor H.subtype).map (augmentationShortComplex R G).f ≫ 𝟙 _
      rw [← (Rep.resFunctor H.subtype).map_comp]
      rw [augmentationIdealComparisonIso_hom_comp G]
      rfl)
    (by
      change 𝟙 (Rep.res H.subtype (Rep.leftRegular R G)) ≫
          (Rep.resFunctor H.subtype).map (augmentationHom R G) =
        (Rep.resFunctor H.subtype).map (augmentationHom R G) ≫
          𝟙 (Rep.res H.subtype (Rep.trivial R G R))
      simp only [Category.id_comp, Category.comp_id])

variable [Fintype H]

/-- After restriction to `H`, the degree-minus-two connecting morphisms agree under the
restricted canonical augmentation-ideal comparison. -/
theorem res_augmentation_delta_comparison :
    TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2) ≫
        (tateCohomologyFunctor (-1)).map
          ((Rep.resFunctor H.subtype).map (augmentationIdealComparisonIso G).hom) =
      TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact G)) (-2) := by
  have h := TateCohomology.δ_naturality
    (resAugmentationShortComplex_shortExact (H := H) (R := R))
    ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact G))
    (resAugmentationShortComplexComparisonIso G H).hom (-2)
  change TateCohomology.δ
      (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2) ≫
      (tateCohomologyFunctor (-1)).map
        ((Rep.resFunctor H.subtype).map (augmentationIdealComparisonIso G).hom) =
    (tateCohomologyFunctor (-2)).map (𝟙 _) ≫
      TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact G)) (-2) at h
  simpa using h

end RestrictedComparison

section RestrictedGeneratorComparison

variable {R : Type u} [CommRing R] (G : Type u) [Group G]
variable (H : Subgroup G) [Fintype H]

/-- After restriction to `H`, the canonical augmentation-ideal comparison sends the explicit
basic cycle at `k` to the categorical augmentation generator. -/
theorem resAugmentationIdealComparisonIso_map_augmentationCycle (k : H) :
    ((tateCohomologyFunctor (-1)).map
      ((Rep.resFunctor H.subtype).map (augmentationIdealComparisonIso G).hom))
        (Rep.TateLowDegree.tateHm1π
          (Rep.res H.subtype (augmentationIdealRep R G))
            ⟨augmentationCycle R (k : G), augmentationCycle_res_norm H k⟩) =
      restrictedAugmentationHm1Generator H k := by
  rw [← res_augmentation_delta_raw_generator H k]
  change (TateCohomology.δ
      (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2) ≫
      (tateCohomologyFunctor (-1)).map
        ((Rep.resFunctor H.subtype).map (augmentationIdealComparisonIso G).hom)) _ = _
  rw [res_augmentation_delta_comparison G H]
  rfl

end RestrictedGeneratorComparison

end LocalFieldBasics
