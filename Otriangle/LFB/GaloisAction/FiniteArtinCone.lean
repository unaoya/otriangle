import Otriangle.LFB.Extension.FiniteExtensionLocalPackage
import Otriangle.LFB.GaloisAction.FiniteArtinNaturality
import Otriangle.LFB.GaloisAction.FiniteArtinContinuity

/-!
# The compatible cone of finite Artin homomorphisms

Every finite abelian intermediate layer of the algebraic closure receives the canonical spectral
local-field package.  This module uses those packages to assemble the finite Artin homomorphisms,
their continuity, and their compatibility under Galois restriction into one cone datum.
-/

open CategoryTheory Opposite
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- The compatible finite Artin components over all finite abelian intermediate fields. -/
structure FiniteArtinConeData (k : Type u) [Field k] [TopologicalSpace k] where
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

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The finite Artin homomorphism at a finite abelian intermediate layer, equipped with the
canonical spectral local-field package. -/
noncomputable def finiteLayerArtinHom
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    kˣ →* (E.1 ≃ₐ[k] E.1) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  exact finiteArtinHom (K := k) (E := E.1) p

/-- The finite-layer Artin component is continuous. -/
theorem finiteLayerArtinHom_continuous
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Continuous (finiteLayerArtinHom (k := k) p E) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  change Continuous (finiteArtinHom (K := k) (E := E.1) p)
  exact finiteArtinHom_continuous (K := k) (E := E.1) p

/-- Finite-layer Artin components commute with restriction. -/
theorem finiteLayerArtinHom_compatible
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
    (h : E ≤ M) (x : kˣ) :
    ((finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k)).map
      (homOfLE h).op) (finiteLayerArtinHom (k := k) p M x) =
      finiteLayerArtinHom (k := k) p E x := by
  let PE := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := PE.valuativeRelE
  letI : TopologicalSpace E.1 := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := PE.localFieldE
  letI : ValuativeExtension k E.1 := PE.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  let PM := finiteExtensionLocalPackage k M.1
  letI : ValuativeRel M.1 := PM.valuativeRelE
  letI : TopologicalSpace M.1 := PM.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := PM.localFieldE
  letI : ValuativeExtension k M.1 := PM.valuativeExtensionKE
  letI : IsAbelianGalois k M.1 := M.2
  letI : IsScalarTower ℚ_[p] k M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] k M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := M.1)
  letI : Algebra E.1 M.1 :=
    RingHom.toAlgebra (Subsemiring.inclusion h)
  letI : IsScalarTower k E.1 M.1 :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : FiniteDimensional E.1 M.1 :=
    Module.Finite.right k E.1 M.1
  change AlgEquiv.restrictNormalHom E.1
      (finiteArtinHom (K := k) (E := M.1) p x) =
    finiteArtinHom (K := k) (E := E.1) p x
  exact DFunLike.congr_fun
    (finiteArtin_norm_restrict (K := k) (E := E.1) (M := M.1) p) x

/-- The compatible cone of finite Artin homomorphisms over all finite abelian layers. -/
noncomputable def finiteArtinCone
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    FiniteArtinConeData k where
  hom := finiteLayerArtinHom (k := k) p
  continuous := finiteLayerArtinHom_continuous (k := k) p
  compatible := finiteLayerArtinHom_compatible (k := k) p

/-! ## The finite Artin cone over an arbitrary integer coefficient ring

The cone above pins the base field to `Type 0`.  The companions below assemble the same cone
over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The finite Artin homomorphism at a finite abelian intermediate layer over an arbitrary
integer coefficient ring.  This is `finiteLayerArtinHom` for a base field in any universe. -/
noncomputable def finiteLayerArtinHomOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    kˣ →* (E.1 ≃ₐ[k] E.1) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  exact finiteArtinHomOfCoeff R (K := k) (E := E.1) p

/-- The finite-layer Artin component over an arbitrary integer coefficient ring is continuous. -/
theorem finiteLayerArtinHomOfCoeff_continuous
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Continuous (finiteLayerArtinHomOfCoeff R (k := k) p E) := by
  let P := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := P.valuativeRelE
  letI : TopologicalSpace E.1 := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := P.localFieldE
  letI : ValuativeExtension k E.1 := P.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  change Continuous (finiteArtinHomOfCoeff R (K := k) (E := E.1) p)
  exact finiteArtinHomOfCoeff_continuous R (K := k) (E := E.1) p

/-- Finite-layer Artin components over an arbitrary integer coefficient ring commute with
restriction. -/
theorem finiteLayerArtinHomOfCoeff_compatible
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
    (h : E ≤ M) (x : kˣ) :
    ((finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k)).map
      (homOfLE h).op) (finiteLayerArtinHomOfCoeff R (k := k) p M x) =
      finiteLayerArtinHomOfCoeff R (k := k) p E x := by
  let PE := finiteExtensionLocalPackage k E.1
  letI : ValuativeRel E.1 := PE.valuativeRelE
  letI : TopologicalSpace E.1 := PE.topologicalSpaceE
  letI : IsNonarchimedeanLocalField E.1 := PE.localFieldE
  letI : ValuativeExtension k E.1 := PE.valuativeExtensionKE
  letI : IsAbelianGalois k E.1 := E.2
  letI : IsScalarTower ℚ_[p] k E.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] E.1 :=
    FiniteDimensional.trans ℚ_[p] k E.1
  letI : ValuativeExtension ℚ_[p] E.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := E.1)
  let PM := finiteExtensionLocalPackage k M.1
  letI : ValuativeRel M.1 := PM.valuativeRelE
  letI : TopologicalSpace M.1 := PM.topologicalSpaceE
  letI : IsNonarchimedeanLocalField M.1 := PM.localFieldE
  letI : ValuativeExtension k M.1 := PM.valuativeExtensionKE
  letI : IsAbelianGalois k M.1 := M.2
  letI : IsScalarTower ℚ_[p] k M.1 := by infer_instance
  letI : FiniteDimensional ℚ_[p] M.1 :=
    FiniteDimensional.trans ℚ_[p] k M.1
  letI : ValuativeExtension ℚ_[p] M.1 :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := k) (E := M.1)
  letI : Algebra E.1 M.1 :=
    RingHom.toAlgebra (Subsemiring.inclusion h)
  letI : IsScalarTower k E.1 M.1 :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : FiniteDimensional E.1 M.1 :=
    Module.Finite.right k E.1 M.1
  change AlgEquiv.restrictNormalHom E.1
      (finiteArtinHomOfCoeff R (K := k) (E := M.1) p x) =
    finiteArtinHomOfCoeff R (K := k) (E := E.1) p x
  exact DFunLike.congr_fun
    (finiteArtinOfCoeff_norm_restrict R (K := k) (E := E.1) (M := M.1) p) x

/-- **The compatible cone of finite Artin homomorphisms over an arbitrary integer coefficient
ring.**  This is `finiteArtinCone` for a base field in any universe. -/
noncomputable def finiteArtinConeOfCoeff
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    FiniteArtinConeData k where
  hom := finiteLayerArtinHomOfCoeff R (k := k) p
  continuous := finiteLayerArtinHomOfCoeff_continuous R (k := k) p
  compatible := finiteLayerArtinHomOfCoeff_compatible R (k := k) p

end OfCoeff

end LocalFieldBasics
