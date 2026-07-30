import Otriangle.LFB.GaloisAction.FiniteArtin
import Otriangle.LFB.Extension.NormOpenness
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order

/-!
# Continuity of finite-layer local Artin homomorphisms

This module proves that the finite Artin homomorphism is continuous.  Its kernel is the open
field-norm subgroup, while the finite Galois target carries the discrete Krull topology; each
nonempty fiber is therefore an open left translate of the kernel.
-/

open scoped ValuativeRel

namespace LocalFieldBasics

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsAbelianGalois K E]

/-- The finite Artin homomorphism is continuous because its norm kernel is open and its finite
Galois target carries the discrete Krull topology. -/
theorem finiteArtinHom_continuous
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Continuous (finiteArtinHom (K := K) (E := E) p) := by
  let f : Kˣ →* (E ≃ₐ[K] E) := finiteArtinHom (K := K) (E := E) p
  change Continuous f
  have hker : f.ker = (fieldNormUnits (k := K) (L := E)).range := by
    dsimp only [f]
    exact finiteArtinHom_ker (K := K) (E := E) p
  have hopen : IsOpen (f.ker : Set Kˣ) := by
    rw [hker]
    exact fieldNorm_range_isOpen (k := K) (L := E) p
  rw [continuous_discrete_rng]
  intro sigma
  by_cases hsigma : ∃ x, f x = sigma
  · obtain ⟨x, hx⟩ := hsigma
    have hfiber : f ⁻¹' ({sigma} : Set (E ≃ₐ[K] E)) =
        (x * ·) '' (f.ker : Set Kˣ) := by
      ext z
      constructor
      · intro hz
        change f z = sigma at hz
        refine ⟨x⁻¹ * z, ?_, by simp⟩
        change f (x⁻¹ * z) = 1
        simp [hx, hz]
      · rintro ⟨w, hw, rfl⟩
        change f w = 1 at hw
        change f (x * w) = sigma
        rw [map_mul, hx, hw, mul_one]
    rw [hfiber]
    exact isOpenMap_mul_left x _ hopen
  · have hfiber : f ⁻¹' ({sigma} : Set (E ≃ₐ[K] E)) = ∅ := by
      ext x
      constructor
      · intro hx
        change f x = sigma at hx
        exact (hsigma ⟨x, hx⟩).elim
      · intro hx
        exact hx.elim
    rw [hfiber]
    exact isOpen_empty

/-! ## Continuity over an arbitrary integer coefficient ring

The construction above pins the base field to `Type 0`.  The companion below runs the same
argument over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K E : Type u} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsAbelianGalois K E]

/-- **The finite Artin homomorphism over an arbitrary integer coefficient ring is continuous**,
because its norm kernel is open and its finite Galois target carries the discrete Krull topology.
This is `finiteArtinHom_continuous` for a base field in any universe. -/
theorem finiteArtinHomOfCoeff_continuous
    (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
    [ValuativeExtension ℚ_[p] K] [ValuativeExtension ℚ_[p] E] :
    Continuous (finiteArtinHomOfCoeff R (K := K) (E := E) p) := by
  let f : Kˣ →* (E ≃ₐ[K] E) := finiteArtinHomOfCoeff R (K := K) (E := E) p
  change Continuous f
  have hker : f.ker = (fieldNormUnits (k := K) (L := E)).range := by
    dsimp only [f]
    exact finiteArtinHomOfCoeff_ker R (K := K) (E := E) p
  have hopen : IsOpen (f.ker : Set Kˣ) := by
    rw [hker]
    exact fieldNorm_range_isOpen (k := K) (L := E) p
  rw [continuous_discrete_rng]
  intro sigma
  by_cases hsigma : ∃ x, f x = sigma
  · obtain ⟨x, hx⟩ := hsigma
    have hfiber : f ⁻¹' ({sigma} : Set (E ≃ₐ[K] E)) =
        (x * ·) '' (f.ker : Set Kˣ) := by
      ext z
      constructor
      · intro hz
        change f z = sigma at hz
        refine ⟨x⁻¹ * z, ?_, by simp⟩
        change f (x⁻¹ * z) = 1
        simp [hx, hz]
      · rintro ⟨w, hw, rfl⟩
        change f w = 1 at hw
        change f (x * w) = sigma
        rw [map_mul, hx, hw, mul_one]
    rw [hfiber]
    exact isOpenMap_mul_left x _ hopen
  · have hfiber : f ⁻¹' ({sigma} : Set (E ≃ₐ[K] E)) = ∅ := by
      ext x
      constructor
      · intro hx
        change f x = sigma at hx
        exact (hsigma ⟨x, hx⟩).elim
      · intro hx
        exact hx.elim
    rw [hfiber]
    exact isOpen_empty

end OfCoeff

end LocalFieldBasics
