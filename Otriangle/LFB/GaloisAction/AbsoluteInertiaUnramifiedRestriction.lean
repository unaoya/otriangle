import Otriangle.LFB.GaloisAction.AbsoluteResidueKernel

/-!
# Absolute inertia on canonical unramified layers

This file proves that an absolute Galois element with trivial residue action restricts trivially
to every canonical unramified layer.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- An absolute Galois element with trivial residue action restricts trivially to every canonical
unramified layer. -/
theorem canonicalUnramifiedRestriction_eq_one_of_absoluteResidue_eq_one
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (d : CanonicalUnramifiedDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : absoluteResidueGalHom (k := k) σ = 1) :
    (AlgEquiv.restrictNormalHom
      ↥(canonicalUnramifiedLayer (k := k) d.val)) σ = 1 := by
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let Q := canonicalUnramifiedLayer_package (k := k) d
  let hdeg : Module.finrank 𝓀[k] 𝓀[U] = d.val :=
    Q.unramified.trans Q.finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let transport : Multiplicative (ZMod (Module.finrank 𝓀[k] 𝓀[U])) ≃*
      Multiplicative (ZMod d.val) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hdeg).toAddEquiv
  let coord :
      (↥(canonicalUnramifiedLayer (k := k) d.val) ≃ₐ[k]
          ↥(canonicalUnramifiedLayer (k := k) d.val)) ≃*
        Multiplicative (ZMod d.val) := by
    exact (residueGalEquiv k U Q.unramified).trans
      ((finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])).trans transport)
  have hcoord :
      residueExponentMap (k := k) ⟨d.val, d.ne_zero⟩ σ =
        coord ((AlgEquiv.restrictNormalHom
          ↥(canonicalUnramifiedLayer (k := k) d.val)) σ) := by
    rfl
  apply coord.injective
  apply Multiplicative.toAdd.injective
  rw [← hcoord, map_one]
  exact residueExponentMap_eq_zero_of_mem_inertia p ⟨d.val, d.ne_zero⟩ σ
    (mem_toGal_range_of_absoluteResidueGalHom_eq_one p σ hσ)

end LocalFieldBasics
