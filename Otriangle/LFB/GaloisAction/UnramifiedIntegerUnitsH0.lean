import Otriangle.LFB.GaloisAction.HigherUnitNormLimit
import Otriangle.LFB.Tate.Devissage

/-!
# Degree-zero Tate vanishing for integer units in an unramified extension

This module combines exact norm surjectivity on first higher units with residue-field norm
surjectivity.  The short exact sequence
`0 → U⁽¹⁾ → 𝒪_Lˣ → 𝓀_Lˣ → 0` then gives degree-zero Tate vanishing for
integer units.

## Main results

* `isZero_tateH0_galResidueUnits`: degree-zero Tate vanishing for residue units pulled back to
  `Gal(L/k)`.
* `isZero_tateH0_higherUnitOne_of_unramified`: degree-zero Tate vanishing for first higher units.
* `isZero_tate_integerUnits_zero_of_unramified`: degree-zero Tate vanishing for integer units.
-/

open CategoryTheory Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- For an unramified extension, the residue-unit representation pulled back to `Gal(L/k)` has
vanishing degree-zero Tate cohomology. -/
theorem isZero_tateH0_galResidueUnits
    (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galResidueUnitsRep k L) 0) := by
  let A : Rep ℤ (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) :=
    ResidueCohomology.residueUnitsRep (F := 𝓀[k]) (F' := 𝓀[L])
  let M : Rep ℤ (L ≃ₐ[k] L) := galResidueUnitsRep k L
  let e : tateCohomology M 0 ≅ tateCohomology A 0 :=
    tateIsoOfMulEquiv M A (residueGalEquiv k L h)
      (LinearEquiv.refl ℤ (Additive 𝓀[L]ˣ)) (by intro σ x; rfl) 0
  exact ResidueCohomology.isZero_tateH0_residueUnits.of_iso e

/-- For an unramified extension, the first higher-unit representation has vanishing degree-zero
Tate cohomology. -/
theorem isZero_tateH0_higherUnitOne_of_unramified
    (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (higherUnitRep k L 1) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (higherUnitRep k L 1) 0, y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (higherUnitRep k L 1))).1 inferInstance y
  rw [← hx]
  have hxinv : (↑x : higherUnitRep k L 1) ∈
      (higherUnitRep k L 1).ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  exact (Rep.TateLowDegree.tateH0π_eq_zero_iff (higherUnitRep k L 1) x).2
    (higherUnitOne_mem_norm_range_of_invariant h x hxinv)

/-- For an unramified extension, the integer-unit representation has vanishing degree-zero Tate
cohomology. -/
theorem isZero_tate_integerUnits_zero_of_unramified
    (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galIntegerUnits k L) 0) := by
  exact TateCohomology.isZero_middle_of_shortExact
    (integerUnitsResidueShortComplex_shortExact (k := k) (L := L)) 0
    (isZero_tateH0_higherUnitOne_of_unramified h)
    (isZero_tateH0_galResidueUnits h)

end LocalFieldBasics
