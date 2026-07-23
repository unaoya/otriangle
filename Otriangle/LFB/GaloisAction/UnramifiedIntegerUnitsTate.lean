import Otriangle.LFB.GaloisAction.UnramifiedIntegerUnitsH0
import Otriangle.LFB.GaloisAction.UnramifiedIntegerUnitsH1

/-!
# Tate acyclicity of integer units in an unramified extension

For an unramified finite Galois extension of nonarchimedean local fields, degree-zero and
degree-one Tate cohomology of the integer-unit representation vanish.  The Galois group is cyclic,
so integral two-periodicity propagates these two consecutive vanishings to every integral degree.

## Main results

* `isZero_tate_integerUnits_of_unramified`: integer units have zero Tate cohomology in every
  integral degree for an unramified extension.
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

/-- For an unramified finite Galois extension, the integer-unit representation has vanishing Tate
cohomology in every integral degree.

The Galois group is cyclic.  Its integral Tate cohomology is therefore two-periodic, and the
degree-zero and degree-one vanishing theorems supply representatives for the two parity classes. -/
theorem isZero_tate_integerUnits_of_unramified
    (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    IsZero (tateCohomology (galIntegerUnits k L) n) := by
  letI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  exact Rep.TateLowDegree.isZero_tate_of_two_periodic
    (galIntegerUnits k L) g hg 0 n
    (isZero_tate_integerUnits_zero_of_unramified h)
    (by simpa using isZero_tate_integerUnits_one_of_unramified h)

end LocalFieldBasics
