import Otriangle.LFB.GaloisAction.NormIntersection
import Otriangle.LFB.GaloisAction.LocalArtinValuationNormSeparation

/-!
# Valuation of universal finite abelian norms

This module proves that an element lying in every finite abelian norm range has order zero.  A
canonical finite unramified layer separates any element whose order is nonzero.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- An element in every finite abelian norm range has order zero. -/
theorem toAdd_ordHom_eq_zero_of_mem_finiteAbelianNormIntersection
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (x : kˣ) (hx : x ∈ finiteAbelianNormIntersection k) :
    Multiplicative.toAdd (ordHom k x) = 0 := by
  by_contra hne
  obtain ⟨E, hxE⟩ :=
    exists_finiteAbelian_normRange_avoiding_of_ord_ne_zero x hne
  exact hxE ((mem_finiteAbelianNormIntersection_iff k x).1 hx E)

end LocalFieldBasics
