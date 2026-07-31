import Otriangle.LFB.Extension.UnramifiedLayer
import Otriangle.LFB.GaloisAction.CanonicalUnramifiedFiniteAbelian
import Otriangle.LFB.GaloisAction.FieldNormOrder

/-!
# Valuation separation by finite unramified norm ranges

This module separates every element of nonzero order from a finite abelian norm range.  The
separating extension is the canonical unramified layer of degree one greater than the absolute
value of the element's order.
-/

open ValuativeRel
open scoped ValuativeRel IsMulCommutative

noncomputable section

namespace LocalFieldBasics

universe u

/-- Every element of nonzero order is excluded from the norm range of a finite abelian
unramified layer. -/
theorem exists_finiteAbelian_normRange_avoiding_of_ord_ne_zero
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (x : kˣ)
    (hx : Multiplicative.toAdd (ordHom k x) ≠ 0) :
    ∃ E : FiniteAbelianIntermediateField k (AlgebraicClosure k),
      x ∉ (fieldNormUnits (k := k) (L := E.1)).range := by
  let v : ℤ := Multiplicative.toAdd (ordHom k x)
  let d : CanonicalUnramifiedDegree :=
    { val := v.natAbs + 1
      ne_zero := Nat.succ_ne_zero _ }
  let E := canonicalUnramifiedFiniteAbelian (k := k) d
  refine ⟨E, ?_⟩
  change x ∉
    (fieldNormUnits (k := k)
      (L := ↥(canonicalUnramifiedLayer (k := k) d.val))).range
  intro hxnorm
  obtain ⟨y, hy⟩ := hxnorm
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let Q := canonicalUnramifiedLayer_package (k := k) d
  letI : ValuativeRel U := Q.valuativeRel
  letI : TopologicalSpace U := Q.topologicalSpace
  letI : IsNonarchimedeanLocalField U := Q.localField
  letI : FiniteDimensional k U := Q.finiteDimensional
  letI : IsGalois k U := Q.isGalois
  letI : ValuativeExtension k U := Q.valuativeExtension
  have hnorm := ordHom_fieldNormUnits (K := k) (E := U) y
  have hunram : Module.finrank 𝓀[k] 𝓀[U] = Module.finrank k U := Q.unramified
  rw [Ideal.inertiaDeg'_algebraMap] at hnorm
  change Multiplicative.toAdd (ordHom k (fieldNormUnits (k := k) (L := U) y)) =
    (Module.finrank 𝓀[k] 𝓀[U] : ℤ) * Multiplicative.toAdd (ordHom U y) at hnorm
  rw [hunram, Q.finrank_eq] at hnorm
  have hord : v = (d.val : ℤ) * Multiplicative.toAdd (ordHom U y) := by
    simpa only [v, hy] using hnorm
  have hvabs : v.natAbs = d.val * (Multiplicative.toAdd (ordHom U y)).natAbs := by
    rw [hord, Int.natAbs_mul]
    simp
  have hvpos : 0 < v.natAbs := Int.natAbs_pos.mpr hx
  have hprodpos :
      0 < d.val * (Multiplicative.toAdd (ordHom U y)).natAbs := by
    rw [← hvabs]
    exact hvpos
  have hwpos : 0 < (Multiplicative.toAdd (ordHom U y)).natAbs :=
    (CanonicallyOrderedAdd.mul_pos.mp hprodpos).2
  have hle := Nat.mul_le_mul_left d.val (show
    1 ≤ (Multiplicative.toAdd (ordHom U y)).natAbs by omega)
  simp only [mul_one] at hle
  dsimp [d] at hvabs hle
  omega

end LocalFieldBasics
