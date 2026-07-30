import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.Extension.FundamentalIdentity
import Otriangle.LFB.GaloisAction.GaloisLocalExtension

/-!
# The order of a field norm

This file computes the discrete order of a field norm in a finite Galois extension of
nonarchimedean local fields.  The norm multiplies order by the residue degree.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- In a finite Galois extension of nonarchimedean local fields, the order of a field norm is
the residue degree times the order of the original element. -/
theorem ordHom_fieldNormUnits
    {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    (x : Eˣ) :
    Multiplicative.toAdd
        (ordHom K (fieldNormUnits (k := K) (L := E) x)) =
      (Ideal.inertiaDeg' 𝓂[K] 𝓂[E] : ℤ) *
        Multiplicative.toAdd (ordHom E x) := by
  let e := Ideal.ramificationIdx' 𝓂[K] 𝓂[E]
  let f := Ideal.inertiaDeg' 𝓂[K] 𝓂[E]
  let n := Module.finrank K E
  have hnormUnits :
      Units.map (algebraMap K E).toMonoidHom
          (fieldNormUnits (k := K) (L := E) x) =
        ∏ σ : E ≃ₐ[K] E, σ • x := by
    apply Units.ext
    simpa [fieldNormUnits] using
      (Algebra.norm_eq_prod_automorphisms (K := K) (L := E) (x : E))
  have hcard : Fintype.card (E ≃ₐ[K] E) = n := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank K E]
  have hprod :
      Multiplicative.toAdd
          (ordHom E
            (Units.map (algebraMap K E).toMonoidHom
              (fieldNormUnits (k := K) (L := E) x))) =
        (n : ℤ) * Multiplicative.toAdd (ordHom E x) := by
    rw [hnormUnits, map_prod]
    simp_rw [ordHom_algEquiv_smul]
    rw [Finset.prod_const]
    rw [show Finset.univ.card = n by simpa using hcard]
    simp
  have hmap := ordHom_map_eq_ramificationIdx
    (K := K) (E := E) (fieldNormUnits (k := K) (L := E) x)
  have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext K E
  have hfpos : 0 < f := by
    dsimp [f]
    rw [Ideal.inertiaDeg'_algebraMap]
    exact Module.finrank_pos
  have hfund' : n = e * f := by
    simpa [n, e, f] using hfund
  have hepos : 0 < e := by
    by_cases he : e = 0
    · rw [he, zero_mul] at hfund'
      have hnpos : 0 < n := Module.finrank_pos
      omega
    · exact Nat.pos_of_ne_zero he
  change
    Multiplicative.toAdd
        (ordHom K (fieldNormUnits (k := K) (L := E) x)) =
      (f : ℤ) * Multiplicative.toAdd (ordHom E x)
  apply mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast hepos.ne')
  calc
    (e : ℤ) * Multiplicative.toAdd
        (ordHom K (fieldNormUnits (k := K) (L := E) x)) =
      Multiplicative.toAdd
        (ordHom E
          (Units.map (algebraMap K E).toMonoidHom
            (fieldNormUnits (k := K) (L := E) x))) := hmap.symm
    _ = (n : ℤ) * Multiplicative.toAdd (ordHom E x) := hprod
    _ = (e : ℤ) *
        ((f : ℤ) * Multiplicative.toAdd (ordHom E x)) := by
      rw [hfund']
      push_cast
      ring

end LocalFieldBasics
