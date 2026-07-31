import Otriangle.LCFTImpl.ClosureTransport
import Otriangle.LFB.Capstones

/-!
# Norm naturality of the transported Artin maps

For a finite extension `E : FiniteExtension K L` of pointed mixed-characteristic local fields,
this file proves the third local-reciprocity condition for the transported Artin maps of
`Otriangle.LCFTImpl.ClosureTransport`: reciprocity intertwines the norm `Lˣ → Kˣ` with the
canonical map `Gal_L^ab → Gal_K^ab`.

The proof transports the `LocalFieldBasics` capstone `artin_norm_compat_ofEquiv` — stated for
two local fields over a common `ℚ_[p]` and Mathlib algebraic closures — to the pointed
presentation.  Two comparisons are required:

* the residue characteristics of `K` and `L` agree (`FiniteExtension.residueChar_eq`), so the
  `ℚ_[L.residueChar]`-structure of `L` can be re-read at the prime `K.residueChar` through
  `padicCongr`; the helpers `padicCongr_finiteDimensional`, `padicCongr_valuativeExtension` and
  `localArtinMap_padicCongr` perform this transport by substituting the equality of primes;
* the canonical abelianized Galois map of the extension corresponds under the closure
  comparisons `abelianizedGaloisGroupEquiv` to the `LocalFieldBasics` abelianized restriction
  along any comparison `ι` of the Mathlib algebraic closures
  (`abelianizedGaloisMap_comp_abelianizedGaloisGroupEquiv`); this is proved by exhibiting the
  `ι`-conjugated restriction as an `IsGaloisMapRepresentative` of the extension.

## Main results

* `Anabelian.LCFT.abelianizedGaloisMap_comp_abelianizedGaloisGroupEquiv`: the comparison of the
  canonical abelianized Galois map with the `LocalFieldBasics` abelianized restriction.
* `Anabelian.LCFT.artinMap_norm_naturality`: `(artinMap K).comp E.norm =
  E.abelianizedGaloisMap.comp (artinMap L)`, in the exact shape of the `norm_naturality` field
  of `LocalReciprocityFamily`.

## Universe note

As in `Otriangle.LCFTImpl.ClosureTransport`, everything is stated for
`PointedMixedCharLocalField.{u}` at an arbitrary universe `u`; the vendored capstone is used
through its `…OfCoeff` companion at the integer coefficient ring `ULift.{u} ℤ`.
-/

noncomputable section

open ValuativeRel

namespace Anabelian
namespace LCFT

open OTriangle

universe u

/-! ### Prime transport

`artinMap K` is defined at the prime `K.residueChar` while `artinMap L` lives at
`L.residueChar`.  The two primes agree along a finite extension, and the following helpers
transport the `ℚ_[p]`-instances and the `LocalFieldBasics` local Artin map through
`padicCongr` of that equality.  All three are proved by substituting the equality of primes,
after which `padicCongr rfl` reduces to the identity and the two algebra structures agree by
`Algebra.algebra_ext`. -/

/-- Finite-dimensionality transports through `padicCongr` of an equality of primes. -/
private theorem padicCongr_finiteDimensional {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p = q) {k : Type u} [Field k]
    [Aq : Algebra ℚ_[q] k] [FDq : FiniteDimensional ℚ_[q] k]
    (Ap : Algebra ℚ_[p] k)
    (hA : Ap = ((algebraMap ℚ_[q] k).comp (padicCongr h)).toAlgebra) :
    letI := Ap
    FiniteDimensional ℚ_[p] k := by
  subst h
  obtain rfl : Ap = Aq := hA.trans (Algebra.algebra_ext _ _ fun r => rfl)
  exact FDq

/-- The valuative-extension property transports through `padicCongr` of an equality of
primes. -/
private theorem padicCongr_valuativeExtension {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p = q) {k : Type u} [Field k] [ValuativeRel k]
    [Aq : Algebra ℚ_[q] k] [VEq : ValuativeExtension ℚ_[q] k]
    (Ap : Algebra ℚ_[p] k)
    (hA : Ap = ((algebraMap ℚ_[q] k).comp (padicCongr h)).toAlgebra) :
    letI := Ap
    ValuativeExtension ℚ_[p] k := by
  subst h
  obtain rfl : Ap = Aq := hA.trans (Algebra.algebra_ext _ _ fun r => rfl)
  exact VEq

/-- The `LocalFieldBasics` local Artin map is unchanged by transporting the prime through
`padicCongr`. -/
private theorem localArtinMapOfCoeff_padicCongr
    (R : Type u) [CommRing R] [LocalFieldBasics.IsIntegerCoeffRing R]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p = q) {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Aq : Algebra ℚ_[q] k] [FiniteDimensional ℚ_[q] k] [ValuativeExtension ℚ_[q] k]
    [Ap : Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
    (hA : Ap = ((algebraMap ℚ_[q] k).comp (padicCongr h)).toAlgebra)
    (x : kˣ) :
    LocalFieldBasics.localArtinMapOfCoeff R (k := k) p x =
      LocalFieldBasics.localArtinMapOfCoeff R (k := k) q x := by
  subst h
  obtain rfl : Ap = Aq := hA.trans (Algebra.algebra_ext _ _ fun r => rfl)
  rfl

/-! ### The comparison of abelianized restriction maps -/

variable {K L : PointedMixedCharLocalField.{u}}

/-- **Comparison of the canonical abelianized Galois map with `LocalFieldBasics`
restriction.**  Under the closure comparisons `abelianizedGaloisGroupEquiv`, the canonical
abelianized Galois map of a finite extension agrees with the `LocalFieldBasics` abelianized
restriction along any comparison `ι` of the Mathlib algebraic closures.  The proof exhibits
the `ι`-conjugated restriction, transported through `closureEquiv` on both sides, as a
full-group representative of the extension in the sense of `IsGaloisMapRepresentative`. -/
theorem abelianizedGaloisMap_comp_abelianizedGaloisGroupEquiv (E : FiniteExtension K L) :
    letI : Algebra K L := E.algebra
    ∀ (ι : AlgebraicClosure L.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier)
      (t : TopologicalAbelianization
        (AlgebraicClosure L.carrier ≃ₐ[L.carrier] AlgebraicClosure L.carrier)),
      E.abelianizedGaloisMap (abelianizedGaloisGroupEquiv L t) =
        abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv
            (k := K.carrier) (L := L.carrier) ι t) := by
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  letI : Algebra K L.algebraicClosure :=
    ((algebraMap L L.algebraicClosure).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L L.algebraicClosure := IsScalarTower.of_algebraMap_eq' rfl
  intro ι t
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective _ t
  -- The comparison of the two chosen algebraic closures of `L`, over `K`.
  let e : L.algebraicClosure ≃ₐ[K.carrier] K.algebraicClosure :=
    (((closureEquiv L).restrictScalars K.carrier).symm.trans ι).trans (closureEquiv K)
  -- The `ι`-conjugated restriction, read in the pointed presentation.
  let r : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K :=
    ((galoisGroupEquiv K).toMonoidHom.comp
      (LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
        (k := K.carrier) (L := L.carrier) ι)).comp
      (galoisGroupEquiv L).symm.toMonoidHom
  have hr : E.IsGaloisMapRepresentative r := by
    refine ⟨e, fun τ => ?_⟩
    ext x
    rfl
  have hcomp : r (galoisGroupEquiv L σ) =
      galoisGroupEquiv K
        (LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
          (k := K.carrier) (L := L.carrier) ι σ) := by
    change galoisGroupEquiv K
        (LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
          (k := K.carrier) (L := L.carrier) ι
          ((galoisGroupEquiv L).symm (galoisGroupEquiv L σ))) = _
    rw [MulEquiv.symm_apply_apply]
  calc
    E.abelianizedGaloisMap
        (abelianizedGaloisGroupEquiv L (QuotientGroup.mk' _ σ))
      = E.abelianizedGaloisMap (abelianizationMk L (galoisGroupEquiv L σ)) := rfl
    _ = abelianizationMk K (r (galoisGroupEquiv L σ)) :=
        E.abelianizedGaloisMap_mk_of_representative hr _
    _ = abelianizationMk K
          (galoisGroupEquiv K
            (LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
              (k := K.carrier) (L := L.carrier) ι σ)) := by rw [hcomp]
    _ = abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.topologicalAbelianizationMk
            (LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
              (k := K.carrier) (L := L.carrier) ι σ)) := rfl
    _ = abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv
            (k := K.carrier) (L := L.carrier) ι
            (LocalFieldBasics.topologicalAbelianizationMk σ)) := by
        rw [LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv_mk]
    _ = abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv
            (k := K.carrier) (L := L.carrier) ι (QuotientGroup.mk' _ σ)) := rfl

/-! ### Norm naturality -/

/-- Norm naturality of the transported local Artin maps at a single common prime `q`, with
arbitrary compatible `ℚ_[q]`-structures on both fields.  This is the `LocalFieldBasics`
capstone `artin_norm_compat_ofEquiv` combined with the comparison
`abelianizedGaloisMap_comp_abelianizedGaloisGroupEquiv`. -/
private theorem artinMap_norm_naturality_aux (E : FiniteExtension K L)
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] K.carrier] [FiniteDimensional ℚ_[q] K.carrier]
    [ValuativeExtension ℚ_[q] K.carrier]
    [Algebra ℚ_[q] L.carrier] [FiniteDimensional ℚ_[q] L.carrier]
    [ValuativeExtension ℚ_[q] L.carrier] :
    letI : Algebra K L := E.algebra
    haveI : FiniteDimensional K L := E.finiteDimensional
    haveI : ValuativeExtension K L := E.valuativeExtension
    ∀ [IsScalarTower ℚ_[q] K.carrier L.carrier] (x : Lˣ),
      abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) q
            (LocalFieldBasics.fieldNormUnits (k := K.carrier) (L := L.carrier) x)) =
        E.abelianizedGaloisMap
          (abelianizedGaloisGroupEquiv L
            (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) q x)) := by
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  haveI : ValuativeExtension K L := E.valuativeExtension
  intro _ x
  haveI : Algebra.IsAlgebraic K.carrier L.carrier := Algebra.IsAlgebraic.of_finite K L
  let ι : AlgebraicClosure L.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier :=
    LocalFieldBasics.algebraicClosureTowerEquiv (k := K.carrier) (L := L.carrier)
  -- The `LocalFieldBasics` capstone, restated through the definitional equality
  -- `Blueprint.localArtinMap = LocalFieldBasics.localArtinMap`.
  have hcap : LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv
        (k := K.carrier) (L := L.carrier) ι
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) q x) =
      LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) q
        (LocalFieldBasics.fieldNormUnits (k := K.carrier) (L := L.carrier) x) :=
    LocalFieldBasics.Blueprint.artinOfCoeff_norm_compat_ofEquiv (ULift.{u} ℤ)
      (k := K.carrier) (L := L.carrier) q ι x
  calc
    abelianizedGaloisGroupEquiv K
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) q
          (LocalFieldBasics.fieldNormUnits (k := K.carrier) (L := L.carrier) x))
      = abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.galAbelianizationRestrictionHomOfEquiv
            (k := K.carrier) (L := L.carrier) ι
            (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) q x)) := by
        rw [hcap]
    _ = E.abelianizedGaloisMap
          (abelianizedGaloisGroupEquiv L
            (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) q x)) :=
        (abelianizedGaloisMap_comp_abelianizedGaloisGroupEquiv E ι
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) q x)).symm

/-- **Norm naturality of the transported Artin maps.**  For every finite extension `L/K` of
pointed mixed-characteristic local fields, the transported local Artin maps intertwine the
norm `Lˣ → Kˣ` with the canonical map `Gal_L^ab → Gal_K^ab`.  This is the exact statement
shape of the `norm_naturality` field of `LocalReciprocityFamily`, specialized to
`map := artinMap`; the statement is free of instance hypotheses. -/
theorem artinMap_norm_naturality (E : FiniteExtension K L) :
    (artinMap K).comp E.norm = E.abelianizedGaloisMap.comp (artinMap L) := by
  ext x
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  haveI : ValuativeExtension K L := E.valuativeExtension
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  letI := padicAlgebra L
  haveI : FiniteDimensional ℚ_[L.residueChar] L := padicFiniteDimensional L
  haveI : ValuativeExtension ℚ_[L.residueChar] L := padicValuativeExtension L
  letI AL : Algebra ℚ_[K.residueChar] L :=
    ((padicRingHom L).comp (padicCongr E.residueChar_eq)).toAlgebra
  haveI : FiniteDimensional ℚ_[K.residueChar] L :=
    padicCongr_finiteDimensional E.residueChar_eq AL rfl
  haveI : ValuativeExtension ℚ_[K.residueChar] L :=
    padicCongr_valuativeExtension E.residueChar_eq AL rfl
  haveI : IsScalarTower ℚ_[K.residueChar] K L := padicIsScalarTower E
  change artinMap K (E.norm x) = E.abelianizedGaloisMap (artinMap L x)
  have hK : artinMap K (E.norm x) =
      abelianizedGaloisGroupEquiv K
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar
          (LocalFieldBasics.fieldNormUnits (k := K.carrier) (L := L.carrier) x)) := rfl
  have hL : artinMap L x =
      abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
          (k := L.carrier) L.residueChar x) := rfl
  rw [hK, hL, ← localArtinMapOfCoeff_padicCongr (ULift.{u} ℤ) E.residueChar_eq rfl x]
  exact artinMap_norm_naturality_aux E K.residueChar x

end LCFT
end Anabelian
