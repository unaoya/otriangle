import Otriangle.LCFTImpl.GaloisMapComparison

/-!
# Transfer naturality of the transported Artin maps

For a finite extension `E : FiniteExtension K L` of pointed mixed-characteristic local fields,
this file constructs the group-theoretic transfer
`transferMap E : Gal_K^ab →* Gal_L^ab` by transporting the vendored `LocalFieldBasics`
transfer through the closure comparisons `abelianizedGaloisGroupEquiv`, and proves the two
transfer conditions of `LocalReciprocityFamily`:

* `Anabelian.LCFT.artinMap_transfer_naturality`: Hoshi's transfer square
  `(transferMap E).comp (artinMap K) = (artinMap L).comp E.fieldUnitsMap`, in the exact shape
  of the `transfer_naturality` field.  This transports the `LocalFieldBasics` capstone
  `artin_transfer_compat_ofEquiv` through the closure comparisons, with the same prime
  transport along `FiniteExtension.residueChar_eq` as
  `Otriangle.LCFTImpl.GaloisMapComparison`.
* `Anabelian.LCFT.transferMap_equiv_naturality`: naturality of transfer under an isomorphism
  of finite-extension diagrams, in the exact shape of the `transfer_equiv_naturality` field.
  The hypotheses supply isomorphisms `ΦK ΦL` of the full absolute Galois groups intertwining
  full-group representatives `r r'` of restriction.  Each representative differs from the
  chosen `ι`-conjugated restriction by an explicit inner conjugation
  (`IsGaloisMapRepresentative`), so the strict square transports to a strict square between
  the chosen restrictions conjugated by an explicit element; the conjugation is invisible to
  any homomorphism into the commutative abelianization.  The remaining content is the purely
  group-theoretic naturality of `MonoidHom.transfer` under a pair isomorphism
  (`transfer_naturality_of_mulEquiv` below), assembled from the vendored transversal lemmas
  `transfer_comap_mulEquiv`, `transfer_congr` and `transfer_postcomp` of
  `Otriangle.LFB.Auxiliary.TransferContinuity`.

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

/-! ### Abstract transfer naturality

Naturality of the group-theoretic transfer under an isomorphism of pairs (group, finite-index
subgroup), with coefficient homomorphisms intertwined by a homomorphism of the commutative
targets.  This is assembled from the vendored transversal-comparison lemmas of
`Otriangle.LFB.Auxiliary.TransferContinuity`. -/

/-- **Transfer naturality under a pair isomorphism.**  Let `Θ : G ≃* G'` carry the
finite-index subgroup `H ≤ G` onto `H' ≤ G'` (expressed as `H = H'.comap Θ`), and let the
coefficient homomorphisms `f : H →* A`, `f' : H' →* A'` be intertwined by `ψ : A →* A'`.
Then the transfers correspond: `transfer f' (Θ y) = ψ (transfer f y)`. -/
private theorem transfer_naturality_of_mulEquiv
    {G G' A A' : Type*} [Group G] [Group G'] [CommGroup A] [CommGroup A']
    (Θ : G ≃* G') {H : Subgroup G} {H' : Subgroup G'}
    [H.FiniteIndex] [H'.FiniteIndex]
    (hH : H = H'.comap (Θ : G →* G'))
    (f : H →* A) (f' : H' →* A') (ψ : A →* A')
    (hcoef : ∀ (h : H) (h' : H'), (h' : G') = Θ (h : G) → f' h' = ψ (f h))
    (y : G) :
    MonoidHom.transfer f' (Θ y) = ψ (MonoidHom.transfer f y) := by
  letI : (H'.comap (Θ : G →* G')).FiniteIndex := hH ▸ ‹H.FiniteIndex›
  calc MonoidHom.transfer f' (Θ y)
      = MonoidHom.transfer (f'.comp ((Θ : G →* G').subgroupComap H')) y :=
        (LocalFieldBasics.transfer_comap_mulEquiv Θ f' y).symm
    _ = MonoidHom.transfer (ψ.comp f) y := by
        apply LocalFieldBasics.transfer_congr hH.symm
        intro x hx
        exact hcoef ⟨x, hH.symm ▸ hx⟩ (((Θ : G →* G').subgroupComap H') ⟨x, hx⟩) rfl
    _ = ψ (MonoidHom.transfer f y) :=
        (DFunLike.congr_fun (LocalFieldBasics.transfer_postcomp f ψ) y).symm

/-! ### Prime transport

Replicated (with attribution) from `Otriangle/LCFTImpl/GaloisMapComparison.lean`, where these
helpers are `private`: the transported Artin map of `K` is defined at the prime
`K.residueChar` while that of `L` lives at `L.residueChar`, and the two primes agree along a
finite extension. -/

/-- Finite-dimensionality transports through `padicCongr` of an equality of primes.
Replicated from `Otriangle/LCFTImpl/GaloisMapComparison.lean` (`private` there). -/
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
primes.  Replicated from `Otriangle/LCFTImpl/GaloisMapComparison.lean` (`private` there). -/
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
`padicCongr`.  Replicated from `Otriangle/LCFTImpl/GaloisMapComparison.lean` (`private`
there). -/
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

/-! ### The transported transfer map -/

variable {K L : PointedMixedCharLocalField.{u}}

/-- **The group-theoretic transfer on abelianized absolute Galois groups.**  The vendored
`LocalFieldBasics` transfer `G_K^ab → G_L^ab` (canonical in the closure comparison by
`galAbelianizationTransferHom_choice_independent`), transported to the pointed presentation
through the closure comparisons `abelianizedGaloisGroupEquiv`.  This is the map supplied to
the `transferMap` field of `LocalReciprocityFamily`. -/
noncomputable def transferMap (E : FiniteExtension K L) :
    AbelianizedAbsoluteGaloisGroup K →* AbelianizedAbsoluteGaloisGroup L := by
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  exact ((abelianizedGaloisGroupEquiv L).toMonoidHom.comp
    (LocalFieldBasics.galAbelianizationTransferHom
      (k := K.carrier) (L := L.carrier)).toMonoidHom).comp
    (abelianizedGaloisGroupEquiv K).symm.toMonoidHom

/-- The inverse closure comparison sends the class of `σ` to the class of the transported
automorphism. -/
private theorem abelianizedGaloisGroupEquiv_symm_mk (K : PointedMixedCharLocalField.{u})
    (σ : AbsoluteGaloisGroup K) :
    (abelianizedGaloisGroupEquiv K).symm (abelianizationMk K σ) =
      LocalFieldBasics.topologicalAbelianizationMk ((galoisGroupEquiv K).symm σ) := by
  apply (abelianizedGaloisGroupEquiv K).injective
  rw [MulEquiv.apply_symm_apply]
  have h : abelianizedGaloisGroupEquiv K
      (LocalFieldBasics.topologicalAbelianizationMk ((galoisGroupEquiv K).symm σ)) =
      abelianizationMk K (galoisGroupEquiv K ((galoisGroupEquiv K).symm σ)) := rfl
  rw [h, MulEquiv.apply_symm_apply]

/-- Coset formula for the transported transfer map: on the class of `σ`, `transferMap E` is
the raw `LocalFieldBasics` transfer along any closure comparison `ι`, read back through the
closure comparisons.  Choice independence of the vendored transfer makes the statement
uniform in `ι`. -/
private theorem transferMap_apply_mk (E : FiniteExtension K L) :
    letI : Algebra K L := E.algebra
    haveI : FiniteDimensional K L := E.finiteDimensional
    ∀ (ι : AlgebraicClosure L.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier)
      (σ : AbsoluteGaloisGroup K),
      transferMap E (abelianizationMk K σ) =
        abelianizedGaloisGroupEquiv L
          (LocalFieldBasics.absoluteGaloisTransferHom (k := K.carrier) (L := L.carrier) ι
            ((galoisGroupEquiv K).symm σ)) := by
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  intro ι σ
  have h1 : transferMap E (abelianizationMk K σ) =
      abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.galAbelianizationTransferHom (k := K.carrier) (L := L.carrier)
          ((abelianizedGaloisGroupEquiv K).symm (abelianizationMk K σ))) := rfl
  rw [h1, abelianizedGaloisGroupEquiv_symm_mk K σ,
    LocalFieldBasics.galAbelianizationTransferHom_eq_ofEquiv
      (k := K.carrier) (L := L.carrier) ι,
    LocalFieldBasics.galAbelianizationTransferHomOfEquiv_mk
      (k := K.carrier) (L := L.carrier) ι]

/-! ### Transfer naturality: Hoshi's transfer square -/

/-- **Transfer naturality of the transported Artin maps.**  For every finite extension `L/K`
of pointed mixed-characteristic local fields, the transported local Artin maps intertwine the
inclusion `Kˣ → Lˣ` with the group-theoretic transfer `Gal_K^ab → Gal_L^ab`.  This is the
exact statement shape of the `transfer_naturality` field of `LocalReciprocityFamily`,
specialized to `map := artinMap` and `transferMap := transferMap`; the statement is free of
instance hypotheses. -/
theorem artinMap_transfer_naturality (E : FiniteExtension K L) :
    (transferMap E).comp (artinMap K) = (artinMap L).comp E.fieldUnitsMap := by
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
  haveI : Algebra.IsAlgebraic K.carrier L.carrier := Algebra.IsAlgebraic.of_finite K L
  let ι : AlgebraicClosure L.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier :=
    LocalFieldBasics.algebraicClosureTowerEquiv (k := K.carrier) (L := L.carrier)
  change transferMap E (artinMap K x) = artinMap L (E.fieldUnitsMap x)
  -- The `LocalFieldBasics` capstone, restated through the definitional equality
  -- `Blueprint.localArtinMap = LocalFieldBasics.localArtinMap`.
  have hcap : LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) K.residueChar
        (Units.map (algebraMap K.carrier L.carrier).toMonoidHom x) =
      LocalFieldBasics.galAbelianizationTransferHomOfEquiv
        (k := K.carrier) (L := L.carrier) ι
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar x) :=
    LocalFieldBasics.Blueprint.artinOfCoeff_transfer_compat_ofEquiv (ULift.{u} ℤ)
      (k := K.carrier) (L := L.carrier) K.residueChar ι x
  have hK : artinMap K x =
      abelianizedGaloisGroupEquiv K
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
          (k := K.carrier) K.residueChar x) := rfl
  have hL : artinMap L (E.fieldUnitsMap x) =
      abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) L.residueChar
          (Units.map (algebraMap K.carrier L.carrier).toMonoidHom x)) := rfl
  have hT : transferMap E
        (abelianizedGaloisGroupEquiv K
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar x)) =
      abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.galAbelianizationTransferHom (k := K.carrier) (L := L.carrier)
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
            (k := K.carrier) K.residueChar x)) := by
    change abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.galAbelianizationTransferHom (k := K.carrier) (L := L.carrier)
          ((abelianizedGaloisGroupEquiv K).symm
            (abelianizedGaloisGroupEquiv K
              (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
                (k := K.carrier) K.residueChar x)))) = _
    rw [MulEquiv.symm_apply_apply]
  calc transferMap E (artinMap K x)
      = abelianizedGaloisGroupEquiv L
          (LocalFieldBasics.galAbelianizationTransferHom (k := K.carrier) (L := L.carrier)
            (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
              (k := K.carrier) K.residueChar x)) := by
        rw [hK]; exact hT
    _ = abelianizedGaloisGroupEquiv L
          (LocalFieldBasics.galAbelianizationTransferHomOfEquiv
            (k := K.carrier) (L := L.carrier) ι
            (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
              (k := K.carrier) K.residueChar x)) := by
        rw [LocalFieldBasics.galAbelianizationTransferHom_eq_ofEquiv
          (k := K.carrier) (L := L.carrier) ι]
    _ = abelianizedGaloisGroupEquiv L
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) K.residueChar
            (Units.map (algebraMap K.carrier L.carrier).toMonoidHom x)) := by
        rw [hcap]
    _ = abelianizedGaloisGroupEquiv L
          (LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := L.carrier) L.residueChar
            (Units.map (algebraMap K.carrier L.carrier).toMonoidHom x)) := by
        rw [localArtinMapOfCoeff_padicCongr (ULift.{u} ℤ) E.residueChar_eq rfl]
    _ = artinMap L (E.fieldUnitsMap x) := hL.symm

/-! ### Transfer naturality under isomorphisms of finite-extension diagrams -/

/-- **Naturality of the transfer under an isomorphism of finite-extension diagrams.**  Given
isomorphisms `ΦK ΦL` of the full absolute Galois groups that induce `eK eL` on the
abelianizations and intertwine full-group representatives `r r'` of restriction, the
transfers of `E` and `E'` correspond under `eK eL`.  This is the exact statement shape of the
`transfer_equiv_naturality` field of `LocalReciprocityFamily`.

The proof reduces to the chosen `ι`-conjugated restrictions: every representative differs
from the chosen one by an explicit inner conjugation, so the strict square transports to a
strict square for the chosen restrictions conjugated by an explicit element, and conjugation
is invisible to any homomorphism into the commutative abelianized target
(`monoidHom_apply_conj`).  The remaining group theory is
`transfer_naturality_of_mulEquiv`. -/
theorem transferMap_equiv_naturality
    {K L K' L' : PointedMixedCharLocalField.{u}}
    (E : FiniteExtension K L) (E' : FiniteExtension K' L')
    (eK : AbelianizedAbsoluteGaloisGroup K ≃* AbelianizedAbsoluteGaloisGroup K')
    (eL : AbelianizedAbsoluteGaloisGroup L ≃* AbelianizedAbsoluteGaloisGroup L')
    (ΦK : AbsoluteGaloisGroup K ≃* AbsoluteGaloisGroup K')
    (ΦL : AbsoluteGaloisGroup L ≃* AbsoluteGaloisGroup L')
    (r : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)
    (r' : AbsoluteGaloisGroup L' →* AbsoluteGaloisGroup K')
    (hr : E.IsGaloisMapRepresentative r)
    (hr' : E'.IsGaloisMapRepresentative r')
    (heK : ∀ σ : AbsoluteGaloisGroup K,
      eK (abelianizationMk K σ) = abelianizationMk K' (ΦK σ))
    (heL : ∀ σ : AbsoluteGaloisGroup L,
      eL (abelianizationMk L σ) = abelianizationMk L' (ΦL σ))
    (hsq : ∀ σ : AbsoluteGaloisGroup L, ΦK (r σ) = r' (ΦL σ)) :
    eL.toMonoidHom.comp (transferMap E) = (transferMap E').comp eK.toMonoidHom := by
  -- Instances for `E`.
  letI : Algebra K L := E.algebra
  haveI : FiniteDimensional K L := E.finiteDimensional
  letI : Algebra K L.algebraicClosure :=
    ((algebraMap L L.algebraicClosure).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L L.algebraicClosure := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic K.carrier L.carrier := Algebra.IsAlgebraic.of_finite K L
  -- Instances for `E'`.
  letI : Algebra K' L' := E'.algebra
  haveI : FiniteDimensional K' L' := E'.finiteDimensional
  letI : Algebra K' L'.algebraicClosure :=
    ((algebraMap L' L'.algebraicClosure).comp (algebraMap K' L')).toAlgebra
  haveI : IsScalarTower K' L' L'.algebraicClosure := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic K'.carrier L'.carrier := Algebra.IsAlgebraic.of_finite K' L'
  -- The chosen closure comparisons and the associated raw restrictions.
  let ι : AlgebraicClosure L.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier :=
    LocalFieldBasics.algebraicClosureTowerEquiv (k := K.carrier) (L := L.carrier)
  let ι' : AlgebraicClosure L'.carrier ≃ₐ[K'.carrier] AlgebraicClosure K'.carrier :=
    LocalFieldBasics.algebraicClosureTowerEquiv (k := K'.carrier) (L := L'.carrier)
  let ρ := LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
    (k := K.carrier) (L := L.carrier) ι
  let ρ' := LocalFieldBasics.absoluteGaloisRestrictionHomOfEquiv
    (k := K'.carrier) (L := L'.carrier) ι'
  -- The chosen restrictions read in the pointed presentation, and their witnesses.
  let s : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K :=
    ((galoisGroupEquiv K).toMonoidHom.comp ρ).comp (galoisGroupEquiv L).symm.toMonoidHom
  let s' : AbsoluteGaloisGroup L' →* AbsoluteGaloisGroup K' :=
    ((galoisGroupEquiv K').toMonoidHom.comp ρ').comp (galoisGroupEquiv L').symm.toMonoidHom
  let eE : L.algebraicClosure ≃ₐ[K.carrier] K.algebraicClosure :=
    (((closureEquiv L).restrictScalars K.carrier).symm.trans ι).trans (closureEquiv K)
  let eE' : L'.algebraicClosure ≃ₐ[K'.carrier] K'.algebraicClosure :=
    (((closureEquiv L').restrictScalars K'.carrier).symm.trans ι').trans (closureEquiv K')
  have hs : ∀ τ : AbsoluteGaloisGroup L,
      s τ = AlgEquiv.autCongr eE (AlgEquiv.restrictScalarsHom K.carrier τ) :=
    fun τ => AlgEquiv.ext fun x => rfl
  have hs' : ∀ τ : AbsoluteGaloisGroup L',
      s' τ = AlgEquiv.autCongr eE' (AlgEquiv.restrictScalarsHom K'.carrier τ) :=
    fun τ => AlgEquiv.ext fun x => rfl
  -- The representatives differ from the chosen restrictions by explicit conjugations.
  obtain ⟨e, he⟩ := hr
  obtain ⟨e', he'⟩ := hr'
  let c : AbsoluteGaloisGroup K := eE.symm.trans e
  let c' : AbsoluteGaloisGroup K' := eE'.symm.trans e'
  have hrc : ∀ τ : AbsoluteGaloisGroup L, r τ = c * s τ * c⁻¹ := by
    intro τ
    rw [he τ, hs τ]
    have h1 : e = eE.trans (eE.symm.trans e) := by
      ext x
      simp
    conv_lhs => rw [h1]
    exact AlgEquiv.ext fun x => rfl
  have hrc' : ∀ τ : AbsoluteGaloisGroup L', r' τ = c' * s' τ * c'⁻¹ := by
    intro τ
    rw [he' τ, hs' τ]
    have h1 : e' = eE'.trans (eE'.symm.trans e') := by
      ext x
      simp
    conv_lhs => rw [h1]
    exact AlgEquiv.ext fun x => rfl
  -- The strict square for the chosen restrictions, up to an explicit conjugation.
  have hsq2 : ∀ τ : AbsoluteGaloisGroup L,
      s' (ΦL τ) = (c'⁻¹ * ΦK c) * ΦK (s τ) * (c'⁻¹ * ΦK c)⁻¹ := by
    intro τ
    have h := hsq τ
    rw [hrc τ, hrc' (ΦL τ)] at h
    rw [map_mul, map_mul, map_inv] at h
    have h2 := congrArg (fun z => c'⁻¹ * z * c') h
    calc s' (ΦL τ)
        = c'⁻¹ * (c' * s' (ΦL τ) * c'⁻¹) * c' := by group
      _ = c'⁻¹ * (ΦK c * ΦK (s τ) * (ΦK c)⁻¹) * c' := h2.symm
      _ = (c'⁻¹ * ΦK c) * ΦK (s τ) * (c'⁻¹ * ΦK c)⁻¹ := by group
  -- Transport to the `LocalFieldBasics` presentation.
  let ΞL : (AlgebraicClosure L.carrier ≃ₐ[L.carrier] AlgebraicClosure L.carrier) ≃*
      (AlgebraicClosure L'.carrier ≃ₐ[L'.carrier] AlgebraicClosure L'.carrier) :=
    ((galoisGroupEquiv L).trans ΦL).trans (galoisGroupEquiv L').symm
  let Ψ : (AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier) ≃*
      (AlgebraicClosure K'.carrier ≃ₐ[K'.carrier] AlgebraicClosure K'.carrier) :=
    ((galoisGroupEquiv K).trans ΦK).trans (galoisGroupEquiv K').symm
  let dM : AlgebraicClosure K'.carrier ≃ₐ[K'.carrier] AlgebraicClosure K'.carrier :=
    (galoisGroupEquiv K').symm (c'⁻¹ * ΦK c)
  let Ξ : (AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier) ≃*
      (AlgebraicClosure K'.carrier ≃ₐ[K'.carrier] AlgebraicClosure K'.carrier) :=
    Ψ.trans (MulAut.conj dM)
  have hΞρ : ∀ τ, Ξ (ρ τ) = ρ' (ΞL τ) := by
    intro τ
    have hs2 : galoisGroupEquiv K (ρ τ) = s (galoisGroupEquiv L τ) := by
      change _ = galoisGroupEquiv K (ρ ((galoisGroupEquiv L).symm (galoisGroupEquiv L τ)))
      rw [MulEquiv.symm_apply_apply]
    have hρ'2 : ρ' (ΞL τ) = (galoisGroupEquiv K').symm (s' (ΦL (galoisGroupEquiv L τ))) := by
      change ρ' ((galoisGroupEquiv L').symm (ΦL (galoisGroupEquiv L τ))) = _
      have h3 : s' (ΦL (galoisGroupEquiv L τ)) =
          galoisGroupEquiv K'
            (ρ' ((galoisGroupEquiv L').symm (ΦL (galoisGroupEquiv L τ)))) := rfl
      rw [h3, MulEquiv.symm_apply_apply]
    calc Ξ (ρ τ)
        = dM * Ψ (ρ τ) * dM⁻¹ := by
          change MulAut.conj dM (Ψ (ρ τ)) = _
          rw [MulAut.conj_apply]
      _ = dM * (galoisGroupEquiv K').symm (ΦK (s (galoisGroupEquiv L τ))) * dM⁻¹ := by
          change dM * (galoisGroupEquiv K').symm
              (ΦK (galoisGroupEquiv K (ρ τ))) * dM⁻¹ = _
          rw [hs2]
      _ = (galoisGroupEquiv K').symm
            ((c'⁻¹ * ΦK c) * ΦK (s (galoisGroupEquiv L τ)) * (c'⁻¹ * ΦK c)⁻¹) := by
          rw [map_mul, map_mul, map_inv]
      _ = (galoisGroupEquiv K').symm (s' (ΦL (galoisGroupEquiv L τ))) := by
          rw [← hsq2 (galoisGroupEquiv L τ)]
      _ = ρ' (ΞL τ) := hρ'2.symm
  -- Finite index of the two ranges.
  haveI hfin : ρ.range.FiniteIndex :=
    (LocalFieldBasics.absoluteGaloisRestrictionHom_injective_and_finiteIndex
      (k := K.carrier) (L := L.carrier) ι).2.1
  haveI hfin' : ρ'.range.FiniteIndex :=
    (LocalFieldBasics.absoluteGaloisRestrictionHom_injective_and_finiteIndex
      (k := K'.carrier) (L := L'.carrier) ι').2.1
  -- `Ξ` carries one range onto the other.
  have hcomap : ρ.range = ρ'.range.comap (Ξ : _ →* _) := by
    ext x
    simp only [Subgroup.mem_comap, MonoidHom.mem_range]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨ΞL τ, (hΞρ τ).symm⟩
    · rintro ⟨τ', hτ'⟩
      refine ⟨ΞL.symm τ', ?_⟩
      apply Ξ.injective
      rw [hΞρ (ΞL.symm τ'), MulEquiv.apply_symm_apply]
      exact hτ'
  -- The coefficient homomorphisms of the two transfers, and their intertwiner.
  let fE : ρ.range →* TopologicalAbelianization
      (AlgebraicClosure L.carrier ≃ₐ[L.carrier] AlgebraicClosure L.carrier) :=
    (LocalFieldBasics.topologicalAbelianizationMk (G :=
      AlgebraicClosure L.carrier ≃ₐ[L.carrier] AlgebraicClosure L.carrier)).toMonoidHom.comp
      (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K.carrier) (L := L.carrier) ι).symm.toMonoidHom
  let fE' : ρ'.range →* TopologicalAbelianization
      (AlgebraicClosure L'.carrier ≃ₐ[L'.carrier] AlgebraicClosure L'.carrier) :=
    (LocalFieldBasics.topologicalAbelianizationMk (G :=
      AlgebraicClosure L'.carrier ≃ₐ[L'.carrier] AlgebraicClosure L'.carrier)).toMonoidHom.comp
      (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K'.carrier) (L := L'.carrier) ι').symm.toMonoidHom
  let ψ : TopologicalAbelianization
      (AlgebraicClosure L.carrier ≃ₐ[L.carrier] AlgebraicClosure L.carrier) →*
      TopologicalAbelianization
        (AlgebraicClosure L'.carrier ≃ₐ[L'.carrier] AlgebraicClosure L'.carrier) :=
    ((abelianizedGaloisGroupEquiv L').symm.toMonoidHom.comp
      eL.toMonoidHom).comp (abelianizedGaloisGroupEquiv L).toMonoidHom
  -- Coefficient compatibility, from `heL` and the range identifications.
  have hcoefKL : ∀ (h : ρ.range) (h' : ρ'.range),
      (h' : AlgebraicClosure K'.carrier ≃ₐ[K'.carrier] AlgebraicClosure K'.carrier) =
        Ξ (h : AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier) →
      fE' h' = ψ (fE h) := by
    intro h h' hvals
    obtain ⟨τ, hτ⟩ := MonoidHom.mem_range.mp h.2
    have hh : h = LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K.carrier) (L := L.carrier) ι τ := Subtype.ext hτ.symm
    have hh' : h' = LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K'.carrier) (L := L'.carrier) ι' (ΞL τ) := by
      apply Subtype.ext
      rw [hvals, hh]
      exact hΞρ τ
    rw [hh, hh']
    have hfe' : fE' (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K'.carrier) (L := L'.carrier) ι' (ΞL τ)) =
        LocalFieldBasics.topologicalAbelianizationMk (ΞL τ) := by
      change LocalFieldBasics.topologicalAbelianizationMk
          ((LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
            (k := K'.carrier) (L := L'.carrier) ι').symm
            (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
              (k := K'.carrier) (L := L'.carrier) ι' (ΞL τ))) = _
      rw [ContinuousMulEquiv.symm_apply_apply]
    have hfe : fE (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
        (k := K.carrier) (L := L.carrier) ι τ) =
        LocalFieldBasics.topologicalAbelianizationMk τ := by
      change LocalFieldBasics.topologicalAbelianizationMk
          ((LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
            (k := K.carrier) (L := L.carrier) ι).symm
            (LocalFieldBasics.absoluteGaloisRestrictionRangeEquiv
              (k := K.carrier) (L := L.carrier) ι τ)) = _
      rw [ContinuousMulEquiv.symm_apply_apply]
    rw [hfe', hfe]
    calc LocalFieldBasics.topologicalAbelianizationMk (ΞL τ)
        = LocalFieldBasics.topologicalAbelianizationMk
            ((galoisGroupEquiv L').symm (ΦL (galoisGroupEquiv L τ))) := rfl
      _ = (abelianizedGaloisGroupEquiv L').symm
            (abelianizationMk L' (ΦL (galoisGroupEquiv L τ))) :=
          (abelianizedGaloisGroupEquiv_symm_mk L' _).symm
      _ = (abelianizedGaloisGroupEquiv L').symm
            (eL (abelianizationMk L (galoisGroupEquiv L τ))) := by
          rw [heL]
      _ = ψ (LocalFieldBasics.topologicalAbelianizationMk τ) := rfl
  -- The abstract transfer naturality.
  have habstract : ∀ y, MonoidHom.transfer fE' (Ξ y) = ψ (MonoidHom.transfer fE y) :=
    fun y => transfer_naturality_of_mulEquiv Ξ hcomap fE fE' ψ hcoefKL y
  -- Assembly on quotient representatives.
  apply MonoidHom.ext
  intro t
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.topologicalClosure (commutator (AbsoluteGaloisGroup K))) t
  change eL (transferMap E (abelianizationMk K σ)) =
    transferMap E' (eK (abelianizationMk K σ))
  rw [heK σ, transferMap_apply_mk E ι σ, transferMap_apply_mk E' ι' (ΦK σ)]
  have htransfer : ∀ y, LocalFieldBasics.absoluteGaloisTransferHom
      (k := K.carrier) (L := L.carrier) ι y = MonoidHom.transfer fE y := fun y => rfl
  calc eL (abelianizedGaloisGroupEquiv L
        (LocalFieldBasics.absoluteGaloisTransferHom (k := K.carrier) (L := L.carrier) ι
          ((galoisGroupEquiv K).symm σ)))
      = abelianizedGaloisGroupEquiv L'
          (ψ (MonoidHom.transfer fE ((galoisGroupEquiv K).symm σ))) := by
        rw [htransfer]
        exact ((abelianizedGaloisGroupEquiv L').apply_symm_apply _).symm
    _ = abelianizedGaloisGroupEquiv L'
          (MonoidHom.transfer fE' (Ξ ((galoisGroupEquiv K).symm σ))) := by
        rw [habstract]
    _ = abelianizedGaloisGroupEquiv L'
          (MonoidHom.transfer fE' ((galoisGroupEquiv K').symm (ΦK σ))) := by
        have hΨσ : Ψ ((galoisGroupEquiv K).symm σ) =
            (galoisGroupEquiv K').symm (ΦK σ) := by
          change (galoisGroupEquiv K').symm
              (ΦK (galoisGroupEquiv K ((galoisGroupEquiv K).symm σ))) = _
          rw [MulEquiv.apply_symm_apply]
        have hconj : Ξ ((galoisGroupEquiv K).symm σ) =
            dM * (galoisGroupEquiv K').symm (ΦK σ) * dM⁻¹ := by
          change MulAut.conj dM (Ψ ((galoisGroupEquiv K).symm σ)) = _
          rw [MulAut.conj_apply, hΨσ]
        rw [hconj, LocalFieldBasics.monoidHom_apply_conj]
    _ = abelianizedGaloisGroupEquiv L'
          (LocalFieldBasics.absoluteGaloisTransferHom (k := K'.carrier) (L := L'.carrier) ι'
            ((galoisGroupEquiv K').symm (ΦK σ))) := rfl

end LCFT
end Anabelian
