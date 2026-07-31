import Otriangle.LCFTImpl.ResidueTransport
import Otriangle.LFB.GaloisAction.LocalArtinFrobeniusProjection

/-!
# Assembly of the per-field local reciprocity map

This file assembles, for every pointed mixed-characteristic local field `K`, the
`Anabelian.LCFT.LocalReciprocityMap K` demanded by `Otriangle/LCFT.lean`, out of the transported
`LocalFieldBasics` local Artin map `artinMap K` of `Otriangle/LCFTImpl/ClosureTransport.lean` and
the residue-side matching of `Otriangle/LCFTImpl/ResidueTransport.lean`.

## Sign convention (IMPORTANT)

The vendored `LocalFieldBasics` development freezes the sign convention of its `ordHom` so that a
prime element `π` of `𝒪[K]` satisfies `ordHom K π = ofAdd (-1)`
(`LocalFieldBasics.ordHom_irreducible`).  Combined with
`LocalFieldBasics.localArtinMap_frobProj_eq`
(`frobProj (localArtinMap p x) = Frob ^ (toAdd (ordHom k x))`, with `Frob` the *arithmetic*
Frobenius `x ↦ x ^ q`), the raw transported map `artinMap K` therefore sends every uniformizer to
the **inverse** of arithmetic Frobenius modulo inertia.  Mathlib's `ValuativeRel.uniformizer K`
is the maximal element `< 1` of the value group, so `Anabelian.LCFT.IsUniformizer K π` does pin
down a genuine prime element; `ordHom_isUniformizer` below records the resulting normalization
`ordHom K π = ofAdd (-1)`.

Consequently `MapsUniformizersToFrobenius` as specified in `Otriangle/LCFT.lean` (uniformizer ↦
arithmetic Frobenius) is *false* for `artinMap K` itself and true for its pointwise inverse.  The
reciprocity homomorphism assembled here is therefore

`reciprocityHom K = (artinMap K).comp invMonoidHom`, i.e. `x ↦ artinMap K x⁻¹`.

Precomposition with inversion is a group automorphism of the abelian group `Kˣ`, so injectivity,
the image of the integer units, and the units-onto-inertia isomorphism transport verbatim.

## Main definitions

* `Anabelian.LCFT.ordHom_isUniformizer`: the frozen `LocalFieldBasics` normalization sends a
  uniformizer (in the `ValuativeRel.uniformizer` sense) to `ofAdd (-1)`.
* `Anabelian.LCFT.reciprocityHom`: the arithmetically normalized reciprocity homomorphism
  `x ↦ artinMap K x⁻¹`.
* `Anabelian.LCFT.localReciprocityMap`: the assembled `LocalReciprocityMap K`, with
  `localReciprocityMap_toMonoidHom` identifying its underlying homomorphism.
-/

noncomputable section

open ValuativeRel

namespace Anabelian
namespace LCFT

open OTriangle

universe u

variable (K : PointedMixedCharLocalField.{u})

/-! ### The `ordHom` normalization on uniformizers -/

/-- The canonical valuation of an irreducible element of the valuation ring is the distinguished
generator `ValuativeRel.uniformizer` of the value group: it is `< 1` because the element is a
nonunit of `𝒪[K]`, and it is maximal among values `< 1` because every element of the maximal
ideal is divisible by the irreducible. -/
private theorem valuation_irreducible_eq_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    valuation K (algebraMap 𝒪[K] K ϖ) = uniformizer K := by
  have hint := Valuation.integer.integers (valuation (K : Type u))
  refine le_antisymm (le_uniformizer_iff.mpr (hint.valuation_irreducible_lt_one hϖ)) ?_
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (uniformizer (K : Type u))
  have hxlt : valuation K x < 1 := by
    rw [hx]
    exact uniformizer_lt_one
  have hxmem : x ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).mpr hxlt.le
  have hxnu : ¬IsUnit (⟨x, hxmem⟩ : 𝒪[K]) := fun hu =>
    hxlt.ne (hint.isUnit_iff_valuation_eq_one.mp hu)
  have hxdvd : ϖ ∣ (⟨x, hxmem⟩ : 𝒪[K]) := by
    have hxm : (⟨x, hxmem⟩ : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hxnu)
    rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hxm
  obtain ⟨y, hy⟩ := hxdvd
  have hxval : valuation K x ≤ valuation K (algebraMap 𝒪[K] K ϖ) := by
    have hxy : x = algebraMap 𝒪[K] K ϖ * algebraMap 𝒪[K] K y := by
      have h' := congrArg (algebraMap 𝒪[K] K) hy
      rw [map_mul] at h'
      exact h'
    rw [hxy, map_mul]
    exact (mul_le_mul_right (hint.map_le_one y) _).trans_eq (mul_one _)
  calc uniformizer (K : Type u) = valuation K x := hx.symm
    _ ≤ valuation K (algebraMap 𝒪[K] K ϖ) := hxval

/-- **`ordHom` normalization on uniformizers.**  For the frozen `LocalFieldBasics` sign
convention (prime element `↦ ofAdd` of a *negative* integer), a uniformizer of `K` in the sense
of `Anabelian.LCFT.IsUniformizer` — that is, an element whose valuation is
`ValuativeRel.uniformizer K`, the maximal value `< 1` — has normalized order `ofAdd (-1)`. -/
theorem ordHom_isUniformizer {π : Kˣ} (h : IsUniformizer K π) :
    LocalFieldBasics.ordHom K.carrier π = Multiplicative.ofAdd (-1 : ℤ) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ0 : algebraMap 𝒪[K] K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (Valuation.integer.integers (valuation (K : Type u))).hom_inj).mpr
      hϖ.ne_zero
  have hval : valuation K ((π : K)) =
      valuation K ((Units.mk0 (algebraMap 𝒪[K] K ϖ) hϖ0 : Kˣ) : K) := by
    rw [Units.val_mk0, valuation_irreducible_eq_uniformizer K hϖ]
    exact h
  exact (LocalFieldBasics.ordHom_eq_of_valuation_eq hval).trans
    (LocalFieldBasics.ordHom_irreducible hϖ)

/-! ### The arithmetically normalized reciprocity homomorphism -/

/-- The arithmetically normalized reciprocity homomorphism of `K`: the transported
`LocalFieldBasics` local Artin map precomposed with inversion on `Kˣ`.  The inversion corrects
the frozen `LocalFieldBasics` sign convention (`ordHom_isUniformizer`), so that uniformizers map
to arithmetic Frobenius modulo inertia as demanded by `MapsUniformizersToFrobenius`. -/
noncomputable def reciprocityHom : ReciprocityHom K :=
  (artinMap K).comp (invMonoidHom : Kˣ →* Kˣ)

/-- Evaluation rule for the reciprocity homomorphism. -/
theorem reciprocityHom_apply (x : Kˣ) : reciprocityHom K x = artinMap K x⁻¹ := rfl

/-- The reciprocity homomorphism is injective. -/
theorem reciprocityHom_injective : Function.Injective (reciprocityHom K) := fun _ _ h =>
  inv_injective (artinMap_injective K h)

/-! ### Units onto inertia -/

/-- The transported local Artin image of the integer units is exactly the abelianized inertia
subgroup: composition of `artinMap_integerUnits_image` with `inertiaSubgroup_eq_image`. -/
private theorem artinMap_integerUnits_range_eq :
    ⇑(artinMap K) '' Set.range ⇑(Units.map (algebraMap 𝒪[K] K).toMonoidHom) =
      (inertiaSubgroup K : Set (AbelianizedAbsoluteGaloisGroup K)) :=
  (artinMap_integerUnits_image K).trans (inertiaSubgroup_eq_image K).symm

/-- The canonical inclusion of the integer units into `Kˣ` is injective. -/
private theorem integerUnitsToFieldUnits_injective :
    Function.Injective (integerUnitsToFieldUnits K) :=
  Units.map_injective (Valuation.integer.integers (valuation (K : Type u))).hom_inj

/-- The reciprocity homomorphism sends integer units into the abelianized inertia subgroup. -/
private theorem reciprocityHom_integerUnits_mem (u : 𝒪[K]ˣ) :
    reciprocityHom K (integerUnitsToFieldUnits K u) ∈ inertiaSubgroup K := by
  have hmem : artinMap K (Units.map (algebraMap 𝒪[K] K).toMonoidHom u⁻¹) ∈
      ⇑(artinMap K) '' Set.range ⇑(Units.map (algebraMap 𝒪[K] K).toMonoidHom) :=
    Set.mem_image_of_mem _ (Set.mem_range_self _)
  rw [artinMap_integerUnits_range_eq K] at hmem
  exact hmem

/-- The restriction of the reciprocity homomorphism to the integer units, corestricted to the
abelianized inertia subgroup. -/
noncomputable def unitsToInertia : 𝒪[K]ˣ →* inertiaSubgroup K :=
  ((reciprocityHom K).comp (integerUnitsToFieldUnits K)).codRestrict (inertiaSubgroup K)
    (reciprocityHom_integerUnits_mem K)

/-- The corestricted units map is injective, since both the reciprocity homomorphism and the
units inclusion are. -/
private theorem unitsToInertia_injective : Function.Injective (unitsToInertia K) := by
  intro u v h
  have h' : reciprocityHom K (integerUnitsToFieldUnits K u) =
      reciprocityHom K (integerUnitsToFieldUnits K v) := congrArg Subtype.val h
  exact integerUnitsToFieldUnits_injective K (reciprocityHom_injective K h')

/-- The corestricted units map is surjective: every element of the abelianized inertia subgroup
is the Artin image of an integer unit, and precomposition with inversion permutes the integer
units. -/
private theorem unitsToInertia_surjective : Function.Surjective (unitsToInertia K) := by
  rintro ⟨y, hy⟩
  have hy' : y ∈ ⇑(artinMap K) '' Set.range ⇑(Units.map (algebraMap 𝒪[K] K).toMonoidHom) := by
    rw [artinMap_integerUnits_range_eq K]
    exact hy
  obtain ⟨z, hz, hzy⟩ := hy'
  obtain ⟨w, rfl⟩ := hz
  exact ⟨w⁻¹, Subtype.ext hzy⟩

/-- **Units condition.**  The reciprocity homomorphism restricts to an isomorphism from the
integer units onto the abelianized inertia subgroup. -/
noncomputable def reciprocityMapsUnits : MapsUnitsIsomorphically K (reciprocityHom K) where
  unitsEquiv := MulEquiv.ofBijective (unitsToInertia K)
    ⟨unitsToInertia_injective K, unitsToInertia_surjective K⟩
  compatibility := MonoidHom.ext fun _ => rfl

/-! ### Uniformizers onto Frobenius -/

/-- **Frobenius condition.**  The reciprocity homomorphism sends the class of every uniformizer
to arithmetic Frobenius under the canonical identification of the unramified quotient with the
residue-field absolute Galois group.  The inversion built into `reciprocityHom` turns the frozen
`LocalFieldBasics` exponent `ofAdd (-1)` of `ordHom_isUniformizer` into the arithmetic exponent
`+1` of `LocalFieldBasics.localArtinMap_frobProj_eq`. -/
theorem reciprocity_mapsUniformizers :
    MapsUniformizersToFrobenius (reciprocityHom K) (reciprocityMapsUnits K) := by
  intro π hπ
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  letI : Fintype (ResidueField K) := Fintype.ofFinite _
  have hred : inducedUnramifiedMap (reciprocityHom K) (reciprocityMapsUnits K)
      ((QuotientGroup.mk' (integerUnitSubgroup K)) π) =
      QuotientGroup.mk' (inertiaSubgroup K)
        (abelianizedGaloisGroupEquiv K
          ((LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ)
            (k := K.carrier) K.residueChar) π⁻¹)) := rfl
  have hfrob : LocalFieldBasics.frobProj (k := K.carrier)
      ((LocalFieldBasics.localArtinMapOfCoeff (ULift.{u} ℤ) (k := K.carrier) K.residueChar) π⁻¹) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K.carrier]
        (AlgebraicClosure 𝓀[K.carrier]) := by
    rw [LocalFieldBasics.localArtinMapOfCoeff_frobProj_eq, map_inv, ordHom_isUniformizer K hπ,
      ofAdd_neg, inv_inv]
    simp
  rw [hred, unramifiedQuotientEquiv_frobProj_transport K, hfrob]
  exact residueFrobenius_transport K

/-! ### The assembled local reciprocity map -/

/-- **The local reciprocity map of `K`.**  The transported `LocalFieldBasics` local Artin map,
normalized arithmetically by precomposition with inversion, together with the units and
Frobenius conditions demanded by `Anabelian.LCFT.LocalReciprocityMap`. -/
noncomputable def localReciprocityMap : LocalReciprocityMap K where
  toMonoidHom := reciprocityHom K
  mapsUnits := reciprocityMapsUnits K
  mapsUniformizers := reciprocity_mapsUniformizers K

/-- The underlying homomorphism of the assembled local reciprocity map is the transported local
Artin map precomposed with inversion.  The inversion is forced by the frozen `LocalFieldBasics`
sign convention: see `ordHom_isUniformizer` and the module docstring. -/
theorem localReciprocityMap_toMonoidHom :
    (localReciprocityMap K).toMonoidHom = (artinMap K).comp (invMonoidHom : Kˣ →* Kˣ) := rfl

/-- Pointwise form of `localReciprocityMap_toMonoidHom`. -/
theorem localReciprocityMap_apply (x : Kˣ) :
    (localReciprocityMap K).toMonoidHom x = artinMap K x⁻¹ := rfl

end LCFT
end Anabelian
