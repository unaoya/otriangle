import Otriangle.LCFTImpl.ArtinTransport
import Otriangle.LCFTImpl.GaloisMapComparison
import Otriangle.LCFTImpl.TransferComparison

/-!
# Assembly of the local reciprocity family

This file assembles the full `Anabelian.LCFT.LocalReciprocityFamily.{u}`, at an arbitrary
universe `u`, out of the components proven in the `Otriangle/LCFTImpl` development:

* the per-field local reciprocity map `localReciprocityMap K` of
  `Otriangle/LCFTImpl/ArtinTransport.lean`, whose underlying homomorphism is the transported
  local Artin map precomposed with inversion
  (`localReciprocityMap_toMonoidHom : (localReciprocityMap K).toMonoidHom
    = (artinMap K).comp invMonoidHom`);
* norm naturality of the raw Artin maps, `artinMap_norm_naturality` of
  `Otriangle/LCFTImpl/GaloisMapComparison.lean`;
* the group-theoretic transfer `transferMap E` with its reciprocity square
  `artinMap_transfer_naturality` and its equivalence naturality
  `transferMap_equiv_naturality`, both of `Otriangle/LCFTImpl/TransferComparison.lean`.

## The inversion adaptation

The family's naturality fields are stated for the arithmetically normalized maps
`x ↦ artinMap K x⁻¹`, while the comparison theorems above are stated for the raw `artinMap`.
Since `E.norm` and `E.fieldUnitsMap` are monoid homomorphisms, `map_inv` moves the inversion
across them, so each field follows from the corresponding raw statement evaluated at `x⁻¹`.
The transfer equivalence naturality field mentions no reciprocity map and needs no adaptation.

## Main definitions

* `Anabelian.LCFT.localReciprocityFamilyOfLFB`: the assembled `LocalReciprocityFamily.{u}`.
  (The plain name `localReciprocityFamily` is already taken, in the same namespace, by
  `Otriangle/MonoAnabelian/Package.lean`, which selects a family out of the existence statement
  below; the two are kept distinct so that the downstream `MonoAnabelian` development keeps
  seeing an opaque family.)
* `Anabelian.LCFT.localReciprocityFamily_exists`: existence of the family at any universe.
  This is the declaration formerly stated as a `sorry` in `Otriangle/LCFT.lean`; it is proved
  here and consumed by `Otriangle/MonoAnabelian/Package.lean`.
-/

noncomputable section

namespace Anabelian
namespace LCFT

open OTriangle

universe u

/-- **Norm naturality for the normalized reciprocity maps.**  The inversion built into
`localReciprocityMap` passes through the norm homomorphism by `map_inv`, reducing the statement
to `artinMap_norm_naturality` evaluated at `x⁻¹`. -/
theorem localReciprocityMap_norm_naturality (K L : PointedMixedCharLocalField.{u})
    (E : FiniteExtension K L) :
    (localReciprocityMap K).toMonoidHom.comp E.norm =
      E.abelianizedGaloisMap.comp (localReciprocityMap L).toMonoidHom := by
  ext x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, localReciprocityMap_apply,
    localReciprocityMap_apply, ← map_inv E.norm]
  exact DFunLike.congr_fun (artinMap_norm_naturality E) x⁻¹

/-- **Transfer naturality for the normalized reciprocity maps.**  The inversion built into
`localReciprocityMap` passes through the units inclusion `E.fieldUnitsMap` by `map_inv`,
reducing the statement to `artinMap_transfer_naturality` evaluated at `x⁻¹`. -/
theorem localReciprocityMap_transfer_naturality (K L : PointedMixedCharLocalField.{u})
    (E : FiniteExtension K L) :
    (transferMap E).comp (localReciprocityMap K).toMonoidHom =
      (localReciprocityMap L).toMonoidHom.comp E.fieldUnitsMap := by
  ext x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, localReciprocityMap_apply,
    localReciprocityMap_apply, ← map_inv E.fieldUnitsMap]
  exact DFunLike.congr_fun (artinMap_transfer_naturality E) x⁻¹

/-- **The local reciprocity family.**  The per-field maps are the assembled
`localReciprocityMap`, the transfers are the transported `transferMap`, and the three
naturality fields are the comparison theorems of the `LCFTImpl` development, adapted for the
arithmetic normalization by inversion where the reciprocity map occurs. -/
noncomputable def localReciprocityFamilyOfLFB : LocalReciprocityFamily.{u} where
  map K := localReciprocityMap K
  norm_naturality := localReciprocityMap_norm_naturality
  transferMap _ _ E := transferMap E
  transfer_naturality := localReciprocityMap_transfer_naturality
  transfer_equiv_naturality _ _ _ _ E E' eK eL ΦK ΦL r r' hr hr' heK heL hsq :=
    transferMap_equiv_naturality E E' eK eL ΦK ΦL r r' hr hr' heK heL hsq

/-- **Existence of the family of local reciprocity maps.**  This is the sole existence statement
that `Otriangle/LCFT.lean` reserved as an arithmetic interface assumption; it is discharged here
by the assembled family `localReciprocityFamilyOfLFB`, which is built from the vendored
`LocalFieldBasics` local class field theory.  The declaration lives in this file rather than in
`Otriangle/LCFT.lean` because `Otriangle.LCFTImpl` imports the latter. -/
theorem localReciprocityFamily_exists : Nonempty (LocalReciprocityFamily.{u}) :=
  ⟨localReciprocityFamilyOfLFB⟩

end LCFT
end Anabelian
