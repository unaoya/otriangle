import Otriangle.LFB.Tate.Nakayama

/-!
# Naturality endpoints for the Tate--Nakayama construction

This module provides the degree-minus-two endpoint needed by finite-layer Artin naturality.  A
homomorphism of finite groups acts through the standard abelianization coordinates on Tate
cohomology with trivial integral coefficients.

## Coefficients and universes

The endpoint is available in two shapes.  `tateMinusTwoTrivialMapGeneral` is stated for
`{R G H : Type u}` over an integer coefficient ring, in the abelianization coordinates of
`tateMinusTwoTrivialIsoAbelianizationGeneral`; `tateMinusTwoTrivialMap` keeps the former
`Type 0` integral form, which the naturality layers unfold definitionally.  The two agree at
`R := ℤ` by `tateMinusTwoTrivialMapGeneral_int`.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

section GeneralMinusTwoEndpoint

variable {R G H : Type u} [CommRing R] [IsIntegerRing R]
  [Group G] [Fintype G] [Group H] [Fintype H]

/-- The map on degree-minus-two Tate cohomology with trivial integer coefficients induced in
abelianization coordinates by a homomorphism of finite groups, over an integer coefficient ring
in an arbitrary universe. -/
noncomputable def tateMinusTwoTrivialMapGeneral (f : G →* H) :
    tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2) ⟶
      tateCohomology (Rep.trivial R H (ULift.{u} R)) (-2) := by
  let eG := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := H)
  let m : Additive (Abelianization G) →+ Additive (Abelianization H) :=
    (Abelianization.map f).toAdditive
  let a := eH.symm.toAddMonoidHom.comp (m.comp eG.toAddMonoidHom)
  exact ModuleCat.ofHom {
    toFun := a
    map_add' := a.map_add
    map_smul' := by
      intro r x
      change a (r • x) = r • a x
      rw [smul_eq_intRingEquiv_zsmul r x, smul_eq_intRingEquiv_zsmul r (a x)]
      exact a.map_zsmul _ x }

/-- The degree-minus-two map is exactly `Abelianization.map` under the standard low-degree
comparison, over an integer coefficient ring. -/
@[simp] theorem tateMinusTwoTrivialIsoAbelianizationGeneral_map
    (f : G →* H)
    (x : tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) :
    tateMinusTwoTrivialIsoAbelianizationGeneral
        (tateMinusTwoTrivialMapGeneral f x) =
      (Abelianization.map f).toAdditive
        (tateMinusTwoTrivialIsoAbelianizationGeneral x) := by
  let eG := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := H)
  change eH (eH.symm ((Abelianization.map f).toAdditive (eG x))) = _
  exact eH.apply_symm_apply _

end GeneralMinusTwoEndpoint

section MinusTwoEndpoint

variable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]

/-- The map on degree-minus-two Tate cohomology with trivial integral coefficients induced in
abelianization coordinates by a homomorphism of finite groups. -/
noncomputable def tateMinusTwoTrivialMap (f : G →* H) :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2) ⟶
      tateCohomology (Rep.trivial ℤ H (ULift.{0} ℤ)) (-2) := by
  let eG := tateMinusTwoTrivialIsoAbelianization (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianization (G := H)
  let m : Additive (Abelianization G) →+ Additive (Abelianization H) :=
    (Abelianization.map f).toAdditive
  let a := eH.symm.toAddMonoidHom.comp (m.comp eG.toAddMonoidHom)
  exact ModuleCat.ofHom {
    toFun := a
    map_add' := a.map_add
    map_smul' := by
      intro n x
      convert! a.map_zsmul n x using 1
      · exact congrArg a (int_smul_eq_zsmul _ _ _)
      · exact int_smul_eq_zsmul _ _ _ }

/-- The degree-minus-two map is exactly `Abelianization.map` under the standard low-degree
comparison. -/
@[simp] theorem tateMinusTwoTrivialIsoAbelianization_map
    (f : G →* H)
    (x : tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) :
    tateMinusTwoTrivialIsoAbelianization
        (tateMinusTwoTrivialMap f x) =
      (Abelianization.map f).toAdditive
        (tateMinusTwoTrivialIsoAbelianization x) := by
  let eG := tateMinusTwoTrivialIsoAbelianization (G := G)
  let eH := tateMinusTwoTrivialIsoAbelianization (G := H)
  change eH (eH.symm ((Abelianization.map f).toAdditive (eG x))) = _
  exact eH.apply_symm_apply _

/-- At integral coefficients the universe-polymorphic degree-minus-two endpoint is the integral
one. -/
theorem tateMinusTwoTrivialMapGeneral_int (f : G →* H) :
    tateMinusTwoTrivialMapGeneral (R := ℤ) f = tateMinusTwoTrivialMap f := by
  have hsymm : ∀ y : Additive (Abelianization H),
      (tateMinusTwoTrivialIsoAbelianizationGeneral (R := ℤ) (G := H)).symm y =
        tateMinusTwoTrivialIsoAbelianization.symm y := by
    intro y
    apply tateMinusTwoTrivialIsoAbelianization.injective
    rw [AddEquiv.apply_symm_apply,
      ← tateMinusTwoTrivialIsoAbelianizationGeneral_int,
      AddEquiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change tateMinusTwoTrivialIsoAbelianizationGeneral.symm
      ((Abelianization.map f).toAdditive
        (tateMinusTwoTrivialIsoAbelianizationGeneral x)) =
    tateMinusTwoTrivialIsoAbelianization.symm
      ((Abelianization.map f).toAdditive
        (tateMinusTwoTrivialIsoAbelianization x))
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_int, hsymm]

end MinusTwoEndpoint

end LocalFieldBasics
