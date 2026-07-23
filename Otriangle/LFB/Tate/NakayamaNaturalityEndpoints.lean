import Otriangle.LFB.Tate.Nakayama

/-!
# Naturality endpoints for the Tate--Nakayama construction

This module provides the degree-minus-two endpoint needed by finite-layer Artin naturality.  A
homomorphism of finite groups acts through the standard abelianization coordinates on Tate
cohomology with trivial integral coefficients.

This file stays over `ℤ` at `Type 0`: it is stated against the trivial *integral*
representation and `tateMinusTwoTrivialIsoAbelianization`, which are fixed at integral
coefficients.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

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

end MinusTwoEndpoint

end LocalFieldBasics
