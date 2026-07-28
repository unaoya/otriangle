import Otriangle.LFB.Tate.FiniteBockstein
import Otriangle.LFB.GaloisAction.GaloisDeepUnits
import Otriangle.LFB.GaloisAction.ResidueExponent

/-!
# An explicit unramified fundamental class

For a finite unramified extension `U/k`, arithmetic Frobenius gives a coordinate
`Gal(U/k) ≃ ZMod [U : k]`.  Its exponent one-cocycle has full order, and the finite integral
Bockstein sends it injectively to degree-two integral cohomology.  Transport through the
positive-degree Tate comparison, the harmless `ULift` coefficient equivalence, and the valuation
isomorphism produces an explicit class in `Ĥ²(Gal(U/k), Uˣ)` of order `[U : k]`.

This construction does not use the periodic/bar coordinates and does not compare the result with
the invariant-defined class `fundamentalClass`.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Frobenius-normalized cyclic coordinates

The Galois coordinate itself mentions no representation, so the base field may live in any
universe.  Only the cohomological constructions below are tied to a coefficient ring. -/

section GalZMod

variable {k U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Frobenius-normalized cyclic coordinates on the Galois group of an unramified extension.

Proved by combining:
- `residueGalEquiv`, which identifies the Galois group with the residue Galois group;
- `finiteResidueGalZMod`, normalized by arithmetic Frobenius;
- equality of the residue and field degrees for an unramified extension. -/
noncomputable def unramifiedGalZMod
    (hU : IsUnramifiedLocalExt k U) :
    (U ≃ₐ[k] U) ≃* Multiplicative (ZMod (Module.finrank k U)) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  exact (residueGalEquiv k U hU).trans
    ((finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])).trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hU).toAddEquiv))

/-- The unramified Galois coordinate sends arithmetic Frobenius to exponent one.

Proved by combining:
- `residueGalEquiv_arithFrobenius`;
- `finiteResidueGalZMod_frobenius`;
- the degree equality supplied by `IsUnramifiedLocalExt`. -/
theorem unramifiedGalZMod_frobenius
    (hU : IsUnramifiedLocalExt k U) :
    unramifiedGalZMod hU (arithFrobenius k U hU) =
      Multiplicative.ofAdd (1 : ZMod (Module.finrank k U)) := by
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  change Module.finrank 𝓀[k] 𝓀[U] = Module.finrank k U at hU
  rw [unramifiedGalZMod, MulEquiv.trans_apply,
    residueGalEquiv_arithFrobenius,
    MulEquiv.trans_apply, finiteResidueGalZMod_frobenius]
  simp

end GalZMod

variable {k U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The exponent-one cocycle obtained from Frobenius-normalized cyclic coordinates.

Proved by combining:
- `unramifiedGalZMod` as a multiplicative equivalence;
- the conversion between `Multiplicative (ZMod n)` and `ZMod n`;
- commutativity of addition in `ZMod n`. -/
noncomputable def unramifiedExponentCocycle
    (hU : IsUnramifiedLocalExt k U) :
    groupCohomology.cocycles₁
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ZMod (Module.finrank k U))) := by
  refine ⟨fun σ => Multiplicative.toAdd (unramifiedGalZMod hU σ), ?_⟩
  rw [groupCohomology.mem_cocycles₁_iff]
  intro σ τ
  change Multiplicative.toAdd (unramifiedGalZMod hU (σ * τ)) =
    Multiplicative.toAdd (unramifiedGalZMod hU τ) +
      Multiplicative.toAdd (unramifiedGalZMod hU σ)
  rw [map_mul]
  exact add_comm _ _

/-- The exponent cocycle evaluates to one on arithmetic Frobenius.

Proved by combining:
- `unramifiedGalZMod_frobenius`;
- the definitional conversion from `Multiplicative` to its additive source. -/
theorem unramifiedExponentCocycle_frobenius
    (hU : IsUnramifiedLocalExt k U) :
    unramifiedExponentCocycle hU (arithFrobenius k U hU) =
      (1 : ZMod (Module.finrank k U)) := by
  change Multiplicative.toAdd
    (unramifiedGalZMod hU (arithFrobenius k U hU)) = 1
  rw [unramifiedGalZMod_frobenius]
  rfl

/-- The degree-one cohomology class of the exponent cocycle has full order `[U : k]`.

Proved by combining:
- `groupCohomology.H1IsoOfIsTrivial`, identifying degree one with additive homomorphisms;
- `unramifiedExponentCocycle_frobenius`, which gives the value one;
- `addOrderOf_addHom_toZMod_of_apply_eq_one`. -/
theorem addOrderOf_unramifiedExponentClass
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (groupCohomology.H1π _ (unramifiedExponentCocycle hU)) =
      Module.finrank k U := by
  let A := Rep.trivial ℤ (U ≃ₐ[k] U) (ZMod (Module.finrank k U))
  let x := groupCohomology.H1π A (unramifiedExponentCocycle hU)
  let e := groupCohomology.H1IsoOfIsTrivial A
  have heval :
      e.hom x (Additive.ofMul (arithFrobenius k U hU)) = 1 := by
    dsimp only [e, x, A]
    rw [groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
    exact unramifiedExponentCocycle_frobenius hU
  calc
    addOrderOf x = addOrderOf (e.hom x) :=
      (e.toLinearEquiv.toAddEquiv.addOrderOf_eq x).symm
    _ = Module.finrank k U :=
      addOrderOf_addHom_toZMod_of_apply_eq_one
        (e.hom x) (Additive.ofMul (arithFrobenius k U hU)) heval

/-- The canonical representation isomorphism between integral coefficients and their `ULift`.

Proved by combining:
- `ULift.moduleEquiv`;
- triviality of both group actions;
- the inverse identities of the module equivalence. -/
noncomputable def trivialIntULiftIso (G : Type) [Group G] :
    Rep.trivial ℤ G ℤ ≅ Rep.trivial ℤ G (ULift.{0} ℤ) where
  hom := Rep.ofHom ⟨ULift.moduleEquiv.symm.toLinearMap, by
    intro g
    rfl⟩
  inv := Rep.ofHom ⟨ULift.moduleEquiv.toLinearMap, by
    intro g
    rfl⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp

/-- The integral degree-two Bockstein of the unramified exponent cocycle.

Proved by combining:
- `unramifiedExponentCocycle`;
- positivity of the finite extension degree;
- `finiteBocksteinClass`. -/
noncomputable def unramifiedBocksteinGroupClass
    (hU : IsUnramifiedLocalExt k U) :
    ↥(groupCohomology.H2 (Rep.trivial ℤ (U ≃ₐ[k] U) ℤ)) := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  exact finiteBocksteinClass (U ≃ₐ[k] U) (Module.finrank k U)
    (unramifiedExponentCocycle hU)

/-- The unramified integral Bockstein class has full order `[U : k]`.

Proved by combining:
- `finiteBocksteinClass_addOrderOf`;
- `addOrderOf_unramifiedExponentClass`;
- positivity of the finite extension degree. -/
theorem addOrderOf_unramifiedBocksteinGroupClass
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (unramifiedBocksteinGroupClass hU) = Module.finrank k U := by
  letI : NeZero (Module.finrank k U) := ⟨Module.finrank_pos.ne'⟩
  change addOrderOf (finiteBocksteinClass (U ≃ₐ[k] U) (Module.finrank k U)
    (unramifiedExponentCocycle hU)) = Module.finrank k U
  rw [finiteBocksteinClass_addOrderOf, addOrderOf_unramifiedExponentClass]

/-- The unramified Bockstein class transported to Tate cohomology with `ULift ℤ` coefficients.

Proved by combining:
- `TateCohomology.isoGroupCohomology` in positive degree two;
- `unramifiedBocksteinGroupClass`;
- functoriality along `trivialIntULiftIso`. -/
noncomputable def unramifiedBocksteinIntegralClass
    (hU : IsUnramifiedLocalExt k U) :
    ↥(tateCohomology
      (Rep.trivial ℤ (U ≃ₐ[k] U) (ULift.{0} ℤ)) 2) :=
  ((tateCohomologyFunctor 2).mapIso (trivialIntULiftIso (U ≃ₐ[k] U))).hom
    ((TateCohomology.isoGroupCohomology 2).inv.app _
      (unramifiedBocksteinGroupClass hU))

/-- The transported integral Tate class retains full order `[U : k]`.

Proved by combining:
- order preservation by the inverse of `TateCohomology.isoGroupCohomology`;
- order preservation by the image of `trivialIntULiftIso`;
- `addOrderOf_unramifiedBocksteinGroupClass`. -/
theorem addOrderOf_unramifiedBocksteinIntegralClass
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (unramifiedBocksteinIntegralClass hU) = Module.finrank k U := by
  change addOrderOf
    (((tateCohomologyFunctor 2).mapIso (trivialIntULiftIso (U ≃ₐ[k] U))).hom
      ((TateCohomology.isoGroupCohomology 2).inv.app _
        (unramifiedBocksteinGroupClass hU))) = Module.finrank k U
  calc
    _ = addOrderOf ((TateCohomology.isoGroupCohomology 2).inv.app _
        (unramifiedBocksteinGroupClass hU)) :=
      (((tateCohomologyFunctor 2).mapIso
        (trivialIntULiftIso (U ≃ₐ[k] U))).toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = addOrderOf (unramifiedBocksteinGroupClass hU) :=
      (((TateCohomology.isoGroupCohomology 2).app _).symm.toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = Module.finrank k U := addOrderOf_unramifiedBocksteinGroupClass hU

/-- The explicit Frobenius-normalized unramified fundamental class in `Ĥ²(Gal(U/k), Uˣ)`.

Proved by combining:
- `unramifiedBocksteinIntegralClass`;
- the canonical valuation isomorphism `tateUnitsOrdIso` in degree two. -/
noncomputable def explicitUnramifiedFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] U]
    [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U) :
    ↥(tateCohomology (galUnits k U) 2) :=
  (tateUnitsOrdIso p hU 2).inv (unramifiedBocksteinIntegralClass hU)

/-- The explicit unramified fundamental class has additive order exactly `[U : k]`.

Proved by combining:
- order preservation by the inverse of `tateUnitsOrdIso`;
- `addOrderOf_unramifiedBocksteinIntegralClass`. -/
theorem addOrderOf_explicitUnramifiedFundamentalClass
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] U]
    [IsScalarTower ℚ_[p] k U]
    [FiniteDimensional ℚ_[p] U] [ValuativeExtension ℚ_[p] U]
    (hU : IsUnramifiedLocalExt k U) :
    addOrderOf (explicitUnramifiedFundamentalClass p hU) = Module.finrank k U := by
  change addOrderOf
    ((tateUnitsOrdIso p hU 2).inv (unramifiedBocksteinIntegralClass hU)) =
      Module.finrank k U
  calc
    _ = addOrderOf (unramifiedBocksteinIntegralClass hU) :=
      ((tateUnitsOrdIso p hU 2).symm.toLinearEquiv.toAddEquiv.addOrderOf_eq _)
    _ = Module.finrank k U := addOrderOf_unramifiedBocksteinIntegralClass hU

end LocalFieldBasics
