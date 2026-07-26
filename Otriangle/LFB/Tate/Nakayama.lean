import Otriangle.LFB.Tate.ClassModule
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Tate--Nakayama low-degree bridges

This file provides group-theoretic interfaces used by the explicit Tate--Nakayama construction.
They are independent of local fields: degree `-2` Tate cohomology with trivial integral
coefficients is identified with the additive abelianization, and every degree-two Tate class is
equipped with a cocycle representative.

## Main results

* `LocalFieldBasics.tateMinusTwoTrivialIsoAbelianization`: identifies
  `Ĥ⁻²(G, ℤ)` with `Additive (Abelianization G)`.
* `LocalFieldBasics.tateMinusTwoTrivialIsoAbelianizationGeneral`: the same identification for a
  group in an arbitrary universe, over an integer coefficient ring.
* `LocalFieldBasics.nakayamaMap`, `LocalFieldBasics.nakayamaMapGeneral`: the explicit Nakayama
  morphism, at integral coefficients and over an integer coefficient ring respectively.
* `LocalFieldBasics.nakayamaDimensionShift`: the two-step connecting morphism attached to a
  degree-two Tate class.
* `LocalFieldBasics.nakayamaDimensionShift_bijective`: bijectivity under the solvable criterion.
* `LocalFieldBasics.nakayamaDimensionShift_bijective_of_restrictionOrder`: the corresponding
  criterion using subgroupwise orders together with a separate generator hypothesis.
* `LocalFieldBasics.nakayamaDimensionShift_bijective_of_restrictionOrder_of_card_le`: the order
  criterion with finite degree-two cardinality bounds and no separate generator hypothesis.

## Coefficients and universes

`nakayamaDimensionShift` and its bijectivity criteria are stated for `{R G : Type u}`, with the
trivial coefficient module `ULift.{u} R`; the coefficient ring is additionally required to be an
`IsIntegerRing` (that is, to carry a ring isomorphism with `ℤ`, as `ℤ` and `ULift.{u} ℤ` do)
exactly where integrality is used.  Instantiating `R := ℤ` at `u = 0` recovers the former
integral statements verbatim.  The degree `-2` comparison and the Nakayama morphism keep their
`Type 0` integral forms, consumed by the naturality layers, next to the universe-polymorphic
`General` forms; `nakayamaMapGeneral_int` identifies the two at `R := ℤ`.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

namespace LocalFieldBasics

universe u

section IntegralMinusTwo

/-!
The degree `-2` comparison identifies Tate cohomology of the trivial *integral* representation
with the abelianization, which is genuinely a `ℤ`-coefficient statement.  The `Type 0` form over
`ℤ` below is the one consumed by the naturality layers; the universe-polymorphic form over an
arbitrary integer coefficient ring is `tateMinusTwoTrivialIsoAbelianizationGeneral`, stated for
the trivial representation on `ULift.{u} R` (which is `ULift.{0} ℤ` at `R := ℤ`).
-/

variable {G : Type} [Group G] [Fintype G]

/-- The low-degree comparison `Ĥ⁻²(G, ℤ) ≃+ Additive (Gᵃᵇ)`.

The equivalence is the composite of the negative Tate/group-homology comparison, transport from
`ULift ℤ` to `ℤ`, the description of first homology for a trivial action, and the right-unit
equivalence for tensor product over `ℤ`. -/
noncomputable def tateMinusTwoTrivialIsoAbelianization :
    ↥(tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2)) ≃+
      Additive (Abelianization G) :=
  ((TateCohomology.isoGroupHomology (-2) 1 (by norm_num)).app
      (Rep.trivial ℤ G (ULift.{0} ℤ))).toLinearEquiv.toAddEquiv |>.trans
    ((groupHomology.mapIso (MulEquiv.refl G) ULift.moduleEquiv
      (by intro g; ext x; rfl) 1).toLinearEquiv.toAddEquiv) |>.trans
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)) |>.trans
    (TensorProduct.rid ℤ (Additive (Abelianization G))).toAddEquiv

end IntegralMinusTwo

section GeneralMinusTwo

/-!
The universe-polymorphic degree `-2` comparison.  Mathlib's `Rep` is single-universe, so for a
group `G : Type u` the integral coefficients have to be a ring in `Type u` carrying an
isomorphism with `ℤ`, i.e. an `IsIntegerRing`; the corresponding trivial module is `ULift.{u} R`.
At `R := ℤ` and `u = 0` this is the trivial representation on `ULift.{0} ℤ` used above.
-/

variable {R G : Type u} [CommRing R] [IsIntegerRing R] [Group G] [Fintype G]

/-- The low-degree comparison `Ĥ⁻²(G, ULift R) ≃+ Additive (Gᵃᵇ)` over an integer coefficient
ring.

The equivalence is the composite of the negative Tate/group-homology comparison, transport from
`ULift R` to `R`, the description of first homology for a trivial action, the chosen
isomorphism `R ≃+* ℤ` on the tensor factor, and the right-unit equivalence for the tensor
product over `ℤ`. -/
noncomputable def tateMinusTwoTrivialIsoAbelianizationGeneral :
    ↥(tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2)) ≃+
      Additive (Abelianization G) :=
  ((TateCohomology.isoGroupHomology (-2) 1 (by norm_num)).app
      (Rep.trivial R G (ULift.{u} R))).toLinearEquiv.toAddEquiv |>.trans
    ((groupHomology.mapIso (MulEquiv.refl G) ULift.moduleEquiv
      (by intro g; ext x; rfl) 1).toLinearEquiv.toAddEquiv) |>.trans
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial R G R)) |>.trans
    (TensorProduct.congr (LinearEquiv.refl ℤ (Additive (Abelianization G)))
      (intRingEquiv R).toAddEquiv.toIntLinearEquiv).toAddEquiv |>.trans
    (TensorProduct.rid ℤ (Additive (Abelianization G))).toAddEquiv

end GeneralMinusTwo

/-! ## Explicit Nakayama cocycle calculations -/

section GenericCoefficients

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The corrected Nakayama cocycle sum `S_c(g) = ∑ h, c(h, g)`.

The argument order agrees with `groupCohomology.mem_cocycles₂_iff`; the reversed order does not
in general define an invariant element. -/
noncomputable def nakayamaCocycleSum (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g : G) : A :=
  ∑ h : G, c (h, g)

/-- The corrected Nakayama cocycle sum is fixed by every element of `G`.

This follows by summing the two-cocycle identity and reindexing the three resulting sums by left
and right multiplication. -/
theorem nakayamaCocycleSum_mem_invariants (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g : G) :
    ∀ x : G, A.ρ x (nakayamaCocycleSum A c g) = nakayamaCocycleSum A c g := by
  intro x
  rw [nakayamaCocycleSum, map_sum]
  calc
    ∑ h : G, A.ρ x (c (h, g)) =
        ∑ h : G, (c (x * h, g) + c (x, h) - c (x, h * g)) := by
      apply Finset.sum_congr rfl
      intro h _
      have hc := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 x h g
      exact (eq_sub_iff_add_eq).2 hc.symm
    _ = (∑ h : G, c (x * h, g)) + (∑ h : G, c (x, h)) -
        (∑ h : G, c (x, h * g)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ h : G, c (h, g)) + (∑ h : G, c (x, h)) -
        (∑ h : G, c (x, h)) := by
      have hleft : (∑ h : G, c (x * h, g)) = ∑ h : G, c (h, g) := by
        simpa using Equiv.sum_comp (Equiv.mulLeft x) (fun h => c (h, g))
      have hright : (∑ h : G, c (x, h * g)) = ∑ h : G, c (x, h) := by
        simpa using Equiv.sum_comp (Equiv.mulRight g) (fun h => c (x, h))
      rw [hleft, hright]
    _ = ∑ h : G, c (h, g) := by abel

/-- The value `S_c(1)` of the Nakayama cocycle sum lies in the range of the norm map. -/
theorem nakayamaCocycleSum_one_mem_normRange (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) :
    ∃ a : A, (Rep.norm A).hom a = nakayamaCocycleSum A c 1 := by
  refine ⟨c (1, 1), ?_⟩
  rw [nakayamaCocycleSum, Rep.norm_apply]
  simp only [Representation.norm, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro h _
  exact (groupCohomology.cocycles₂_map_one_snd c h).symm

/-- The additive defect
`S_c(g₁g₂) - S_c(g₁) - S_c(g₂)` is the norm of `-c(g₁,g₂)`. -/
theorem nakayamaCocycleSum_mul_sub_mem_normRange (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g₁ g₂ : G) :
    ∃ a : A, (Rep.norm A).hom a =
      nakayamaCocycleSum A c (g₁ * g₂) - nakayamaCocycleSum A c g₁ -
        nakayamaCocycleSum A c g₂ := by
  refine ⟨-c (g₁, g₂), ?_⟩
  rw [nakayamaCocycleSum, nakayamaCocycleSum, nakayamaCocycleSum]
  rw [Rep.norm_apply]
  simp only [Representation.norm, LinearMap.sum_apply]
  simp_rw [map_neg, Finset.sum_neg_distrib]
  have hc (h : G) := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 h g₁ g₂
  calc
    -∑ h : G, A.ρ h (c (g₁, g₂)) =
        ∑ h : G, (c (h, g₁ * g₂) - c (h * g₁, g₂) - c (h, g₁)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h _
      calc
        -A.ρ h (c (g₁, g₂)) =
            c (h, g₁ * g₂) - (A.ρ h (c (g₁, g₂)) + c (h, g₁ * g₂)) := by
              abel
        _ = c (h, g₁ * g₂) - (c (h * g₁, g₂) + c (h, g₁)) := by
              rw [hc h]
        _ = c (h, g₁ * g₂) - c (h * g₁, g₂) - c (h, g₁) := by
              abel
    _ = (∑ h : G, c (h, g₁ * g₂)) - (∑ h : G, c (h * g₁, g₂)) -
        (∑ h : G, c (h, g₁)) := by
      simp_rw [Finset.sum_sub_distrib]
    _ = (∑ h : G, c (h, g₁ * g₂)) - (∑ h : G, c (h, g₂)) -
        (∑ h : G, c (h, g₁)) := by
      have hright : (∑ h : G, c (h * g₁, g₂)) = ∑ h : G, c (h, g₂) := by
        simpa using Equiv.sum_comp (Equiv.mulRight g₁) (fun h => c (h, g₂))
      rw [hright]
    _ = (∑ h : G, c (h, g₁ * g₂)) - (∑ h : G, c (h, g₁)) -
        (∑ h : G, c (h, g₂)) := by abel

/-- The generator-level Nakayama map sends `g` to the Tate class of
`S_c(g) = ∑ h, c(h, g)`.  The cocycle sum is invariant, and its unit and multiplicative defects
are norms, so this is an additive homomorphism from `Additive G` to `Ĥ⁰(G, A)`. -/
noncomputable def nakayamaCocycleGeneratorHom (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) :
    Additive G →+ ↥(tateCohomology A 0) := by
  letI : Module R A := A.hV2
  letI : Module R (G → A) :=
    (Rep.TateLowDegree.shortComplexH0 A).X₃.isModule
  let x (g : G) :
      LinearMap.ker (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 A).g) :=
    ⟨nakayamaCocycleSum A c g, by
      rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact nakayamaCocycleSum_mem_invariants A c g⟩
  refine
    { toFun := fun g => Rep.TateLowDegree.tateH0π A (x g.toMul)
      map_zero' := ?_
      map_add' := ?_ }
  · apply (Rep.TateLowDegree.tateH0π_eq_zero_iff A (x 1)).2
    rcases nakayamaCocycleSum_one_mem_normRange A c with ⟨a, ha⟩
    exact ⟨a, ha⟩
  · intro g₁ g₂
    rw [← sub_eq_zero]
    change Rep.TateLowDegree.tateH0π A (x (g₁.toMul * g₂.toMul)) -
        (Rep.TateLowDegree.tateH0π A (x g₁.toMul) +
          Rep.TateLowDegree.tateH0π A (x g₂.toMul)) = 0
    have hmap :
        Rep.TateLowDegree.tateH0π A (x (g₁.toMul * g₂.toMul)) -
            (Rep.TateLowDegree.tateH0π A (x g₁.toMul) +
              Rep.TateLowDegree.tateH0π A (x g₂.toMul)) =
          Rep.TateLowDegree.tateH0π A
            (x (g₁.toMul * g₂.toMul) - x g₁.toMul - x g₂.toMul) := by
      simp only [map_sub]
      abel
    rw [hmap]
    apply (Rep.TateLowDegree.tateH0π_eq_zero_iff A
      (x (g₁.toMul * g₂.toMul) - x g₁.toMul - x g₂.toMul)).2
    rcases nakayamaCocycleSum_mul_sub_mem_normRange A c
      g₁.toMul g₂.toMul with ⟨a, ha⟩
    exact ⟨a, ha⟩

/-- Nakayama's explicit cocycle map factors the generator-level homomorphism through `Gᵃᵇ`.
The factorization uses the universal property of the abelianization, since `Ĥ⁰(G, A)` is an
additive commutative group. -/
noncomputable def nakayamaCocycleMap (A : Rep R G) :
    groupCohomology.cocycles₂ A →
      Additive (Abelianization G) →+ ↥(tateCohomology A 0) :=
  fun c =>
    (Abelianization.lift
      (nakayamaCocycleGeneratorHom A c).toMultiplicative).toAdditive

/-- Summing the two-coboundary `d₁₂ f` in its first argument gives the norm of `f(g)`. -/
theorem nakayamaCoboundarySum_eq_norm (A : Rep R G) (f : G → A) (g : G) :
    (∑ h : G, (groupCohomology.d₁₂ A).hom f (h, g)) =
      (Rep.norm A).hom (f g) := by
  rw [Rep.norm_apply]
  simp only [Representation.norm, LinearMap.sum_apply]
  simp_rw [groupCohomology.d₁₂_hom_apply]
  calc
    ∑ h : G, (A.ρ h (f g) - f (h * g) + f h) =
        (∑ h : G, A.ρ h (f g)) - (∑ h : G, f (h * g)) + (∑ h : G, f h) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ h : G, A.ρ h (f g)) - (∑ h : G, f h) + (∑ h : G, f h) := by
      have hright : (∑ h : G, f (h * g)) = ∑ h : G, f h := by
        simpa using Equiv.sum_comp (Equiv.mulRight g) f
      rw [hright]
    _ = ∑ h : G, A.ρ h (f g) := by abel

/-- The explicit Nakayama cocycle map depends only on the represented class in `H²(G, A)`.

If `c - d` is the coboundary `d₁₂ f`, summing in the first variable gives the norm of `f(g)`;
the difference therefore vanishes after projection to `Ĥ⁰(G, A)`. -/
theorem nakayamaCocycleMap_coboundary (A : Rep R G)
    (c d : groupCohomology.cocycles₂ A)
    (h : groupCohomology.H2π A c = groupCohomology.H2π A d) :
    nakayamaCocycleMap A c = nakayamaCocycleMap A d := by
  rcases (groupCohomology.H2π_eq_iff c d).1 h with ⟨f, hf⟩
  have hgen : nakayamaCocycleGeneratorHom A c =
      nakayamaCocycleGeneratorHom A d := by
    letI : Module R A := A.hV2
    letI : Module R (G → A) :=
      (Rep.TateLowDegree.shortComplexH0 A).X₃.isModule
    let x (e : groupCohomology.cocycles₂ A) (g : G) :
        LinearMap.ker (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 A).g) :=
      ⟨nakayamaCocycleSum A e g, by
        rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
        exact nakayamaCocycleSum_mem_invariants A e g⟩
    ext g
    change Rep.TateLowDegree.tateH0π A (x c g) =
      Rep.TateLowDegree.tateH0π A (x d g)
    rw [← sub_eq_zero, ← map_sub]
    apply (Rep.TateLowDegree.tateH0π_eq_zero_iff A (x c g - x d g)).2
    refine ⟨f g, ?_⟩
    rw [show (x c g - x d g).1 =
        nakayamaCocycleSum A c g - nakayamaCocycleSum A d g by rfl]
    rw [nakayamaCocycleSum, nakayamaCocycleSum, ← Finset.sum_sub_distrib]
    calc
      (Rep.norm A).hom (f g) =
          ∑ a : G, (groupCohomology.d₁₂ A).hom f (a, g) :=
        (nakayamaCoboundarySum_eq_norm A f g).symm
      _ = ∑ a : G, (c (a, g) - d (a, g)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact congrFun hf (a, g)
  simp only [nakayamaCocycleMap, hgen]

end GenericCoefficients

section IntegralNakayamaMap

/-!
The Nakayama morphism combines the generic cocycle calculations with the degree `-2`
comparison.  The `Type 0` form over `ℤ` below is the one consumed by the naturality layers; the
universe-polymorphic form over an arbitrary integer coefficient ring is `nakayamaMapGeneral`.
-/

variable {G : Type} [Group G] [Fintype G]

/-- The explicit Nakayama morphism associated to a degree-two Tate class.

The chosen cocycle representative defines a homomorphism out of the additive abelianization;
precomposition with the low-degree identification
`Ĥ⁻²(G, ℤ) ≃+ Additive (Gᵃᵇ)` gives the required morphism of integral modules. -/
noncomputable def nakayamaMap (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) :
    tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2) ⟶
      tateCohomology A 0 :=
  let f := (nakayamaCocycleMap A (tateH2Representative A u)).comp
    tateMinusTwoTrivialIsoAbelianization.toAddMonoidHom
  ModuleCat.ofHom {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro m x
      convert! f.map_zsmul m x using 1
      · exact congrArg f (int_smul_eq_zsmul _ _ _)
      · exact int_smul_eq_zsmul _ _ _ }

end IntegralNakayamaMap

section GeneralNakayamaMap

/-!
The universe-polymorphic Nakayama morphism and the class-module dimension shift.  Everything
here is stated for `{R G : Type u}`; the coefficient ring is only required to be an
`IsIntegerRing` where integrality is genuinely used, namely for the degree `-2` comparison and
for the class-module acyclicity criteria imported from `Otriangle.LFB.Tate.ClassModule`.
Instantiating `R := ℤ` at `u = 0` recovers the former integral statements verbatim.
-/

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The explicit Nakayama morphism associated to a degree-two Tate class, over an integer
coefficient ring in an arbitrary universe.

The chosen cocycle representative defines a homomorphism out of the additive abelianization;
precomposition with the low-degree identification `Ĥ⁻²(G, ULift R) ≃+ Additive (Gᵃᵇ)` gives the
required morphism of `R`-modules, `R`-linearity being additivity because `R ≃+* ℤ`. -/
noncomputable def nakayamaMapGeneral [IsIntegerRing R] (A : Rep R G)
    (u : ↥(tateCohomology A 2)) :
    tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2) ⟶
      tateCohomology A 0 :=
  let f := (nakayamaCocycleMap A (tateH2Representative A u)).comp
    tateMinusTwoTrivialIsoAbelianizationGeneral.toAddMonoidHom
  ModuleCat.ofHom {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro r x
      change f (r • x) = r • f x
      rw [smul_eq_intRingEquiv_zsmul r x, smul_eq_intRingEquiv_zsmul r (f x)]
      exact f.map_zsmul _ x }

/-! ## Class-module dimension shift -/

/-- The sign-corrected equivariant morphism from the trivial representation on `ULift R` to the
ordinary trivial representation.

The minus sign compensates for the homological convention
`d₁₀(single g a) = g⁻¹ • a - a`; with this convention the two connecting morphisms agree with
the explicit Nakayama formula indexed by `g`, rather than by `g⁻¹`. -/
private noncomputable def trivialULiftToInt (R : Type u) [CommRing R] (G : Type u) [Group G] :
    Rep.trivial R G (ULift.{u} R) ⟶ Rep.trivial R G R :=
  Rep.ofHom ⟨-ULift.moduleEquiv.toLinearMap, by
    intro g
    ext x
    rfl⟩

/-- The two-step dimension-shift morphism attached to a Tate two-class.

It first changes the trivial coefficient from `ULift R` to `R`, then composes the connecting
morphisms of the augmentation sequence and the cocycle-twisted class-module sequence. -/
noncomputable def nakayamaDimensionShift (A : Rep R G)
    (u : ↥(tateCohomology A 2)) :
    tateCohomology (Rep.trivial R G (ULift.{u} R)) (-2) ⟶
      tateCohomology A 0 :=
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  let bridge :
      tateCohomology (groupRingAugmentationShortComplex (R := R) G).X₁ (-2 + 1) ⟶
        tateCohomology (tateClassModuleShortComplex A c).X₃ (-1) :=
    eqToHom (by rfl)
  (tateCohomologyFunctor (-2)).map (trivialULiftToInt R G) ≫
    TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2) ≫ bridge ≫
      TateCohomology.δ (tateClassModuleShortExact A c) (-1)

/-- The class-module dimension shift is bijective when the associated class module is
Tate-acyclic. -/
private theorem nakayamaDimensionShift_bijective_of_classModuleAcyclic (A : Rep R G)
    (u : ↥(tateCohomology A 2))
    (hacyclic : IsTateAcyclic (tateClassModule A (tateH2Representative A u))) :
    Function.Bijective (nakayamaDimensionShift A u) := by
  let f := trivialULiftToInt R G
  have hfinjective : Function.Injective f.hom := by
    intro x y hxy
    change -ULift.moduleEquiv x = -ULift.moduleEquiv y at hxy
    exact ULift.moduleEquiv.injective (neg_injective hxy)
  have hfsurjective : Function.Surjective f.hom := by
    intro y
    refine ⟨((ULift.moduleEquiv (R := R)).symm (-y) : ULift R), ?_⟩
    change -ULift.moduleEquiv (ULift.moduleEquiv.symm (-y)) = y
    simp
  letI : Mono f := (Rep.mono_iff_injective f).2 hfinjective
  letI : Epi f := (Rep.epi_iff_surjective f).2 hfsurjective
  letI : IsIso f := isIso_of_mono_of_epi f
  let tf := (tateCohomologyFunctor (-2)).map f
  letI : IsIso tf := by
    dsimp [tf]
    infer_instance
  letI : IsIso ((tateCohomologyFunctor (-2)).map (trivialULiftToInt R G)) := by
    change IsIso tf
    infer_instance
  let δaug := TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
  have haug2 : IsZero
      (tateCohomology (groupRingAugmentationShortComplex (R := R) G).X₂ (-2)) := by
    change IsZero (tateCohomology (Rep.leftRegular R G) (-2))
    exact isZero_tate_of_isTateAcyclic_top (Rep.leftRegular R G)
      (isTateAcyclic_leftRegular (G := G)) (-2)
  have haug1 : IsZero
      (tateCohomology (groupRingAugmentationShortComplex (R := R) G).X₂ (-2 + 1)) := by
    change IsZero (tateCohomology (Rep.leftRegular R G) (-1))
    exact isZero_tate_of_isTateAcyclic_top (Rep.leftRegular R G)
      (isTateAcyclic_leftRegular (G := G)) (-1)
  letI : Mono δaug :=
    (TateCohomology.exact₃ (groupRingAugmentationShortExact (R := R) G) (-2)).mono_g
      (haug2.eq_of_src _ _)
  letI : Epi δaug :=
    (TateCohomology.exact₁ (groupRingAugmentationShortExact (R := R) G) (-2)).epi_f
      (haug1.eq_of_tgt _ _)
  letI : IsIso δaug := isIso_of_mono_of_epi δaug
  letI : IsIso
      (TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)) := by
    change IsIso δaug
    infer_instance
  let c := (tateH2Representative A u : groupCohomology.cocycles₂ A)
  have hclass : IsTateAcyclic (tateClassModule A c) := by
    simpa [c] using hacyclic
  let δclass := TateCohomology.δ (tateClassModuleShortExact A c) (-1)
  have hclass1 : IsZero
      (tateCohomology (tateClassModuleShortComplex A c).X₂ (-1)) := by
    change IsZero (tateCohomology (tateClassModule A c) (-1))
    exact isZero_tate_of_isTateAcyclic_top (tateClassModule A c) hclass (-1)
  have hclass0 : IsZero
      (tateCohomology (tateClassModuleShortComplex A c).X₂ (-1 + 1)) := by
    change IsZero (tateCohomology (tateClassModule A c) 0)
    exact isZero_tate_of_isTateAcyclic_top (tateClassModule A c) hclass 0
  letI : Mono δclass :=
    (TateCohomology.exact₃ (tateClassModuleShortExact A c) (-1)).mono_g
      (hclass1.eq_of_src _ _)
  letI : Epi δclass :=
    (TateCohomology.exact₁ (tateClassModuleShortExact A c) (-1)).epi_f
      (hclass0.eq_of_tgt _ _)
  letI : IsIso δclass := isIso_of_mono_of_epi δclass
  letI : IsIso (TateCohomology.δ
      (tateClassModuleShortExact A (tateH2Representative A u)) (-1)) := by
    change IsIso δclass
    infer_instance
  let bridge :
      tateCohomology (groupRingAugmentationShortComplex (R := R) G).X₁ (-2 + 1) ⟶
        tateCohomology (tateClassModuleShortComplex A c).X₃ (-1) :=
    eqToHom (by rfl)
  letI : IsIso bridge := by
    dsimp [bridge]
    infer_instance
  have htf : Function.Bijective tf :=
    ⟨(ModuleCat.mono_iff_injective tf).1 inferInstance,
      (ModuleCat.epi_iff_surjective tf).1 inferInstance⟩
  have hδaug : Function.Bijective δaug :=
    ⟨(ModuleCat.mono_iff_injective δaug).1 inferInstance,
      (ModuleCat.epi_iff_surjective δaug).1 inferInstance⟩
  have hbridge : Function.Bijective bridge :=
    ⟨(ModuleCat.mono_iff_injective bridge).1 inferInstance,
      (ModuleCat.epi_iff_surjective bridge).1 inferInstance⟩
  have hδclass : Function.Bijective δclass :=
    ⟨(ModuleCat.mono_iff_injective δclass).1 inferInstance,
      (ModuleCat.epi_iff_surjective δclass).1 inferInstance⟩
  have htotal : Function.Bijective (tf ≫ δaug ≫ bridge ≫ δclass) := by
    change Function.Bijective (fun x => δclass (bridge (δaug (tf x))))
    exact hδclass.comp (hbridge.comp (hδaug.comp htf))
  change Function.Bijective (tf ≫ δaug ≫ bridge ≫ δclass)
  exact htotal

/-- The class-module dimension shift attached to a Tate fundamental class over a solvable group
with additive cyclic-order identifications in degree two is bijective. -/
theorem nakayamaDimensionShift_bijective_of_addEquiv [IsIntegerRing R] [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (↥(tateCohomology (Rep.res H.subtype A) 2) ≃+ ZMod (Fintype.card H)))
    (hu : IsTateFundamentalClass A u) :
    Function.Bijective (nakayamaDimensionShift A u) :=
  nakayamaDimensionShift_bijective_of_classModuleAcyclic A u
    (classModule_isTateAcyclic_of_solvable_of_addEquiv A u h1 h2 hu)

/-- The class-module dimension shift is bijective when every restricted fundamental class has
order equal to the corresponding subgroup cardinality and separately satisfies the generator
condition. -/
theorem nakayamaDimensionShift_bijective_of_restrictionOrder [IsIntegerRing R] [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H)
    (hu : IsTateFundamentalClass A u) :
    Function.Bijective (nakayamaDimensionShift A u) :=
  nakayamaDimensionShift_bijective_of_classModuleAcyclic A u
    (classModule_isTateAcyclic_of_solvable_of_restrictionOrder A u h1 hord hu)

/-- The class-module dimension shift is bijective when exact restricted orders meet finite
degree-two cardinality upper bounds; no separate fundamental-class generator hypothesis is
needed. -/
theorem nakayamaDimensionShift_bijective_of_restrictionOrder_of_card_le
    [IsIntegerRing R] [IsSolvable G] (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H) :
    Function.Bijective (nakayamaDimensionShift A u) :=
  nakayamaDimensionShift_bijective_of_classModuleAcyclic A u
    (classModule_isTateAcyclic_of_solvable_of_restrictionOrder_of_card_le
      A u h1 hfinite hcard hord)

end GeneralNakayamaMap

section IntegralZModNakayama

/-!
The criterion below phrases its degree-two hypothesis as an isomorphism of `ℤ`-modules with
`ZMod (Fintype.card H)`, so, like `classModule_isTateAcyclic_of_solvable`, it stays at `R := ℤ`,
`u := 0`; `nakayamaDimensionShift_bijective_of_addEquiv` is its universe-polymorphic shadow.
-/

variable {G : Type} [Group G] [Fintype G]

/-- The class-module dimension shift attached to a Tate fundamental class over a solvable group
is bijective. -/
theorem nakayamaDimensionShift_bijective [IsSolvable G] (A : Rep ℤ G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (tateCohomology (Rep.res H.subtype A) 2 ≅
        ModuleCat.of ℤ (ZMod (Fintype.card H))))
    (hu : IsTateFundamentalClass A u) :
    Function.Bijective (nakayamaDimensionShift A u) :=
  nakayamaDimensionShift_bijective_of_classModuleAcyclic A u
    (classModule_isTateAcyclic_of_solvable A u h1 h2 hu)

end IntegralZModNakayama

section IntegralComparison

/-!
The universe-polymorphic degree `-2` comparison and Nakayama morphism specialize at `R := ℤ`,
`u := 0` to the integral ones.  The two definitions differ only by the identity transport of the
tensor factor along `RingEquiv.refl ℤ`, so they are equal but not definitionally so.
-/

variable {G : Type} [Group G] [Fintype G]

/-- At integral coefficients the universe-polymorphic degree `-2` comparison is the integral
one. -/
theorem tateMinusTwoTrivialIsoAbelianizationGeneral_int
    (x : ↥(tateCohomology (Rep.trivial ℤ G (ULift.{0} ℤ)) (-2))) :
    tateMinusTwoTrivialIsoAbelianizationGeneral x =
      tateMinusTwoTrivialIsoAbelianization x := by
  have key : ∀ t : TensorProduct ℤ (Additive (Abelianization G)) ℤ,
      (TensorProduct.rid ℤ (Additive (Abelianization G)))
          ((TensorProduct.congr (LinearEquiv.refl ℤ (Additive (Abelianization G)))
            (intRingEquiv ℤ).toAddEquiv.toIntLinearEquiv) t) =
        (TensorProduct.rid ℤ (Additive (Abelianization G))) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  exact key _

/-- At integral coefficients the universe-polymorphic Nakayama morphism is the integral one. -/
theorem nakayamaMapGeneral_int (A : Rep ℤ G) (u : ↥(tateCohomology A 2)) :
    nakayamaMapGeneral A u = nakayamaMap A u := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg _ (tateMinusTwoTrivialIsoAbelianizationGeneral_int x)

end IntegralComparison

end LocalFieldBasics
