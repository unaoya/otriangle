import Otriangle.LFB.Tate.TateLowDegree
import Otriangle.LFB.Tate.TateDeltaLowDegree
import Otriangle.LFB.Tate.LeftRegularTate
import Otriangle.LFB.Tate.TateTransport
import Otriangle.LFB.Tate.Corestriction
import Otriangle.LFB.Auxiliary.GroupTheoryAux
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Class modules: augmentation and Tate acyclicity

This file begins the class-module dimension-shifting infrastructure. It constructs the
group-ring augmentation sequence and records the subgroupwise notion of Tate acyclicity. For
finite cyclic groups, two consecutive vanishing degrees imply Tate acyclicity by the two-periodic
Tate complex.

## Main results

- `IsIntegerRing`: a coefficient ring equipped with a chosen isomorphism with `ℤ`, the setting
  of the genuinely integral statements below (instances: `ℤ` and `ULift.{u} ℤ`).
- `groupRingAugmentationShortExact`: the sequence `0 → I_G → ℤ[G] → ℤ → 0` is short exact.
- `IsTateAcyclic`: every finite-subgroup restriction has zero Tate cohomology in every degree.
- `invariants_shortExact_of_H1_isZero`: subgroup invariants preserve a short exact sequence when
  the degree-one obstruction of the left term vanishes.
- `regularTensor_invariants_iso`: corrected regular-tensor invariants over a quotient group.
- `isTateAcyclic_regularTensor_invariants`: acyclicity of those corrected quotient invariants.
- `isTateAcyclic_of_two_consecutive`: the two-consecutive-degree criterion for finite cyclic
  groups.
- `tateClassModuleShortExact`: the cocycle-twisted extension `0 → A → C_c → I_G → 0`.
- `classModule_connecting_generator`: its connecting map sends the augmentation generator to the
  restricted Tate class.
- `classModule_H1_H2_isZero`: a fundamental class gives degree-one and degree-two vanishing for
  the class module.
- `classModule_H1_H2_isZero_of_restrictionOrder`: the same vanishing from exact restricted orders
  together with the fundamental-class generator condition, but without degree-two cyclic
  identifications.
- `IsTateFundamentalClass.of_restrictionOrder_of_card_le`: exact restricted orders and matching
  degree-two cardinality bounds imply the fundamental-class generator condition.
- `classModule_H1_H2_isZero_of_restrictionOrder_of_card_le`: the order criterion with no separate
  generator hypothesis.
- `classModule_isTateAcyclic_of_solvable_of_restrictionOrder`: the resulting solvable-group Tate
  acyclicity criterion.
- `tateH2Representative`: a cocycle representative of a degree-two Tate class.
- `tateRes2`: restriction of a degree-two Tate class to a finite subgroup.

## Coefficients and universes

Unless a section says otherwise, everything is stated for `{R G : Type u} [CommRing R]` with
representations in `Rep R G`, so the machinery applies to groups in any universe (take
`R := ULift.{u} ℤ`).  Instantiating `R := ℤ` at `u = 0` recovers the former integral statements
verbatim.

The genuinely integral statements are not stated over an arbitrary `R`, but over a coefficient
ring carrying a chosen isomorphism with the integers, recorded by the class `IsIntegerRing`,
whose instances are `ℤ` and `ULift.{u} ℤ`.  This concerns the section
`IntegralClassModuleTail`: `additiveHomToInt_eq_zero`, the vanishing of `H¹(K, R)` it implies,
the `ZMod`-divisibility criterion `card_dvd_of_generator`, and everything downstream of them
(`augmentationConnectingGenerator_spans`, the `classModule_H1_H2_*` and
`classModule_isTateAcyclic_*` family).  These statements are false over a general `R`.

Two blocks stay at `Type 0` with `R := ℤ`, each marked by its own section:

- `IntegerUntwist` / `IntegerRegularTensorIso`: exchanging the module structure carried by a
  representation for the canonical `Module ℤ` structure of its additive group
  (`leftRegularTensorUntwistIso`, `regularTensor_invariants_iso`).  The general-coefficient
  acyclicity chain uses `leftRegularTensorUntwistIsoLike` instead and is unaffected.
- `IntegralZModCoefficients`: `classModule_H1_H2_isZero` and
  `classModule_isTateAcyclic_of_solvable`, whose degree-two hypothesis is an isomorphism of
  `ℤ`-modules with `ZMod (Fintype.card H)`.  A general integer coefficient ring carries no
  canonical module structure on `ZMod n`, so the `_of_addEquiv` variants state the same criteria
  with an additive isomorphism instead; those hold over any `IsIntegerRing`.
-/

open CategoryTheory Rep Rep.TateLowDegree
open CategoryTheory.Limits

noncomputable section

namespace LocalFieldBasics

universe u v w

section IntegerCoefficientRing

/-- A commutative ring equipped with a chosen ring isomorphism to `ℤ`.

Mathlib's `Rep`, `groupCohomology` and `tateCohomology` are single-universe: the coefficient
ring and the group must live in the same universe.  A statement about integral coefficients for
a group `G : Type u` therefore has to be phrased over a coefficient ring in `Type u`, and this
class records exactly the data making such a ring "the integers".  The two intended instances
are `ℤ` itself (for `u = 0`) and `ULift.{u} ℤ`. -/
class IsIntegerRing (R : Type u) [CommRing R] where
  /-- The chosen ring isomorphism with the integers. -/
  toIntRingEquiv : R ≃+* ℤ

instance : IsIntegerRing ℤ := ⟨RingEquiv.refl ℤ⟩

instance : IsIntegerRing (ULift.{u} ℤ) := ⟨ULift.ringEquiv⟩

variable (R : Type u) [CommRing R] [IsIntegerRing R]

/-- The chosen ring isomorphism of an integer coefficient ring with `ℤ`. -/
abbrev intRingEquiv : R ≃+* ℤ := IsIntegerRing.toIntRingEquiv

variable {R}

/-- Every element of an integer coefficient ring is the integer cast of its image in `ℤ`. -/
theorem intCast_intRingEquiv (r : R) : ((intRingEquiv R r : ℤ) : R) = r := by
  apply (intRingEquiv R).injective
  rw [map_intCast, Int.cast_id]

/-- Scalar multiplication over an integer coefficient ring is the integral one, transported
along the chosen isomorphism. -/
theorem smul_eq_intRingEquiv_zsmul {M : Type v} [AddCommGroup M] [Module R M] (r : R) (x : M) :
    r • x = intRingEquiv R r • x := by
  conv_lhs => rw [← intCast_intRingEquiv r]
  exact Int.cast_smul_eq_zsmul R _ x

end IntegerCoefficientRing

section TateDegreeTwo

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Choose a two-cocycle representing `u : Ĥ²(G, A)`.

The subtype records that the ordinary-cohomology quotient map sends the chosen cocycle to the
class obtained from `u` through the positive-degree Tate/group-cohomology comparison. -/
noncomputable def tateH2Representative (A : Rep R G)
    (u : ↥(tateCohomology A 2)) :
    { c : groupCohomology.cocycles₂ A //
      groupCohomology.H2π A c =
        (TateCohomology.isoGroupCohomology (G := G) 2).hom.app A u } := by
  let target := (TateCohomology.isoGroupCohomology (G := G) 2).hom.app A u
  have hsurj : Function.Surjective (groupCohomology.H2π A) :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H2π A)).mp (by infer_instance)
  exact ⟨Classical.choose (hsurj target), Classical.choose_spec (hsurj target)⟩

/-- Restriction from `Ĥ²(G, A)` to `Ĥ²(H, Resᴴ A)` for a finite subgroup `H ≤ G`. -/
noncomputable def tateRes2 (A : Rep R G) (H : Subgroup G) [Fintype H] :
    ↥(tateCohomology A 2) →+ ↥(tateCohomology (Rep.res H.subtype A) 2) :=
  ((TateCohomology.isoGroupCohomology
      (R := R) (G := H) 2).inv.app (Rep.res H.subtype A)).hom.toAddHom.comp <|
    ((groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A).hom.toAddHom.comp <|
      ((TateCohomology.isoGroupCohomology
        (R := R) (G := G) 2).hom.app A).hom.toAddHom

end TateDegreeTwo

section GroupRingSection

variable {R : Type u} [CommRing R]

/-- The augmentation morphism from the left-regular representation to the trivial
rank-one representation. -/
private noncomputable def groupRingAugmentation (G : Type u) [Group G] :
    Rep.leftRegular R G ⟶ Rep.trivial R G R :=
  Rep.leftRegularHom _ 1

/-- The augmentation ideal of the group ring, equipped with its left-regular action. -/
noncomputable def groupRingAugmentationIdeal (G : Type u) [Group G] : Rep R G :=
  kernel (groupRingAugmentation G)

/-- The categorical kernel inclusion of the augmentation ideal. -/
private noncomputable abbrev groupRingAugmentationIdealι (G : Type u) [Group G] :
    groupRingAugmentationIdeal G ⟶ Rep.leftRegular R G :=
  kernel.ι (groupRingAugmentation G)

/-- The group-ring augmentation complex `0 → I_G → R[G] → R → 0` in
`Rep R G`. -/
noncomputable def groupRingAugmentationShortComplex (G : Type u) [Group G] :
    ShortComplex (Rep R G) :=
  ShortComplex.mk (kernel.ι (groupRingAugmentation G)) (groupRingAugmentation G)
    (kernel.condition _)

/-- The group-ring augmentation complex is short exact.

Proved by combining:
- the universal kernel short complex for the augmentation morphism;
- surjectivity of augmentation, witnessed by the group-ring element supported at `1`. -/
theorem groupRingAugmentationShortExact (G : Type u) [Group G] :
    (groupRingAugmentationShortComplex (R := R) G).ShortExact := by
  let f := groupRingAugmentation (R := R) G
  have hf : Function.Surjective f.hom := by
    intro z
    change R at z
    refine ⟨MonoidAlgebra.single (1 : G) z, ?_⟩
    simp [f, groupRingAugmentation]
  letI : Epi f := (Rep.epi_iff_surjective f).2 hf
  change (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact
  exact {
    exact := ShortComplex.exact_kernel f
    mono_f := inferInstance
    epi_g := inferInstance }

/-- A representation is Tate-acyclic if all of its restrictions to finite subgroups have
vanishing Tate cohomology in every integral degree. -/
def IsTateAcyclic {G : Type u} [Group G] (M : Rep R G) : Prop :=
  ∀ (H : Subgroup G) [Fintype H] (n : ℤ),
    IsZero (tateCohomology (Rep.res H.subtype M) n)

/-- Tate acyclicity evaluated at the top subgroup gives ambient Tate vanishing. -/
theorem isZero_tate_of_isTateAcyclic_top
    {G : Type u} [Group G] [Fintype G] (M : Rep R G)
    (hM : IsTateAcyclic M) (n : ℤ) :
    IsZero (tateCohomology M n) := by
  letI : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  exact (hM ⊤ n).of_iso (tateIsoResTop M n).symm

/-- Tate acyclicity transports backward across compatible group and coefficient equivalences. -/
private theorem isTateAcyclic_of_mulEquiv
    {G G' : Type u} [Group G] [Fintype G] [Group G'] [Fintype G']
    (A : Rep R G) (B : Rep R G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[R] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x))
    (hB : IsTateAcyclic B) : IsTateAcyclic A := by
  intro H _ n
  let H' : Subgroup G' := H.map eG.toMonoidHom
  letI : Fintype H' := Fintype.ofFinite _
  let eH : H ≃* H' := eG.subgroupMap H
  have heH : ∀ h x,
      eM ((Rep.res H.subtype A).ρ h x) =
        (Rep.res H'.subtype B).ρ (eH h) (eM x) := by
    intro h x
    exact he h x
  exact (hB H' n).of_iso
    (tateIsoOfMulEquiv (Rep.res H.subtype A) (Rep.res H'.subtype B)
      eH eM heH n)

/-- Restricting through a subgroup and then through one of its subgroups agrees, up to transport
along the canonical subgroup-map equivalence, with one ambient restriction. -/
private noncomputable def tateIsoResSubgroupMap
    {G : Type u} [Group G] [Fintype G] (M : Rep R G)
    (H : Subgroup G) [Fintype H] (K : Subgroup H) [Fintype K]
    [Fintype (K.map H.subtype)] (n : ℤ) :
    tateCohomology (Rep.res K.subtype (Rep.res H.subtype M)) n ≅
      tateCohomology (Rep.res (K.map H.subtype).subtype M) n :=
  tateIsoOfMulEquiv (Rep.res K.subtype (Rep.res H.subtype M))
    (Rep.res (K.map H.subtype).subtype M)
    (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective)
    (LinearEquiv.refl R M.V) (by intro k x; rfl) n

/-- In a short exact sequence of representations, every element of the middle term killed by the
right map has a preimage under the left map. The coefficient ring is kept general to avoid the
non-definitional integral-module diamond when forgetting an integral representation. -/
private theorem repShortExactPreimage {H : Type u} [Group H]
    (S : ShortComplex (Rep R H)) (hS : S.ShortExact) (x : S.X₂)
    (hx : S.g.hom x = 0) : ∃ y : S.X₁, S.f.hom y = x := by
  have hrange : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
    (hS.exact.map (forget₂ (Rep R H) (ModuleCat R))).moduleCat_range_eq_ker
  have hxker : x ∈ LinearMap.ker S.g.hom.toLinearMap := hx
  rw [← hrange] at hxker
  exact hxker

/-- Applying restriction to a finite normal subgroup and then taking invariants preserves a short
exact sequence when the first Tate cohomology of the left term vanishes. -/
theorem invariants_shortExact_of_H1_isZero
    {G : Type u} [Group G] [Fintype G]
    (S : ShortComplex (Rep R G)) (N : Subgroup G) [N.Normal] [Fintype N]
    (hS : S.ShortExact)
    (hH1 : IsZero (tateCohomology (Rep.res N.subtype S.X₁) 1)) :
    (S.map (Rep.resFunctor N.subtype ⋙ Rep.invariantsFunctor R N)).ShortExact := by
  let X := S.map (Rep.resFunctor N.subtype)
  let Y := S.map (Rep.resFunctor N.subtype ⋙ Rep.invariantsFunctor R N)
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have hf : Function.Injective S.f.hom := (Rep.mono_iff_injective S.f).1 inferInstance
  have hg : Function.Surjective S.g.hom := (Rep.epi_iff_surjective S.g).1 inferInstance
  letI : Mono ((Rep.resFunctor N.subtype).map S.f) :=
    (Rep.mono_iff_injective _).2 hf
  letI : Epi ((Rep.resFunctor N.subtype).map S.g) :=
    (Rep.epi_iff_surjective _).2 hg
  have hX : X.ShortExact := hS.map (Rep.resFunctor N.subtype)
  have hYexact : Y.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : S.g.hom x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := repShortExactPreimage S hS x.1 hx'
    refine ⟨⟨y, ?_⟩, ?_⟩
    · intro n
      apply hf
      change S.f.hom (S.X₁.ρ n y) = S.f.hom y
      rw [Rep.hom_comm_apply, hy]
      exact x.2 n
    · apply Subtype.ext
      exact hy
  letI : Mono Y.f := (ModuleCat.mono_iff_injective _).2 (by
    intro x y hxy
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hxy)
  have hH1' : IsZero (groupCohomology X.X₁ 1) := by
    exact hH1.of_iso
      ((TateCohomology.isoGroupCohomology (G := N) 1).app X.X₁).symm
  have hsurj : Function.Surjective Y.g := by
    intro z
    let z' : (Rep.invariantsFunctor R N).obj X.X₃ := z
    have hLES := groupCohomology.mapShortComplex₃_exact hX (i := 0) (j := 1) rfl
    rw [ShortComplex.moduleCat_exact_iff] at hLES
    let z0 := (groupCohomology.H0Iso X.X₃).inv z'
    letI : Subsingleton (groupCohomology X.X₁ 1) :=
      ModuleCat.isZero_iff_subsingleton.mp hH1'
    have hz0' : groupCohomology.δ hX 0 1 rfl z0 = 0 := Subsingleton.elim _ _
    have hz0 : (groupCohomology.mapShortComplex₃ hX rfl).g z0 = 0 := hz0'
    obtain ⟨y0, hy0⟩ := hLES z0 hz0
    let y0' : groupCohomology X.X₂ 0 := y0
    refine ⟨(groupCohomology.H0Iso X.X₂).hom y0', ?_⟩
    have hy0' : groupCohomology.map (MonoidHom.id N) X.g 0 y0' = z0 := by
      rw [← groupCohomology.functor_map]
      exact hy0
    have hnat := groupCohomology.map_id_comp_H0Iso_hom_apply X.g y0'
    have hEq : (Rep.invariantsFunctor R N).map X.g
        ((groupCohomology.H0Iso X.X₂).hom y0') = z' := by
      calc
        _ = (groupCohomology.H0Iso X.X₃).hom
            (groupCohomology.map (MonoidHom.id N) X.g 0 y0') := hnat.symm
        _ = (groupCohomology.H0Iso X.X₃).hom z0 := congrArg _ hy0'
        _ = z' := by simp [z0]
    apply Subtype.ext
    exact congrArg Subtype.val hEq
  letI : Epi Y.g := (ModuleCat.epi_iff_surjective _).2 hsurj
  exact { exact := hYexact, mono_f := inferInstance, epi_g := inferInstance }

/-- Passing to a quotient representation on normal-subgroup invariants preserves zero
morphisms. -/
private noncomputable instance quotientToInvariantsFunctorPreservesZero
    {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    (Rep.quotientToInvariantsFunctor R N).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext
    rfl

/-- The quotient representation on normal-subgroup invariants inherits the short exactness of
the underlying invariant modules. -/
private theorem quotientToInvariants_shortExact_of_H1_isZero
    {G : Type u} [Group G] [Fintype G]
    (S : ShortComplex (Rep R G)) (N : Subgroup G) [N.Normal] [Fintype N]
    (hS : S.ShortExact)
    (hH1 : IsZero (tateCohomology (Rep.res N.subtype S.X₁) 1)) :
    (S.map (Rep.quotientToInvariantsFunctor R N)).ShortExact := by
  letI quotientRepModule (X : Rep R (G ⧸ N)) : Module R X := X.hV2
  let Q := S.map (Rep.quotientToInvariantsFunctor R N)
  let Y := S.map (Rep.resFunctor N.subtype ⋙ Rep.invariantsFunctor R N)
  have hY : Y.ShortExact := invariants_shortExact_of_H1_isZero S N hS hH1
  have hYexact := hY.exact
  rw [ShortComplex.moduleCat_exact_iff] at hYexact
  have hQexact : Q.Exact :=
    (forget₂ _ (ModuleCat R)).reflects_exact_of_faithful Q <|
      (ShortComplex.moduleCat_exact_iff _).2 (by
        intro x hx
        let xY : Y.X₂ := ⟨x.1, x.2⟩
        have hxY : Y.g xY = 0 := by
          apply Subtype.ext
          exact congrArg Subtype.val hx
        obtain ⟨y, hy⟩ := hYexact xY hxY
        refine ⟨⟨y.1, y.2⟩, ?_⟩
        apply Subtype.ext
        exact congrArg Subtype.val hy)
  have hQmono : Mono Q.f := (Rep.mono_iff_injective Q.f).2 (by
    intro x y hxy
    apply Subtype.ext
    have hxyY : Y.f (⟨x.1, x.2⟩ : Y.X₁) = Y.f ⟨y.1, y.2⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val hxy
    exact congrArg Subtype.val
      ((ModuleCat.mono_iff_injective Y.f).1 hY.mono_f hxyY))
  have hQepi : Epi Q.g := (Rep.epi_iff_surjective Q.g).2 (by
    intro z
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective Y.g).1 hY.epi_g
      (⟨z.1, z.2⟩ : Y.X₃)
    refine ⟨⟨y.1, y.2⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val hy)
  exact { exact := hQexact, mono_f := hQmono, epi_g := hQepi }
end GroupRingSection

/-! ## Restriction of the left-regular representation -/

section LeftRegularRestriction

variable {R G : Type u} [CommRing R] [Group G]

/-- The right-coset space used to index the left `K`-orbits of `G`. -/
private abbrev rightCosetIndex (K : Subgroup G) :=
  Quotient (QuotientGroup.rightRel K)

/-- A cofan exhibiting the free `K`-representation on the right cosets as copies of the
left-regular representation of `K`. -/
private noncomputable abbrev regularFreeCofan (K : Subgroup G) :
    Cofan (fun _ : rightCosetIndex K => Rep.leftRegular R K) where
  pt := Rep.free R K (rightCosetIndex K)
  ι := Discrete.natTrans fun q =>
    (Rep.leftRegularHomEquiv (Rep.free R K (rightCosetIndex K))).symm
      (Finsupp.single q.as (MonoidAlgebra.single 1 1))

/-- The free representation cofan satisfies the coproduct universal property. -/
private noncomputable def regularFreeCofanIsColimit (K : Subgroup G) :
    IsColimit (regularFreeCofan (R := R) K) := by
  unfold regularFreeCofan
  refine Cofan.IsColimit.mk _
    (fun t => Rep.freeLift R K t.pt fun q =>
      (t.inj q).hom (MonoidAlgebra.single 1 1)) ?_ ?_
  · intro t q
    letI : Module R t.pt := t.pt.hV2
    apply (Rep.leftRegularHomEquiv t.pt).injective
    change (Rep.freeLift R K t.pt (fun q =>
        (t.inj q).hom (MonoidAlgebra.single 1 1))).hom
      (((Rep.leftRegularHomEquiv (Rep.free R K (rightCosetIndex K))).symm
        (Finsupp.single q (MonoidAlgebra.single 1 1))).hom
          (MonoidAlgebra.single 1 1)) =
      (t.inj q).hom (MonoidAlgebra.single 1 1)
    rw [Rep.leftRegularHomEquiv_symm_single]
    change Representation.freeLift t.pt.ρ (fun q =>
      (t.inj q).hom (MonoidAlgebra.single 1 1))
        ((Rep.free R K (rightCosetIndex K)).ρ 1
          (Finsupp.single q (MonoidAlgebra.single 1 1))) = _
    simp
  · intro t m h
    letI : Module R t.pt := t.pt.hV2
    change Rep.free R K (rightCosetIndex K) ⟶ t.pt at m
    apply Rep.free_ext
    intro q
    have hq := congrArg
      (fun f : Rep.leftRegular R K ⟶ t.pt =>
        f.hom (MonoidAlgebra.single 1 1)) (h q)
    change m.hom
      (((Rep.leftRegularHomEquiv (Rep.free R K (rightCosetIndex K))).symm
        (Finsupp.single q (MonoidAlgebra.single 1 1))).hom
          (MonoidAlgebra.single 1 1)) = _ at hq
    rw [Rep.leftRegularHomEquiv_symm_single] at hq
    change m.hom (Finsupp.single q (MonoidAlgebra.single 1 1)) =
      Representation.freeLift t.pt.ρ (fun q =>
        (t.inj q).hom (MonoidAlgebra.single 1 1))
          (Finsupp.single q (MonoidAlgebra.single 1 1))
    rw [Representation.freeLift_single_single]
    have hρfree : (Rep.free R K (rightCosetIndex K)).ρ (1 : K) = LinearMap.id :=
      map_one _
    rw [hρfree] at hq
    change m.hom (Finsupp.single q (MonoidAlgebra.single 1 1)) = _ at hq
    have hρt : t.pt.ρ (1 : K) = LinearMap.id := map_one _
    rw [hρt]
    rw [show LinearMap.id ((t.inj q).hom (MonoidAlgebra.single 1 1)) =
      (t.inj q).hom (MonoidAlgebra.single 1 1) by rfl]
    exact hq.trans
      (@one_smul R t.pt inferInstance t.pt.hV2.toMulAction _).symm

/-- The chosen categorical coproduct of left-regular representations is the concrete free
representation on the same index type. -/
private noncomputable def coproductRegularIsoFree (K : Subgroup G) :
    (∐ fun _ : rightCosetIndex K => Rep.leftRegular R K) ≅
      Rep.free R K (rightCosetIndex K) :=
  (colimit.isColimit (Discrete.functor
    (fun _ : rightCosetIndex K => Rep.leftRegular R K))).coconePointUniqueUpToIso
      (regularFreeCofanIsColimit K)

/-- The `K`-coordinate of `g` relative to the chosen representative of its right coset. -/
private noncomputable def rightCosetCoordinate (K : Subgroup G) (g : G) : K :=
  ⟨g * (Quotient.out (Quotient.mk'' g : rightCosetIndex K))⁻¹,
    (QuotientGroup.rightRel_apply).1
      (Quotient.exact (Quotient.out_eq (Quotient.mk'' g : rightCosetIndex K)))⟩

/-- Every element of `G` is uniquely a right-coset representative multiplied on the left by an
element of `K`. -/
private noncomputable def rightCosetEquiv (K : Subgroup G) :
    G ≃ rightCosetIndex K × K where
  toFun g := (Quotient.mk'' g, rightCosetCoordinate K g)
  invFun p := p.2.1 * Quotient.out p.1
  left_inv g := by
    change (g * (Quotient.out (Quotient.mk'' g : rightCosetIndex K))⁻¹) *
      Quotient.out (Quotient.mk'' g : rightCosetIndex K) = g
    group
  right_inv p := by
    let hq :
        (Quotient.mk'' (p.2.1 * Quotient.out p.1) : rightCosetIndex K) = p.1 := by
      calc
        Quotient.mk'' (p.2.1 * Quotient.out p.1) =
            (Quotient.mk'' (Quotient.out p.1) : rightCosetIndex K) := by
          apply Quotient.sound
          change (QuotientGroup.rightRel K)
            (p.2.1 * Quotient.out p.1) (Quotient.out p.1)
          rw [QuotientGroup.rightRel_apply]
          simp [mul_inv_rev, K.inv_mem p.2.2]
        _ = p.1 := Quotient.out_eq p.1
    apply Prod.ext
    · exact hq
    · apply Subtype.ext
      change (p.2.1 * Quotient.out p.1) *
        (Quotient.out
          (Quotient.mk'' (p.2.1 * Quotient.out p.1) : rightCosetIndex K))⁻¹ = p.2.1
      rw [congrArg Quotient.out hq]
      group

/-- Left multiplication by `K` fixes the right-coset coordinate and left-multiplies the
corresponding `K`-coordinate. -/
private theorem rightCosetEquiv_smul (K : Subgroup G) (k : K) (g : G) :
    rightCosetEquiv K (k.1 * g) =
      ((rightCosetEquiv K g).1, k * (rightCosetEquiv K g).2) := by
  apply Prod.ext
  · change (Quotient.mk'' (k.1 * g) : rightCosetIndex K) = Quotient.mk'' g
    apply Quotient.sound
    change (QuotientGroup.rightRel K) (k.1 * g) g
    rw [QuotientGroup.rightRel_apply]
    simp [mul_inv_rev, K.inv_mem k.2]
  · apply Subtype.ext
    let hq :
        (Quotient.mk'' (k.1 * g) : rightCosetIndex K) = Quotient.mk'' g := by
      apply Quotient.sound
      change (QuotientGroup.rightRel K) (k.1 * g) g
      rw [QuotientGroup.rightRel_apply]
      simp [mul_inv_rev, K.inv_mem k.2]
    change (k.1 * g) *
      (Quotient.out (Quotient.mk'' (k.1 * g) : rightCosetIndex K))⁻¹ =
        k.1 * (g * (Quotient.out (Quotient.mk'' g : rightCosetIndex K))⁻¹)
    rw [congrArg Quotient.out hq]
    group

/-- Reindexing the group-ring basis by right coset and subgroup coordinate. -/
private noncomputable def rightCosetLinearEquiv (K : Subgroup G) :
    MonoidAlgebra R G ≃ₗ[R] rightCosetIndex K →₀ MonoidAlgebra R K :=
  (MonoidAlgebra.coeffLinearEquiv R).trans <|
    (Finsupp.domLCongr (R := R) (M := R) (rightCosetEquiv K)).trans <|
      (Finsupp.curryLinearEquiv R).trans <|
        Finsupp.lcongr (Equiv.refl (rightCosetIndex K))
          (MonoidAlgebra.coeffLinearEquiv R).symm

/-- The right-coset reindexing sends a group-ring basis vector to its two coordinates. -/
private theorem rightCosetLinearEquiv_single (K : Subgroup G) (g : G) (r : R) :
    rightCosetLinearEquiv K (MonoidAlgebra.single g r) =
      Finsupp.single (Quotient.mk'' g : rightCosetIndex K)
        (MonoidAlgebra.single (rightCosetCoordinate K g) r) := by
  simp [rightCosetLinearEquiv, rightCosetEquiv]

/-- The right-coset linear equivalence intertwines the restricted left action with the free
left `K`-action. -/
private noncomputable def resLeftRegularEquivFree (K : Subgroup G) :
    (Rep.res K.subtype (Rep.leftRegular R G)).ρ.Equiv
      (Rep.free R K (rightCosetIndex K)).ρ :=
  Representation.Equiv.mk (rightCosetLinearEquiv K) fun k => by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_comp, Function.comp_apply]
    induction x using MonoidAlgebra.induction_on with
    | hM g =>
        rw [show (Rep.res K.subtype (Rep.leftRegular R G)).ρ k
            (MonoidAlgebra.of R G g) =
          MonoidAlgebra.of R G (k.1 * g) by simp]
        simp only [MonoidAlgebra.of_apply]
        change rightCosetLinearEquiv K (MonoidAlgebra.single (k.1 * g) 1) =
          (Rep.free R K (rightCosetIndex K)).ρ k
            (rightCosetLinearEquiv K (MonoidAlgebra.single g 1))
        rw [rightCosetLinearEquiv_single, rightCosetLinearEquiv_single,
          Representation.free_single_single]
        have hq := congrArg Prod.fst (rightCosetEquiv_smul K k g)
        have hc := congrArg Prod.snd (rightCosetEquiv_smul K k g)
        change (Quotient.mk'' (k.1 * g) : rightCosetIndex K) = Quotient.mk'' g at hq
        change rightCosetCoordinate K (k.1 * g) =
          k * rightCosetCoordinate K g at hc
        rw [hq, hc]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]

/-- The restricted left-regular representation is the free `K`-representation on the right
cosets of `K` in `G`. -/
private noncomputable def resLeftRegularIsoFree (K : Subgroup G) :
    Rep.res K.subtype (Rep.leftRegular R G) ≅
      Rep.free R K (rightCosetIndex K) :=
  Rep.mkIso (resLeftRegularEquivFree K)

/-- As a `K`-representation, `R[G]` is the direct sum of one copy of `R[K]` for every
right coset of `K` in `G`. -/
noncomputable def res_leftRegular_iso (K : Subgroup G) [Fintype K] :
    Rep.res K.subtype (Rep.leftRegular R G) ≅
      ∐ (fun _ : Quotient (QuotientGroup.rightRel K) => Rep.leftRegular R K) :=
  resLeftRegularIsoFree K ≪≫ (coproductRegularIsoFree K).symm

end LeftRegularRestriction

/-! ## Tate acyclicity of the left-regular representation -/

section LeftRegularAcyclicity

variable {R G : Type u} [CommRing R] [Group G]

/-- The trivial rank-one representation of the bottom subgroup. -/
private noncomputable abbrev bottomTrivial : Rep R (⊥ : Subgroup G) :=
  Rep.trivial R (⊥ : Subgroup G) R

/-- Over the bottom subgroup, the left-regular representation is the trivial rank-one
representation. -/
private noncomputable def leftRegularBottomIsoTrivial :
    Rep.leftRegular R (⊥ : Subgroup G) ≅ bottomTrivial (R := R) (G := G) :=
  Rep.ofMulActionSubsingletonIsoTrivial R (⊥ : Subgroup G) (⊥ : Subgroup G)

/-- Functions on `G` identify with the underlying module of the representation coinduced from
the bottom subgroup. -/
private noncomputable def funLinearEquivCoindBottom :
    (G → R) ≃ₗ[R]
      Representation.coindV (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G)).ρ where
  toFun f := ⟨f, by
    rintro ⟨g, hg⟩ h
    simp only [Subgroup.mem_bot] at hg
    subst g
    simp⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient function, reindexed by inversion, identifies the group ring with the module
coinduced from the bottom subgroup. -/
private noncomputable def leftRegularCoindBottomLinearEquiv [Fintype G] :
    MonoidAlgebra R G ≃ₗ[R]
      Representation.coindV (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G)).ρ :=
  (MonoidAlgebra.coeffLinearEquiv R).trans <|
    (Finsupp.linearEquivFunOnFinite R R G).trans <|
      (LinearEquiv.funCongrLeft R R (Equiv.inv G)).trans <|
        funLinearEquivCoindBottom (G := G)

/-- Evaluation of the group-ring/coinduction equivalence is the coefficient at the inverse. -/
private theorem leftRegularCoindBottomLinearEquiv_apply [Fintype G]
    (x : MonoidAlgebra R G) (g : G) :
    (leftRegularCoindBottomLinearEquiv (G := G) x).1 g = x.coeff g⁻¹ := by
  rfl

/-- The left-regular representation is coinduced from the trivial representation of
the bottom subgroup. -/
private noncomputable def leftRegularIsoCoindBottom [Fintype G] :
    Rep.leftRegular R G ≅
      Rep.coind (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G)) :=
  Rep.mkIso <| Representation.Equiv.mk leftRegularCoindBottomLinearEquiv fun h => by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    change (leftRegularCoindBottomLinearEquiv (G := G)
      ((Rep.leftRegular R G).ρ h x)).1 g =
        (leftRegularCoindBottomLinearEquiv (G := G) x).1 (g * h)
    rw [leftRegularCoindBottomLinearEquiv_apply,
      leftRegularCoindBottomLinearEquiv_apply]
    induction x using MonoidAlgebra.induction_on with
    | hM a =>
        by_cases ha : g⁻¹ = h * a
        · have ha' : h⁻¹ * g⁻¹ = a := by rw [ha]; group
          simp [ha]
        · have ha' : h⁻¹ * g⁻¹ ≠ a := by
            intro ha'
            apply ha
            calc
              g⁻¹ = h * (h⁻¹ * g⁻¹) := by group
              _ = h * a := by rw [ha']
          simp [ha, ha']
    | hadd x y hx hy =>
        rw [map_add]
        change (((Rep.leftRegular R G).ρ h) x).coeff g⁻¹ +
          (((Rep.leftRegular R G).ρ h) y).coeff g⁻¹ =
            x.coeff (g * h)⁻¹ + y.coeff (g * h)⁻¹
        rw [hx, hy]
    | hsmul r x hx =>
        rw [map_smul, MonoidAlgebra.coeff_smul_apply,
          MonoidAlgebra.coeff_smul_apply, hx]

/-- The trivial module of the bottom subgroup has zero Tate cohomology in every degree. -/
private theorem isZero_tate_bottomTrivial (n : ℤ) :
    IsZero (tateCohomology (bottomTrivial (R := R) (G := G)) n) := by
  letI : CommGroup (⊥ : Subgroup G) := IsCyclic.commGroup
  have hg : ∀ x : (⊥ : Subgroup G), x ∈ Subgroup.zpowers (1 : (⊥ : Subgroup G)) := by
    intro x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x
    exact Subgroup.mem_zpowers 1
  have hregular : IsZero (tateCohomology (Rep.leftRegular R (⊥ : Subgroup G)) n) := by
    by_cases hn : n = 0
    · subst n
      exact LeftRegularTate.isZero_tateH0_leftRegular (R := R) 1 hg
    · exact Rep.TateLowDegree.isZero_tate_of_forall_pos
        (A := Rep.leftRegular R (⊥ : Subgroup G))
        (1 : (⊥ : Subgroup G)) hg
        (fun m _ => LeftRegularTate.isZero_tate_leftRegular
          (G := (⊥ : Subgroup G)) (R := R) 1 hg m) n hn
  exact hregular.of_iso
    ((tateCohomologyFunctor n).mapIso (leftRegularBottomIsoTrivial (G := G))).symm

/-- Positive-degree group cohomology of the trivial bottom-subgroup module vanishes. -/
private theorem isZero_groupCohomology_bottomTrivial (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (bottomTrivial (R := R) (G := G)) n) := by
  exact (isZero_tate_bottomTrivial (R := R) (G := G) n).of_iso
    ((TateCohomology.isoGroupCohomology (R := R)
      (G := (⊥ : Subgroup G)) n).app (bottomTrivial (R := R) (G := G))).symm

/-- Positive-degree group homology of the trivial bottom-subgroup module vanishes. -/
private theorem isZero_groupHomology_bottomTrivial (n : ℕ) [NeZero n] :
    IsZero (groupHomology (bottomTrivial (R := R) (G := G)) n) := by
  exact (isZero_tate_bottomTrivial (R := R) (G := G) (-(n + 1))).of_iso
    ((TateCohomology.isoGroupHomology (R := R)
      (G := (⊥ : Subgroup G)) (-(n + 1)) n rfl).app
      (bottomTrivial (R := R) (G := G))).symm

variable [Fintype G]

/-- Positive Tate cohomology of the left-regular representation vanishes by cohomological
Shapiro. -/
private theorem isZero_tate_leftRegular_pos (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (Rep.leftRegular R G) n) := by
  have hbottom := isZero_groupCohomology_bottomTrivial (R := R) (G := G) n
  have hcoind : IsZero (groupCohomology
      (Rep.coind (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G))) n) :=
    hbottom.of_iso (groupCohomology.coindIso (bottomTrivial (R := R) (G := G)) n)
  have hregular : IsZero (groupCohomology (Rep.leftRegular R G) n) :=
    hcoind.of_iso ((groupCohomology.functor R G n).mapIso
      (leftRegularIsoCoindBottom (G := G)))
  exact hregular.of_iso
    ((TateCohomology.isoGroupCohomology (R := R) (G := G) n).app
      (Rep.leftRegular R G))

/-- Tate cohomology below degree `-1` of the left-regular representation vanishes by
homological Shapiro and the finite-index induction/coinduction isomorphism. -/
private theorem isZero_tate_leftRegular_neg (n : ℕ) [NeZero n] :
    IsZero (tateCohomology (Rep.leftRegular R G) (-(n + 1))) := by
  letI := Classical.decEq G
  letI := Classical.decRel (QuotientGroup.rightRel (⊥ : Subgroup G))
  have hbottom := isZero_groupHomology_bottomTrivial (R := R) (G := G) n
  have hind : IsZero (groupHomology
      (Rep.ind (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G))) n) :=
    hbottom.of_iso (groupHomology.indIso (⊥ : Subgroup G)
      (bottomTrivial (R := R) (G := G)) n)
  have hcoind : IsZero (groupHomology
      (Rep.coind (⊥ : Subgroup G).subtype (bottomTrivial (R := R) (G := G))) n) :=
    hind.of_iso ((groupHomology.functor R G n).mapIso
      (Rep.indCoindIso (bottomTrivial (R := R) (G := G)))).symm
  have hregular : IsZero (groupHomology (Rep.leftRegular R G) n) :=
    hcoind.of_iso ((groupHomology.functor R G n).mapIso
      (leftRegularIsoCoindBottom (G := G)))
  exact hregular.of_iso
    ((TateCohomology.isoGroupHomology (R := R) (G := G)
      (-(n + 1)) n rfl).app (Rep.leftRegular R G))

/-- Degree-zero Tate cohomology of the left-regular representation vanishes: every invariant
group-ring element is the norm of its coefficient at `1`. -/
private theorem isZero_tateH0_leftRegular_general :
    IsZero (tateCohomology (Rep.leftRegular R G) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (Rep.leftRegular R G) 0, y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (Rep.leftRegular R G))).1 inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateH0π_eq_zero_iff (Rep.leftRegular R G) x).2 ?_
  have hxinv : (x.1 : MonoidAlgebra R G) ∈
      (Rep.leftRegular R G).ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  refine ⟨MonoidAlgebra.single 1 (x.1.coeff 1), ?_⟩
  change ((Rep.leftRegular R G).norm).hom
    (MonoidAlgebra.single 1 (x.1.coeff 1)) = x.1
  rw [Rep.norm_apply]
  rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff]
  intro g
  have hcoeff := congrArg (fun z : MonoidAlgebra R G => z.coeff g) (hxinv g)
  rw [Representation.norm, LinearMap.sum_apply]
  change (∑ h : G, (Rep.leftRegular R G).ρ h
    (MonoidAlgebra.single 1 (x.1.coeff 1))).coeff g = x.1.coeff g
  simpa [Representation.ofMulAction_single] using hcoeff

/-- Degree-minus-one Tate cohomology of the left-regular representation vanishes because the
kernel of the norm is the augmentation submodule, hence the image of `d₁₀`. -/
private theorem isZero_tateHm1_leftRegular_general :
    IsZero (tateCohomology (Rep.leftRegular R G) (-1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (Rep.leftRegular R G) (-1), y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateHm1π (Rep.leftRegular R G))).1 inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateHm1π_eq_zero_iff (Rep.leftRegular R G) x).2 ?_
  rw [Rep.TateLowDegree.tateHm1_range_eq_coinvariantsKer,
    Representation.FiniteCyclicGroup.coinvariantsKer_leftRegular_eq_ker,
    ← Representation.ker_leftRegular_norm_eq]
  exact x.2

/-- The left-regular representation of a finite group has zero Tate cohomology in every integral
degree. -/
private theorem isZero_tate_leftRegular_general (n : ℤ) :
    IsZero (tateCohomology (Rep.leftRegular R G) n) := by
  cases n with
  | ofNat n =>
      cases n with
      | zero => exact isZero_tateH0_leftRegular_general (G := G)
      | succ n =>
          letI : NeZero (n + 1) := ⟨by omega⟩
          exact isZero_tate_leftRegular_pos (G := G) (n + 1)
  | negSucc n =>
      cases n with
      | zero => exact isZero_tateHm1_leftRegular_general (G := G)
      | succ n =>
          letI : NeZero (n + 1) := ⟨by omega⟩
          exact isZero_tate_leftRegular_neg (G := G) (n + 1)

/-- A finite biproduct of zero objects in a preadditive category is zero. -/
private theorem isZero_biproduct_of_isZero
    {J : Type u} [Finite J] {C : Type v} [Category.{w} C] [Preadditive C]
    [HasFiniteBiproducts C] (f : J → C) (hf : ∀ j, IsZero (f j)) :
    IsZero (⨁ f) := by
  letI := Fintype.ofFinite J
  constructor
  · intro Y
    refine ⟨{ default := 0, uniq := fun g => ?_ }⟩
    apply biproduct.hom_ext'
    intro j
    exact (hf j).eq_of_src _ _
  · intro Y
    refine ⟨{ default := 0, uniq := fun g => ?_ }⟩
    apply biproduct.hom_ext
    intro j
    exact (hf j).eq_of_tgt _ _

/-- Every Tate group of the restriction of `R[G]` to a finite subgroup is zero. -/
private theorem isZero_tate_res_leftRegular (K : Subgroup G) [Fintype K] (n : ℤ) :
    IsZero (tateCohomology (Rep.res K.subtype (Rep.leftRegular R G)) n) := by
  letI : (tateCohomologyFunctor (R := R) (G := K) n).Additive := by
    change (tateComplexFunctor R K ⋙
      HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).Additive
    infer_instance
  letI : (tateCohomologyFunctor (R := R) (G := K) n).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  letI : PreservesFiniteBiproducts
      (tateCohomologyFunctor (R := R) (G := K) n) :=
    Functor.preservesFiniteBiproductsOfAdditive _
  letI : HasBiproduct
      (fun _ : Quotient (QuotientGroup.rightRel K) => Rep.leftRegular R K) :=
    HasBiproduct.of_hasCoproduct _
  letI : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _
  let m := Fintype.card (Quotient (QuotientGroup.rightRel K))
  let eJ : Quotient (QuotientGroup.rightRel K) ≃ Fin m := Fintype.equivFin _
  letI : HasBiproduct (fun _ : Fin m => Rep.leftRegular R K) :=
    HasBiproduct.of_hasCoproduct _
  have hsum : IsZero (⨁ (fun _ : Fin m =>
      tateCohomology (Rep.leftRegular R K) n)) :=
    isZero_biproduct_of_isZero _
      (fun _ => isZero_tate_leftRegular_general (G := K) n)
  have hmapBip : IsZero (tateCohomology
      (⨁ (fun _ : Fin m => Rep.leftRegular R K)) n) :=
    hsum.of_iso ((tateCohomologyFunctor (R := R) (G := K) n).mapBiproduct
      (fun _ : Fin m => Rep.leftRegular R K))
  have hmapFin : IsZero (tateCohomology
      (∐ (fun _ : Fin m => Rep.leftRegular R K)) n) :=
    hmapBip.of_iso ((tateCohomologyFunctor (R := R) (G := K) n).mapIso
      (biproduct.isoCoproduct
        (fun _ : Fin m => Rep.leftRegular R K))).symm
  have hmap : IsZero (tateCohomology
      (∐ (fun _ : Quotient (QuotientGroup.rightRel K) => Rep.leftRegular R K)) n) :=
    hmapFin.of_iso ((tateCohomologyFunctor (R := R) (G := K) n).mapIso
      (Sigma.whiskerEquiv
        (f := fun _ : Quotient (QuotientGroup.rightRel K) => Rep.leftRegular R K)
        (g := fun _ : Fin m => Rep.leftRegular R K) eJ (fun _ => Iso.refl _)))
  exact hmap.of_iso ((tateCohomologyFunctor n).mapIso
    (res_leftRegular_iso (G := G) K))

/-- The left-regular representation of a finite group is Tate-acyclic after restriction
to every subgroup. -/
theorem isTateAcyclic_leftRegular :
    IsTateAcyclic (Rep.leftRegular R G) := by
  intro K _ n
  exact isZero_tate_res_leftRegular (G := G) K n

end LeftRegularAcyclicity

open MonoidalCategory

variable {k G : Type u} [CommRing k] [Group G]

/-- The trivial representation using the module structure carried by `M`. -/
private noncomputable abbrev trivialLike (M : Rep k G) : Rep k G :=
  Rep.trivial k G M.V

private noncomputable def tensorFinsuppEquiv (M : Rep k G) :
    TensorProduct k (Rep.leftRegular k G).V M ≃ₗ[k] (G →₀ M) := by
  letI := Classical.decEq G
  let ecoeff : (Rep.leftRegular k G).V ≃ₗ[k] (G →₀ k) :=
    MonoidAlgebra.coeffLinearEquiv k
  exact (TensorProduct.congr ecoeff (LinearEquiv.refl k M)).trans <|
    (TensorProduct.finsuppLeft k k k M G).trans <|
      Finsupp.lcongr (Equiv.refl G) (TensorProduct.lid k M)

private noncomputable def finsuppUntwistHom (M : Rep k G) :
    (G →₀ M) →ₗ[k] (G →₀ M) :=
  (Finsupp.lsum k) fun g => (Finsupp.lsingle g).comp (M.ρ g⁻¹)

private noncomputable def finsuppTwistHom (M : Rep k G) :
    (G →₀ M) →ₗ[k] (G →₀ M) :=
  (Finsupp.lsum k) fun g => (Finsupp.lsingle g).comp (M.ρ g)

private theorem finsuppUntwistHom_single (M : Rep k G) (g : G) (m : M) :
    finsuppUntwistHom M (Finsupp.single g m) =
      Finsupp.single g (M.ρ g⁻¹ m) := by
  simp [finsuppUntwistHom]

private theorem finsuppTwistHom_single (M : Rep k G) (g : G) (m : M) :
    finsuppTwistHom M (Finsupp.single g m) =
      Finsupp.single g (M.ρ g m) := by
  simp [finsuppTwistHom]

private noncomputable def finsuppUntwistEquiv (M : Rep k G) :
    (G →₀ M) ≃ₗ[k] (G →₀ M) :=
  LinearEquiv.ofLinear (finsuppUntwistHom M) (finsuppTwistHom M)
    (Finsupp.lhom_ext' fun g => by
      ext m
      simp [finsuppUntwistHom_single, finsuppTwistHom_single])
    (Finsupp.lhom_ext' fun g => by
      ext m
      simp [finsuppUntwistHom_single, finsuppTwistHom_single])

private noncomputable def tensorUntwistLinearEquiv (M : Rep k G) :
    TensorProduct k (Rep.leftRegular k G).V M ≃ₗ[k]
      TensorProduct k (Rep.leftRegular k G).V (trivialLike M) :=
  (tensorFinsuppEquiv M).trans <| (finsuppUntwistEquiv M).trans <|
    (tensorFinsuppEquiv (trivialLike M)).symm

private theorem tensorFinsuppEquiv_single_tmul (M : Rep k G)
    (g : G) (r : k) (m : M) :
    tensorFinsuppEquiv M (MonoidAlgebra.single g r ⊗ₜ[k] m) =
      Finsupp.single g (r • m) := by
  simp [tensorFinsuppEquiv, TensorProduct.finsuppLeft_apply_tmul]

private theorem tensorUntwistLinearEquiv_single_tmul (M : Rep k G)
    (g : G) (r : k) (m : M) :
    tensorUntwistLinearEquiv M (MonoidAlgebra.single g r ⊗ₜ[k] m) =
      MonoidAlgebra.single g r ⊗ₜ[k] M.ρ g⁻¹ m := by
  apply (tensorFinsuppEquiv (trivialLike M)).injective
  dsimp [tensorUntwistLinearEquiv, finsuppUntwistEquiv]
  rw [LinearEquiv.apply_symm_apply]
  change finsuppUntwistHom M
      (tensorFinsuppEquiv M (MonoidAlgebra.single g r ⊗ₜ[k] m)) =
    tensorFinsuppEquiv (trivialLike M)
      (MonoidAlgebra.single g r ⊗ₜ[k] M.ρ g⁻¹ m)
  rw [tensorFinsuppEquiv_single_tmul, tensorFinsuppEquiv_single_tmul,
    finsuppUntwistHom_single, map_smul]

private theorem tensorUntwistLinearEquiv_comm (M : Rep k G) (x : G) :
    (tensorUntwistLinearEquiv M).toLinearMap.comp
        ((Rep.leftRegular k G).ρ.tprod M.ρ x) =
      ((Rep.leftRegular k G).ρ.tprod (trivialLike M).ρ x).comp
        (tensorUntwistLinearEquiv M).toLinearMap := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.coe_comp, Function.comp_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
      induction a using MonoidAlgebra.induction_on with
      | hM g =>
          simp only [Representation.tprod_apply, TensorProduct.map_tmul,
            Representation.ofMulAction_single, MonoidAlgebra.of_apply]
          change tensorUntwistLinearEquiv M
              (MonoidAlgebra.single (x * g) 1 ⊗ₜ[k] M.ρ x m) =
            TensorProduct.map ((Rep.leftRegular k G).ρ x)
              ((trivialLike M).ρ x)
              (tensorUntwistLinearEquiv M
                (MonoidAlgebra.single g 1 ⊗ₜ[k] m))
          rw [tensorUntwistLinearEquiv_single_tmul,
            tensorUntwistLinearEquiv_single_tmul]
          simp [mul_inv_rev]
      | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | hsmul r a ha =>
          rw [← TensorProduct.smul_tmul']
          simpa only [map_smul] using congrArg (r • ·) ha
  | add z w hz hw => simp only [map_add, hz, hw]

private noncomputable def leftRegularTensorUntwistEquiv (M : Rep k G) :
    ((Rep.leftRegular k G).ρ.tprod M.ρ).Equiv
      ((Rep.leftRegular k G).ρ.tprod (trivialLike M).ρ) :=
  Representation.Equiv.mk (tensorUntwistLinearEquiv M)
    (tensorUntwistLinearEquiv_comm M)

private noncomputable def leftRegularTensorUntwistIsoLike (M : Rep k G) :
    Rep.leftRegular k G ⊗ M ≅ Rep.leftRegular k G ⊗ trivialLike M :=
  Rep.mkIso (leftRegularTensorUntwistEquiv M)

private noncomputable def repIsoOfEquiv {A B : Rep k G} (e : A.ρ.Equiv B.ρ) : A ≅ B where
  hom := ConcreteCategory.ofHom e.toIntertwiningMap
  inv := ConcreteCategory.ofHom e.symm.toIntertwiningMap
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    exact e.symm_apply_apply
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    exact e.apply_symm_apply

section IntegerUntwist

/-!
The declarations of this section are genuinely `ℤ`-specific: they exchange the carried module
structure of an integral representation for the canonical integral module structure of its
additive group, which has no analogue over a general coefficient ring.  They therefore stay at
`Type 0`; the general-coefficient acyclicity chain below uses `leftRegularTensorUntwistIsoLike`
instead.
-/

variable {G : Type} [Group G]

private structure IntStdCarrier (M : Rep ℤ G) where
  val : M.V

private def intStdCarrierEquiv (M : Rep ℤ G) : IntStdCarrier M ≃ M.V where
  toFun := IntStdCarrier.val
  invFun := IntStdCarrier.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance intStdCarrierAddCommGroup (M : Rep ℤ G) :
    AddCommGroup (IntStdCarrier M) := (intStdCarrierEquiv M).addCommGroup

private instance intStdCarrierModule (M : Rep ℤ G) : Module ℤ (IntStdCarrier M) :=
  AddCommGroup.toIntModule (IntStdCarrier M)

private noncomputable def trivialStd (M : Rep ℤ G) : Rep ℤ G :=
  Rep.trivial ℤ G (IntStdCarrier M)

/-- The identity equivalence changes the integral module structure carried by `M` to the
canonical integral module structure of its additive group. -/
private noncomputable def trivialLikeIsoTrivialStd (M : Rep ℤ G) :
    trivialLike M ≅ trivialStd M :=
  by
    let ae : M.V ≃+ IntStdCarrier M :=
      { toFun := IntStdCarrier.mk
        invFun := IntStdCarrier.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let le := @AddEquiv.toIntLinearEquiv M.V (IntStdCarrier M) M.hV1
      (intStdCarrierAddCommGroup M) M.hV2 (intStdCarrierModule M) ae
    let e : @Representation.Equiv ℤ G M.V (IntStdCarrier M) _ _
        M.hV1.toAddCommMonoid (intStdCarrierAddCommGroup M).toAddCommMonoid
        M.hV2 (intStdCarrierModule M) (trivialLike M).ρ
        (trivialStd M).ρ :=
      @Representation.Equiv.mk ℤ G M.V (IntStdCarrier M) _ _
        M.hV1.toAddCommMonoid (intStdCarrierAddCommGroup M).toAddCommMonoid
        M.hV2 (intStdCarrierModule M) (trivialLike M).ρ (trivialStd M).ρ
        le
        (fun _ => rfl)
    exact repIsoOfEquiv e

private noncomputable def trivialStdIsoTrivialInt (M : Rep ℤ G) :
    trivialStd M ≅ Rep.trivial ℤ G M.V :=
  by
    let ae : IntStdCarrier M ≃+ M.V :=
      { toFun := IntStdCarrier.val
        invFun := IntStdCarrier.mk
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let le := @AddEquiv.toIntLinearEquiv (IntStdCarrier M) M.V
      (intStdCarrierAddCommGroup M) M.hV1 (intStdCarrierModule M)
      (AddCommGroup.toIntModule M.V) ae
    exact repIsoOfEquiv <| Representation.Equiv.mk le
      (fun _ => LinearMap.ext fun _ => rfl)

/-- Integral regular-tensor untwisting. -/
noncomputable def leftRegularTensorUntwistIso (M : Rep ℤ G) :
    Rep.leftRegular ℤ G ⊗ M ≅
      Rep.leftRegular ℤ G ⊗ Rep.trivial ℤ G M.V :=
  by
    exact leftRegularTensorUntwistIsoLike M ≪≫
      tensorIso (Iso.refl (Rep.leftRegular ℤ G))
        (trivialLikeIsoTrivialStd M ≪≫ trivialStdIsoTrivialInt M)

/-- The identity map exchanging the carried integral module structure of `M.V` for the canonical
one, as an isomorphism of trivial representations over any group `Q`. -/
private noncomputable def trivialFlavorIso {Q : Type} [Group Q] (M : Rep ℤ G) :
    (@Rep.trivial ℤ Q _ _ M.V M.hV1 M.hV2 : Rep ℤ Q) ≅ Rep.trivial ℤ Q M.V :=
  repIsoOfEquiv <|
    @Representation.Equiv.mk ℤ Q M.V M.V _ _
      M.hV1.toAddCommMonoid M.hV1.toAddCommMonoid
      M.hV2 (AddCommGroup.toIntModule M.V)
      (@Rep.trivial ℤ Q _ _ M.V M.hV1 M.hV2 : Rep ℤ Q).ρ
      (Rep.trivial ℤ Q M.V).ρ
      (@AddEquiv.toIntLinearEquiv M.V M.V M.hV1 M.hV1 M.hV2
        (AddCommGroup.toIntModule M.V) (AddEquiv.refl M.V))
      (fun _ => rfl)

end IntegerUntwist

/-! Acyclicity of regular tensors. -/

private lemma isZero_groupCohomology_succ_of_subsingleton'
    {R H : Type u} [CommRing R] [Group H] [Subsingleton H]
    (A : Rep R H) (n : ℕ) : IsZero (groupCohomology A (n + 1)) :=
  (isZero_Ext_succ_of_projective (Rep.trivial R H R) A n).of_iso <|
    groupCohomologyIsoExt _ _

private lemma isZero_groupHomology_succ_of_subsingleton'
    {R H : Type u} [CommRing R] [Group H] [Subsingleton H]
    (A : Rep R H) (n : ℕ) : IsZero (groupHomology A (n + 1)) := by
  letI := Classical.decEq H
  exact (Rep.isZero_Tor_succ_of_projective A (Rep.trivial R H R) n).of_iso <|
    groupHomologyIsoTor _ _

private noncomputable abbrev bottomCoeff (V : Type u) [AddCommGroup V] [Module k V] :
    Rep k (⊥ : Subgroup G) := Rep.trivial k (⊥ : Subgroup G) V

private theorem isZero_tateH0_bottomCoeff (V : Type u) [AddCommGroup V] [Module k V] :
    IsZero (tateCohomology (bottomCoeff (k := k) (G := G) V) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (bottomCoeff (k := k) (G := G) V) 0, y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (bottomCoeff (k := k) (G := G) V))).1 inferInstance y
  rw [← hx]
  apply (Rep.TateLowDegree.tateH0π_eq_zero_iff (bottomCoeff (k := k) (G := G) V) x).2
  refine ⟨x.1, ?_⟩
  change (bottomCoeff (k := k) (G := G) V).ρ.norm x.1 = x.1
  simp [Representation.norm]

private theorem isZero_tateHm1_bottomCoeff (V : Type u) [AddCommGroup V] [Module k V] :
    IsZero (tateCohomology (bottomCoeff (k := k) (G := G) V) (-1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (bottomCoeff (k := k) (G := G) V) (-1), y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateHm1π (bottomCoeff (k := k) (G := G) V))).1 inferInstance y
  rw [← hx]
  have hxzero : x = 0 := by
    apply Subtype.ext
    have hnorm := x.2
    change (bottomCoeff (k := k) (G := G) V).ρ.norm x.1 = 0 at hnorm
    simpa [Representation.norm, Subsingleton.elim] using hnorm
  rw [hxzero, map_zero]

private theorem isZero_tate_bottomCoeff (V : Type u) [AddCommGroup V] [Module k V]
    (n : ℤ) : IsZero (tateCohomology (bottomCoeff (k := k) (G := G) V) n) := by
  cases n with
  | ofNat n =>
      cases n with
      | zero => exact isZero_tateH0_bottomCoeff (k := k) (G := G) V
      | succ n =>
          exact (isZero_groupCohomology_succ_of_subsingleton'
            (bottomCoeff (k := k) (G := G) V) n).of_iso
              ((TateCohomology.isoGroupCohomology (R := k)
                (G := (⊥ : Subgroup G)) (n + 1)).app (bottomCoeff (k := k) (G := G) V))
  | negSucc n =>
      cases n with
      | zero => exact isZero_tateHm1_bottomCoeff (k := k) (G := G) V
      | succ n =>
          letI := Classical.decEq (⊥ : Subgroup G)
          exact (isZero_groupHomology_succ_of_subsingleton'
            (bottomCoeff (k := k) (G := G) V) n).of_iso
              ((TateCohomology.isoGroupHomology (R := k)
                (G := (⊥ : Subgroup G)) (-(n + 2)) (n + 1) rfl).app
                  (bottomCoeff (k := k) (G := G) V))

private noncomputable def funLinearEquivCoindBottomCoeff
    (V : Type u) [AddCommGroup V] [Module k V] :
    (G → V) ≃ₗ[k]
      Representation.coindV (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V).ρ where
  toFun f := ⟨f, by
    rintro ⟨g, hg⟩ h
    simp only [Subgroup.mem_bot] at hg
    subst g
    simp⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def leftRegularTensorCoindBottomLinearEquiv
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] :
    TensorProduct k (Rep.leftRegular k G).V V ≃ₗ[k]
      Representation.coindV (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V).ρ :=
  (tensorFinsuppEquiv (Rep.trivial k G V)).trans <|
    (Finsupp.linearEquivFunOnFinite k V G).trans <|
      (LinearEquiv.funCongrLeft k V (Equiv.inv G)).trans <|
        funLinearEquivCoindBottomCoeff (G := G) V

private theorem leftRegularTensorCoindBottomLinearEquiv_apply
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V]
    (z : TensorProduct k (Rep.leftRegular k G).V V) (g : G) :
    (leftRegularTensorCoindBottomLinearEquiv (G := G) V z).1 g =
      tensorFinsuppEquiv (Rep.trivial k G V) z g⁻¹ := by
  rfl

private noncomputable def leftRegularTensorTrivialIsoCoindBottom
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] :
    Rep.leftRegular k G ⊗ Rep.trivial k G V ≅
      Rep.coind (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V) :=
  Rep.mkIso <| Representation.Equiv.mk
    (leftRegularTensorCoindBottomLinearEquiv (G := G) V) fun h => by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      funext g
      change (leftRegularTensorCoindBottomLinearEquiv (G := G) V
        (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G V).ρ h) z)).1 g =
          (leftRegularTensorCoindBottomLinearEquiv (G := G) V z).1 (g * h)
      rw [leftRegularTensorCoindBottomLinearEquiv_apply,
        leftRegularTensorCoindBottomLinearEquiv_apply]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
          induction a using MonoidAlgebra.induction_on with
          | hM x =>
              simp only [Representation.tprod_apply, TensorProduct.map_tmul,
                Representation.ofMulAction_single, MonoidAlgebra.of_apply]
              rw [tensorFinsuppEquiv_single_tmul, tensorFinsuppEquiv_single_tmul]
              by_cases hx : g⁻¹ = h * x
              · simp [hx]
              · have hx' : (g * h)⁻¹ ≠ x := by
                  intro hx'
                  apply hx
                  calc
                    g⁻¹ = h * (g * h)⁻¹ := by group
                    _ = h * x := by rw [hx']
                have hx'' : h⁻¹ * g⁻¹ ≠ x := by
                  simpa only [mul_inv_rev] using hx'
                simp [hx, hx'']
          | hadd a b ha hb =>
              simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, ha, hb]
          | hsmul r a ha =>
              rw [← TensorProduct.smul_tmul']
              simpa only [map_smul, Finsupp.smul_apply] using congrArg (r • ·) ha
      | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem tensorFinsuppEquiv_trivial_action_apply
    (V : Type u) [AddCommGroup V] [Module k V] (h : G)
    (z : TensorProduct k (Rep.leftRegular k G).V V) (g : G) :
    tensorFinsuppEquiv (Rep.trivial k G V)
        (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G V).ρ h) z) g =
      tensorFinsuppEquiv (Rep.trivial k G V) z (h⁻¹ * g) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      induction a using MonoidAlgebra.induction_on with
      | hM x =>
          simp only [Representation.tprod_apply, TensorProduct.map_tmul,
            Representation.ofMulAction_single, MonoidAlgebra.of_apply]
          rw [tensorFinsuppEquiv_single_tmul, tensorFinsuppEquiv_single_tmul]
          by_cases hx : g = h * x
          · simp [hx]
          · have hx' : h⁻¹ * g ≠ x := by
              intro hx'
              apply hx
              calc
                g = h * (h⁻¹ * g) := by group
                _ = h * x := by rw [hx']
            simp [hx, hx']
      | hadd a b ha hb =>
          simp only [TensorProduct.add_tmul, map_add, Finsupp.add_apply, ha, hb]
      | hsmul r a ha =>
          rw [← TensorProduct.smul_tmul']
          simpa only [map_smul, Finsupp.smul_apply] using congrArg (r • ·) ha
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

private theorem tensorFinsuppEquiv_trivial_norm_apply
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V]
    (z : TensorProduct k (Rep.leftRegular k G).V V) (g : G) :
    tensorFinsuppEquiv (Rep.trivial k G V)
        ((Rep.leftRegular k G ⊗ Rep.trivial k G V).norm.hom z) g =
      ∑ x : G, tensorFinsuppEquiv (Rep.trivial k G V) z x := by
  rw [Rep.norm_apply, Representation.norm, LinearMap.sum_apply]
  change ((Finsupp.lapply g).comp
    (tensorFinsuppEquiv (Rep.trivial k G V)).toLinearMap)
      (∑ x : G, (Rep.leftRegular k G ⊗ Rep.trivial k G V).ρ x z) = _
  rw [map_sum]
  change (∑ x : G, tensorFinsuppEquiv (Rep.trivial k G V)
    (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G V).ρ x) z) g) = _
  calc
    _ = ∑ x : G, tensorFinsuppEquiv (Rep.trivial k G V) z (x⁻¹ * g) := by
      apply Finset.sum_congr rfl
      intro x _
      exact tensorFinsuppEquiv_trivial_action_apply (G := G) V x z g
    _ = _ := Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g))
      (fun x => tensorFinsuppEquiv (Rep.trivial k G V) z x)

private noncomputable def leftRegularTensorBase
    (V : Type u) [AddCommGroup V] [Module k V] :
    V →ₗ[k] TensorProduct k (Rep.leftRegular k G).V V :=
  TensorProduct.mk k _ _ (MonoidAlgebra.single 1 1)

private theorem tensorFinsuppEquiv_leftRegularTensorBase
    (V : Type u) [AddCommGroup V] [Module k V] (v : V) :
    tensorFinsuppEquiv (Rep.trivial k G V) (leftRegularTensorBase (G := G) V v) =
      Finsupp.single 1 v := by
  simpa [leftRegularTensorBase] using
    tensorFinsuppEquiv_single_tmul (Rep.trivial k G V) 1 1 v

private theorem isZero_tateH0_leftRegular_tensor_trivial
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] :
    IsZero (tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) 0, y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  let A := Rep.leftRegular k G ⊗ Rep.trivial k G V
  let e := tensorFinsuppEquiv (Rep.trivial k G V)
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective (Rep.TateLowDegree.tateH0π A)).1 inferInstance y
  rw [← hx]
  apply (Rep.TateLowDegree.tateH0π_eq_zero_iff A x).2
  have hxinv : (x.1 : A) ∈ A.ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  have hconst (g : G) : e x.1 g = e x.1 1 := by
    have hg := congrArg (fun z : A => e z g) (hxinv g)
    have hg' : tensorFinsuppEquiv (Rep.trivial k G V)
        (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G V).ρ g) x.1) g =
          tensorFinsuppEquiv (Rep.trivial k G V) x.1 g := by
      simpa [A, e] using hg
    rw [tensorFinsuppEquiv_trivial_action_apply (G := G) V g x.1 g] at hg'
    simpa [e] using hg'.symm
  refine ⟨e.symm (Finsupp.single 1 (e x.1 1)), ?_⟩
  apply e.injective
  ext g
  change tensorFinsuppEquiv (Rep.trivial k G V)
      ((Rep.leftRegular k G ⊗ Rep.trivial k G V).norm.hom
        (e.symm (Finsupp.single 1 (e x.1 1)))) g = e x.1 g
  rw [tensorFinsuppEquiv_trivial_norm_apply (G := G)]
  change (∑ q : G, e (e.symm (Finsupp.single 1 (e x.1 1))) q) = e x.1 g
  rw [e.apply_symm_apply]
  simp [hconst]

private theorem isZero_tateHm1_leftRegular_tensor_trivial
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] :
    IsZero (tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) (-1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) (-1), y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  let A := Rep.leftRegular k G ⊗ Rep.trivial k G V
  let e := tensorFinsuppEquiv (Rep.trivial k G V)
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective (Rep.TateLowDegree.tateHm1π A)).1 inferInstance y
  rw [← hx]
  apply (Rep.TateLowDegree.tateHm1π_eq_zero_iff A x).2
  rw [Rep.TateLowDegree.tateHm1_range_eq_coinvariantsKer]
  have hnorm : A.norm.hom x.1 = 0 := x.2
  have htotal : ∑ g : G, e x.1 g = 0 := by
    have h := congrArg (fun z : A => e z 1) hnorm
    rw [tensorFinsuppEquiv_trivial_norm_apply (G := G)] at h
    simpa using h
  let z : A := ∑ g : G, (A.ρ g (leftRegularTensorBase (G := G) V (e x.1 g)) -
    leftRegularTensorBase (G := G) V (e x.1 g))
  have hzmem : z ∈ Representation.Coinvariants.ker A.ρ := by
    apply Submodule.sum_mem
    intro g _
    exact Representation.Coinvariants.sub_mem_ker g
      (leftRegularTensorBase (G := G) V (e x.1 g))
  suffices hz : z = x.1 by simpa [hz] using hzmem
  apply e.injective
  ext q
  dsimp [z]
  change ((Finsupp.lapply q).comp e.toLinearMap)
      (∑ g : G, (A.ρ g (leftRegularTensorBase (G := G) V (e x.1 g)) -
        leftRegularTensorBase (G := G) V (e x.1 g))) = e x.1 q
  rw [map_sum]
  calc
    (∑ g : G, e (A.ρ g (leftRegularTensorBase (G := G) V (e x.1 g)) -
        leftRegularTensorBase (G := G) V (e x.1 g)) q) =
        ∑ g : G, (e (leftRegularTensorBase (G := G) V (e x.1 g)) (g⁻¹ * q) -
          e (leftRegularTensorBase (G := G) V (e x.1 g)) q) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [map_sub, Finsupp.sub_apply]
      congr 1
      exact tensorFinsuppEquiv_trivial_action_apply (G := G) V g
        (leftRegularTensorBase (G := G) V (e x.1 g)) q
    _ = e x.1 q := by
      classical
      have hbase (v : V) (r : G) :
          e (leftRegularTensorBase (G := G) V v) r = Finsupp.single 1 v r := by
        simpa [e] using congrArg (fun f : G →₀ V => f r)
          (tensorFinsuppEquiv_leftRegularTensorBase (G := G) V v)
      simp_rw [hbase]
      have hfirst : (∑ g : G, Finsupp.single 1 (e x.1 g) (g⁻¹ * q)) = e x.1 q := by
        rw [Fintype.sum_eq_single q]
        · simp
        · intro g hne
          have hnot : g⁻¹ * q ≠ 1 := by
            intro h
            apply hne
            calc
              g = g * 1 := by simp
              _ = g * (g⁻¹ * q) := by rw [h]
              _ = q := by group
          simp [hnot]
      rw [Finset.sum_sub_distrib, hfirst]
      by_cases hq : q = 1
      · subst q
        have hsecond : (∑ g : G, Finsupp.single (1 : G) (e x.1 g) (1 : G)) =
            ∑ g : G, e x.1 g := by
          apply Finset.sum_congr rfl
          intro g _
          simp
        calc
          e x.1 1 - (∑ g : G, Finsupp.single (1 : G) (e x.1 g) (1 : G)) =
              e x.1 1 - ∑ g : G, e x.1 g := congrArg (e x.1 1 - ·) hsecond
          _ = e x.1 1 := by rw [htotal, sub_zero]
      · simp [hq]

private theorem isZero_groupCohomology_bottomCoeff
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (bottomCoeff (k := k) (G := G) V) n) := by
  exact (isZero_tate_bottomCoeff (k := k) (G := G) V n).of_iso
    ((TateCohomology.isoGroupCohomology (R := k)
      (G := (⊥ : Subgroup G)) n).app (bottomCoeff (k := k) (G := G) V)).symm

private theorem isZero_groupHomology_bottomCoeff
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) [NeZero n] :
    IsZero (groupHomology (bottomCoeff (k := k) (G := G) V) n) := by
  exact (isZero_tate_bottomCoeff (k := k) (G := G) V (-(n + 1))).of_iso
    ((TateCohomology.isoGroupHomology (R := k)
      (G := (⊥ : Subgroup G)) (-(n + 1)) n rfl).app
        (bottomCoeff (k := k) (G := G) V)).symm

private theorem isZero_tate_leftRegular_tensor_trivial_pos
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) [NeZero n] :
    IsZero (tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) n) := by
  have hbottom := isZero_groupCohomology_bottomCoeff (k := k) (G := G) V n
  have hcoind : IsZero (groupCohomology
      (Rep.coind (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V)) n) :=
    hbottom.of_iso (groupCohomology.coindIso (bottomCoeff (k := k) (G := G) V) n)
  have hregular : IsZero (groupCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) n) :=
    hcoind.of_iso ((groupCohomology.functor k G n).mapIso
      (leftRegularTensorTrivialIsoCoindBottom (G := G) V))
  exact hregular.of_iso
    ((TateCohomology.isoGroupCohomology (R := k) (G := G) n).app
      (Rep.leftRegular k G ⊗ Rep.trivial k G V))

private theorem isZero_tate_leftRegular_tensor_trivial_neg
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) [NeZero n] :
    IsZero (tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) (-(n + 1))) := by
  letI := Classical.decEq G
  letI := Classical.decRel (QuotientGroup.rightRel (⊥ : Subgroup G))
  have hbottom := isZero_groupHomology_bottomCoeff (k := k) (G := G) V n
  have hind : IsZero (groupHomology
      (Rep.ind (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V)) n) :=
    hbottom.of_iso (groupHomology.indIso (⊥ : Subgroup G)
      (bottomCoeff (k := k) (G := G) V) n)
  have hcoind : IsZero (groupHomology
      (Rep.coind (⊥ : Subgroup G).subtype (bottomCoeff (k := k) (G := G) V)) n) :=
    hind.of_iso ((groupHomology.functor k G n).mapIso
      (Rep.indCoindIso (bottomCoeff (k := k) (G := G) V))).symm
  have hregular : IsZero (groupHomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) n) :=
    hcoind.of_iso ((groupHomology.functor k G n).mapIso
      (leftRegularTensorTrivialIsoCoindBottom (G := G) V))
  exact hregular.of_iso
    ((TateCohomology.isoGroupHomology (R := k) (G := G)
      (-(n + 1)) n rfl).app
        (Rep.leftRegular k G ⊗ Rep.trivial k G V))

private theorem isZero_tate_leftRegular_tensor_trivial
    [Fintype G] (V : Type u) [AddCommGroup V] [Module k V] (n : ℤ) :
    IsZero (tateCohomology
      (Rep.leftRegular k G ⊗ Rep.trivial k G V) n) := by
  cases n with
  | ofNat n =>
      cases n with
      | zero => exact isZero_tateH0_leftRegular_tensor_trivial (G := G) V
      | succ n =>
          letI : NeZero (n + 1) := ⟨by omega⟩
          exact isZero_tate_leftRegular_tensor_trivial_pos (G := G) V (n + 1)
  | negSucc n =>
      cases n with
      | zero => exact isZero_tateHm1_leftRegular_tensor_trivial (G := G) V
      | succ n =>
          letI : NeZero (n + 1) := ⟨by omega⟩
          exact isZero_tate_leftRegular_tensor_trivial_neg (G := G) V (n + 1)

private noncomputable def resLeftRegularTensorTrivialIsoBiproduct
    [Fintype G] (K : Subgroup G) [Fintype K]
    (V : Type u) [AddCommGroup V] [Module k V] :
    Rep.res K.subtype
        (Rep.leftRegular k G ⊗ Rep.trivial k G V) ≅
      ∐ (fun _ : Quotient (QuotientGroup.rightRel K) =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V) := by
  letI : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _
  let m := Fintype.card (Quotient (QuotientGroup.rightRel K))
  let eJ : Quotient (QuotientGroup.rightRel K) ≃ Fin m := Fintype.equivFin _
  letI : HasBiproduct (fun _ : Fin m => Rep.leftRegular k K) :=
    HasBiproduct.of_hasCoproduct _
  letI : HasBiproduct
      (fun _ : Fin m => Rep.leftRegular k K ⊗ Rep.trivial k K V) :=
    HasBiproduct.of_hasCoproduct _
  exact tensorIso (res_leftRegular_iso (G := G) K)
      (Iso.refl (Rep.trivial k K V)) ≪≫
    tensorIso (Sigma.whiskerEquiv
      (f := fun _ : Quotient (QuotientGroup.rightRel K) => Rep.leftRegular k K)
      (g := fun _ : Fin m => Rep.leftRegular k K) eJ (fun _ => Iso.refl _))
      (Iso.refl (Rep.trivial k K V)) ≪≫
    tensorIso (biproduct.isoCoproduct
      (fun _ : Fin m => Rep.leftRegular k K)).symm
      (Iso.refl (Rep.trivial k K V)) ≪≫
    (tensorRight (Rep.trivial k K V)).mapBiproduct
      (fun _ : Fin m => Rep.leftRegular k K) ≪≫
    biproduct.isoCoproduct
      (fun _ : Fin m => Rep.leftRegular k K ⊗ Rep.trivial k K V) ≪≫
    (Sigma.whiskerEquiv
      (f := fun _ : Quotient (QuotientGroup.rightRel K) =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V)
      (g := fun _ : Fin m => Rep.leftRegular k K ⊗ Rep.trivial k K V)
      eJ (fun _ => Iso.refl _)).symm

private theorem isZero_biproduct_of_isZero'
    {J : Type u} [Finite J] {C : Type v} [Category.{w} C] [Preadditive C]
    [HasFiniteBiproducts C] (f : J → C) (hf : ∀ j, IsZero (f j)) :
    IsZero (⨁ f) := by
  letI := Fintype.ofFinite J
  constructor
  · intro Y
    refine ⟨{ default := 0, uniq := fun g => ?_ }⟩
    apply biproduct.hom_ext'
    intro j
    exact (hf j).eq_of_src _ _
  · intro Y
    refine ⟨{ default := 0, uniq := fun g => ?_ }⟩
    apply biproduct.hom_ext
    intro j
    exact (hf j).eq_of_tgt _ _

private theorem isZero_tate_res_leftRegular_tensor_trivial
    [Fintype G] (K : Subgroup G) [Fintype K]
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℤ) :
    IsZero (tateCohomology
      (Rep.res K.subtype
        (Rep.leftRegular k G ⊗ Rep.trivial k G V)) n) := by
  letI : (tateCohomologyFunctor (R := k) (G := K) n).Additive := by
    change (tateComplexFunctor k K ⋙
      HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).Additive
    infer_instance
  letI : (tateCohomologyFunctor (R := k) (G := K) n).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  letI : PreservesFiniteBiproducts
      (tateCohomologyFunctor (R := k) (G := K) n) :=
    Functor.preservesFiniteBiproductsOfAdditive _
  letI : HasBiproduct
      (fun _ : Quotient (QuotientGroup.rightRel K) =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V) :=
    HasBiproduct.of_hasCoproduct _
  letI : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _
  let m := Fintype.card (Quotient (QuotientGroup.rightRel K))
  let eJ : Quotient (QuotientGroup.rightRel K) ≃ Fin m := Fintype.equivFin _
  letI : HasBiproduct
      (fun _ : Fin m => Rep.leftRegular k K ⊗ Rep.trivial k K V) :=
    HasBiproduct.of_hasCoproduct _
  have hsum : IsZero (⨁ (fun _ : Fin m =>
      tateCohomology
        (Rep.leftRegular k K ⊗ Rep.trivial k K V) n)) :=
    isZero_biproduct_of_isZero' _
      (fun _ => isZero_tate_leftRegular_tensor_trivial (G := K) V n)
  have hmapBip : IsZero (tateCohomology
      (⨁ (fun _ : Fin m =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V)) n) :=
    hsum.of_iso ((tateCohomologyFunctor (R := k) (G := K) n).mapBiproduct
      (fun _ : Fin m =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V))
  have hmapFin : IsZero (tateCohomology
      (∐ (fun _ : Fin m =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V)) n) :=
    hmapBip.of_iso ((tateCohomologyFunctor (R := k) (G := K) n).mapIso
      (biproduct.isoCoproduct
        (fun _ : Fin m =>
          Rep.leftRegular k K ⊗ Rep.trivial k K V))).symm
  have hmap : IsZero (tateCohomology
      (∐ (fun _ : Quotient (QuotientGroup.rightRel K) =>
        Rep.leftRegular k K ⊗ Rep.trivial k K V)) n) :=
    hmapFin.of_iso ((tateCohomologyFunctor (R := k) (G := K) n).mapIso
      (Sigma.whiskerEquiv
        (f := fun _ : Quotient (QuotientGroup.rightRel K) =>
          Rep.leftRegular k K ⊗ Rep.trivial k K V)
        (g := fun _ : Fin m => Rep.leftRegular k K ⊗ Rep.trivial k K V)
        eJ (fun _ => Iso.refl _)))
  exact hmap.of_iso ((tateCohomologyFunctor n).mapIso
    (resLeftRegularTensorTrivialIsoBiproduct (G := G) K V))

/-- Tensoring the left-regular representation with any representation is
Tate-acyclic after restriction to every subgroup. -/
theorem isTateAcyclic_leftRegular_tensor [Fintype G] (M : Rep k G) :
    IsTateAcyclic (Rep.leftRegular k G ⊗ M) := by
  intro K _ n
  have htrivial := isZero_tate_res_leftRegular_tensor_trivial
    (k := k) (G := G) K M.V n
  exact htrivial.of_iso ((tateCohomologyFunctor n).mapIso
    ((Rep.resFunctor K.subtype).mapIso (leftRegularTensorUntwistIsoLike M)))

variable {G : Type u} [Group G] [Fintype G]

/-! ## Regular-tensor invariants over a quotient -/

/-- The regular tensor after the diagonal action has been untwisted to the regular factor. -/
private noncomputable abbrev regularTensorTrivial (M : Rep k G) : Rep k G :=
  Rep.leftRegular k G ⊗ Rep.trivial k G M.V

/-- The `N`-invariant module of an untwisted regular tensor. -/
private noncomputable abbrev regularTensorTrivialInvariants (M : Rep k G)
    (N : Subgroup G) [N.Normal] : ModuleCat k :=
  (Rep.invariantsFunctor k N).obj (Rep.res N.subtype (regularTensorTrivial M))

/-- Coefficients of an invariant regular tensor agree at representatives of the same quotient
class. -/
private theorem regularTensorTrivial_invariant_coeff_eq_of_quotient_eq
    (M : Rep k G) (N : Subgroup G) [N.Normal]
    (z : regularTensorTrivialInvariants M N) {x y : G}
    (hxy : (x : G ⧸ N) = y) :
    tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 x =
      tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 y := by
  have hn : x / y ∈ N := QuotientGroup.eq_iff_div_mem.mp hxy
  let n : N := ⟨x / y, hn⟩
  have hfixed := z.2 n
  calc
    _ = tensorFinsuppEquiv (Rep.trivial k G M.V)
        ((regularTensorTrivial M).ρ n z.1) x := congrArg
          (fun w => tensorFinsuppEquiv (Rep.trivial k G M.V) w x) hfixed.symm
    _ = tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 (n.1⁻¹ * x) :=
      tensorFinsuppEquiv_trivial_action_apply (G := G) M.V n.1 z.1 x
    _ = _ := by
      congr 1
      dsimp [n]
      simp [div_eq_mul_inv]

/-- Restriction of a finite-support function to quotient representatives identifies the
`N`-invariants of an untwisted regular tensor with functions on `G/N`. -/
private noncomputable def regularTensorTrivialInvariantsFinsuppEquiv
    (M : Rep k G) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    regularTensorTrivialInvariants M N ≃ₗ[k] ((G ⧸ N) →₀ M.V) where
  toFun z := Finsupp.equivFunOnFinite.symm fun q =>
    tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 (Quotient.out q)
  invFun f := ⟨(tensorFinsuppEquiv (Rep.trivial k G M.V)).symm
      (Finsupp.equivFunOnFinite.symm fun g => f (g : G ⧸ N)), by
    intro n
    apply (tensorFinsuppEquiv (Rep.trivial k G M.V)).injective
    ext x
    change tensorFinsuppEquiv (Rep.trivial k G M.V)
        (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G M.V).ρ) n.1
          ((tensorFinsuppEquiv (Rep.trivial k G M.V)).symm
            (Finsupp.equivFunOnFinite.symm fun g => f (g : G ⧸ N)))) x = _
    rw [tensorFinsuppEquiv_trivial_action_apply]
    simp only [LinearEquiv.apply_symm_apply]
    change f ((n.1⁻¹ * x : G) : G ⧸ N) = f (x : G ⧸ N)
    apply congrArg f
    simp⟩
  map_add' z w := by
    apply Finsupp.equivFunOnFinite.injective
    funext q
    change tensorFinsuppEquiv (Rep.trivial k G M.V) (z.1 + w.1)
        (Quotient.out q) = _
    rw [map_add, Finsupp.add_apply]
    simp [Finsupp.equivFunOnFinite]
  map_smul' r z := by
    apply Finsupp.equivFunOnFinite.injective
    funext q
    change tensorFinsuppEquiv (Rep.trivial k G M.V) (r • z.1)
        (Quotient.out q) = _
    rw [map_smul, Finsupp.smul_apply]
    simp [Finsupp.equivFunOnFinite]
  left_inv z := by
    apply Subtype.ext
    apply (tensorFinsuppEquiv (Rep.trivial k G M.V)).injective
    ext g
    simp only [LinearEquiv.apply_symm_apply]
    simpa using regularTensorTrivial_invariant_coeff_eq_of_quotient_eq M N z
      (QuotientGroup.out_eq' (g : G ⧸ N))
  right_inv f := by
    apply Finsupp.equivFunOnFinite.injective
    funext q
    simp only [LinearEquiv.apply_symm_apply]
    change f (↑(Quotient.out q) : G ⧸ N) = f q
    exact congrArg f (QuotientGroup.out_eq' q)

/-- Linear equivalence underlying the quotient representation isomorphism for an untwisted
regular tensor. -/
private noncomputable def regularTensorTrivialInvariantsLinearEquiv
    (M : Rep k G) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    (regularTensorTrivial M).quotientToInvariants N ≃ₗ[k]
      (Rep.leftRegular k (G ⧸ N) ⊗ Rep.trivial k (G ⧸ N) M.V).V :=
  (regularTensorTrivialInvariantsFinsuppEquiv M N).trans
    (tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)).symm

/-- Under the quotient linear equivalence, the coefficient at a quotient class is the
coefficient at its chosen representative. -/
private theorem regularTensorTrivialInvariantsLinearEquiv_coeff
    (M : Rep k G) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (z : (regularTensorTrivial M).quotientToInvariants N) (q : G ⧸ N) :
    tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)
        (regularTensorTrivialInvariantsLinearEquiv M N z) q =
      tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 (Quotient.out q) := by
  change tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)
      ((tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)).symm
        (regularTensorTrivialInvariantsFinsuppEquiv M N z)) q = _
  rw [LinearEquiv.apply_symm_apply]
  change Finsupp.equivFunOnFinite
      (Finsupp.equivFunOnFinite.symm fun q =>
        tensorFinsuppEquiv (Rep.trivial k G M.V) z.1 (Quotient.out q)) q = _
  rw [Equiv.apply_symm_apply]

/-- The quotient linear equivalence intertwines the quotient regular actions. -/
private theorem regularTensorTrivialInvariantsLinearEquiv_comm
    (M : Rep k G) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (q : G ⧸ N) :
    (regularTensorTrivialInvariantsLinearEquiv M N).toLinearMap.comp
        (((regularTensorTrivial M).quotientToInvariants N).ρ q) =
      ((Rep.leftRegular k (G ⧸ N) ⊗ Rep.trivial k (G ⧸ N) M.V).ρ q).comp
        (regularTensorTrivialInvariantsLinearEquiv M N).toLinearMap := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
      apply LinearMap.ext
      intro z
      apply (tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)).injective
      ext p
      simp only [LinearMap.coe_comp, Function.comp_apply]
      change tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)
          (regularTensorTrivialInvariantsLinearEquiv M N
            (((regularTensorTrivial M).quotientToInvariants N).ρ (g : G ⧸ N) z)) p =
        tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)
          ((Rep.leftRegular k (G ⧸ N) ⊗ Rep.trivial k (G ⧸ N) M.V).ρ
            (g : G ⧸ N) (regularTensorTrivialInvariantsLinearEquiv M N z)) p
      rw [regularTensorTrivialInvariantsLinearEquiv_coeff]
      change tensorFinsuppEquiv (Rep.trivial k G M.V)
          ((regularTensorTrivial M).ρ g z.1) (Quotient.out p) = _
      change tensorFinsuppEquiv (Rep.trivial k G M.V)
          (((Rep.leftRegular k G).ρ.tprod (Rep.trivial k G M.V).ρ) g z.1)
            (Quotient.out p) = _
      rw [tensorFinsuppEquiv_trivial_action_apply]
      change _ = tensorFinsuppEquiv (Rep.trivial k (G ⧸ N) M.V)
          (((Rep.leftRegular k (G ⧸ N)).ρ.tprod
            (Rep.trivial k (G ⧸ N) M.V).ρ) (g : G ⧸ N)
              (regularTensorTrivialInvariantsLinearEquiv M N z)) p
      rw [tensorFinsuppEquiv_trivial_action_apply]
      rw [regularTensorTrivialInvariantsLinearEquiv_coeff]
      apply regularTensorTrivial_invariant_coeff_eq_of_quotient_eq M N z
      calc
        ((g⁻¹ * Quotient.out p : G) : G ⧸ N) = (g : G ⧸ N)⁻¹ * p := by simp
        _ = (↑(Quotient.out ((g : G ⧸ N)⁻¹ * p)) : G ⧸ N) :=
          (QuotientGroup.out_eq' _).symm

/-- The invariants of an untwisted regular tensor are the regular tensor over the quotient. -/
private noncomputable def regularTensorTrivial_invariants_iso
    (M : Rep k G) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    (regularTensorTrivial M).quotientToInvariants N ≅
      Rep.leftRegular k (G ⧸ N) ⊗ Rep.trivial k (G ⧸ N) M.V :=
  Rep.mkIso <| Representation.Equiv.mk (regularTensorTrivialInvariantsLinearEquiv M N)
    (regularTensorTrivialInvariantsLinearEquiv_comm M N)

section IntegerRegularTensorIso

variable {G : Type} [Group G] [Fintype G]

/-- The `N`-invariants of a diagonal regular tensor are the quotient regular representation
tensored with the full underlying module carrying trivial quotient action.

This statement exchanges the carried integral module structure for the canonical one and is
therefore genuinely `ℤ`-specific; it stays at `Type 0`. -/
noncomputable def regularTensor_invariants_iso (M : Rep ℤ G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    (Rep.leftRegular ℤ G ⊗ M).quotientToInvariants N ≅
      Rep.leftRegular ℤ (G ⧸ N) ⊗ Rep.trivial ℤ (G ⧸ N) M.V :=
  (Rep.quotientToInvariantsFunctor ℤ N).mapIso (leftRegularTensorUntwistIsoLike M) ≪≫
    regularTensorTrivial_invariants_iso M N ≪≫
    tensorIso (Iso.refl (Rep.leftRegular ℤ (G ⧸ N))) (trivialFlavorIso (Q := G ⧸ N) M)

end IntegerRegularTensorIso

/-- The quotient representation obtained from invariants of a regular tensor is Tate-acyclic. -/
theorem isTateAcyclic_regularTensor_invariants (M : Rep k G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    IsTateAcyclic ((Rep.leftRegular k G ⊗ M).quotientToInvariants N) := by
  intro K _ n
  exact (isTateAcyclic_leftRegular_tensor (Rep.trivial k (G ⧸ N) M.V) K n).of_iso
    ((tateCohomologyFunctor n).mapIso
      ((Rep.resFunctor K.subtype).mapIso
        ((Rep.quotientToInvariantsFunctor k N).mapIso
          (leftRegularTensorUntwistIsoLike M) ≪≫
            regularTensorTrivial_invariants_iso M N)))

private noncomputable def leftRegularInvariantElement : (Rep.leftRegular k G).V :=
  ∑ g : G, MonoidAlgebra.single g 1

private theorem leftRegularInvariantElement_fixed (g : G) :
    (Rep.leftRegular k G).ρ g (leftRegularInvariantElement (G := G)) =
      leftRegularInvariantElement (G := G) := by
  rw [leftRegularInvariantElement, map_sum]
  simp only [Representation.ofMulAction_single]
  exact Equiv.sum_comp (Equiv.mulLeft g)
    (fun h : G => MonoidAlgebra.single h (1 : k))

private noncomputable def leftRegularInvariantInclusion :
    Rep.trivial k G k ⟶ Rep.leftRegular k G :=
  Rep.ofHom
    { toLinearMap := LinearMap.id.smulRight (leftRegularInvariantElement (G := G))
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro r
        simp only [LinearMap.coe_comp, Function.comp_apply,
          Representation.trivial_apply, LinearMap.id_coe, id_eq,
          LinearMap.smulRight_apply]
        rw [map_smul, leftRegularInvariantElement_fixed] }

private noncomputable def leftRegularTensorEmbedding (M : Rep k G) :
    M ⟶ Rep.leftRegular k G ⊗ M :=
  (λ_ M).inv ≫ (leftRegularInvariantInclusion (G := G) ⊗ₘ 𝟙 M)

private noncomputable def leftRegularCoeffOne (M : Rep k G) := by
  let coeff : (Rep.leftRegular k G).V →ₗ[k] k :=
    (Finsupp.lapply (R := k) (M := k) (1 : G)).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let smul := @LinearMap.lsmul k _ M M.hV1.toAddCommMonoid M.hV2
  exact @TensorProduct.lift k k _ _ (RingHom.id k)
    (Rep.leftRegular k G).V M M
    (Rep.leftRegular k G).hV1.toAddCommMonoid
    M.hV1.toAddCommMonoid M.hV1.toAddCommMonoid
    (Rep.leftRegular k G).hV2 M.hV2 M.hV2 (smul.comp coeff)

private theorem leftRegularCoeffOne_embedding (M : Rep k G) (m : M) :
    leftRegularCoeffOne M ((leftRegularTensorEmbedding M).hom m) = m := by
  letI : Module k M := M.hV2
  simp only [leftRegularTensorEmbedding, Rep.comp_apply, Rep.hom_inv_leftUnitor,
    Rep.hom_tensorHom]
  change leftRegularCoeffOne M
    (((leftRegularInvariantInclusion (G := G)).hom.tensor ((𝟙 M : M ⟶ M)).hom)
      ((1 : k) ⊗ₜ[k] m)) = m
  rw [Representation.IntertwiningMap.tensor_apply, Rep.id_apply]
  have hincl : (leftRegularInvariantInclusion (G := G)).hom (1 : k) =
      leftRegularInvariantElement (G := G) := by
    change (1 : k) • leftRegularInvariantElement (G := G) = _
    simp
  rw [hincl]
  rw [leftRegularCoeffOne]
  rw [TensorProduct.lift.tmul]
  rw [LinearMap.comp_apply]
  have hcoeff : ((Finsupp.lapply (R := k) (M := k) (1 : G)).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
        (leftRegularInvariantElement (G := G)) = 1 := by
    rw [leftRegularInvariantElement, map_sum]
    change (∑ g : G, (MonoidAlgebra.single g (1 : k)).coeff 1) = 1
    simp
  rw [hcoeff]
  exact @one_smul k M _ M.hV2.toMulAction m

private instance leftRegularTensorEmbedding_mono (M : Rep k G) :
    Mono (leftRegularTensorEmbedding M) := by
  rw [Rep.mono_iff_injective]
  intro x y h
  have h' := congrArg (leftRegularCoeffOne M) h
  rw [leftRegularCoeffOne_embedding, leftRegularCoeffOne_embedding] at h'
  exact h'

private noncomputable def leftRegularTensorProjection (M : Rep k G) :
    Rep.leftRegular k G ⊗ M ⟶ M :=
  (Rep.leftRegularHom (Rep.trivial k G k) 1 ⊗ₘ 𝟙 M) ≫ (λ_ M).hom

private instance leftRegularTensorProjection_epi (M : Rep k G) :
    Epi (leftRegularTensorProjection M) := by
  rw [Rep.epi_iff_surjective]
  intro m
  letI : Module k M := M.hV2
  refine ⟨MonoidAlgebra.single 1 1 ⊗ₜ[k] m, ?_⟩
  simp only [leftRegularTensorProjection, Rep.comp_apply, Rep.hom_tensorHom,
    Rep.hom_hom_leftUnitor]
  rw [Representation.IntertwiningMap.tensor_apply, Rep.id_apply]
  rw [Rep.leftRegularHom_hom_single]
  rw [show (1 : k) • ((Rep.trivial k G k).ρ 1) 1 = 1 by simp]
  exact (Representation.TensorProduct.lid_apply (A := k) (σ := M.ρ) 1 m).trans
    (@one_smul k M _ M.hV2.toMulAction m)

private noncomputable def tateDeltaIsoOfMiddleIsZero
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ)
    (h₂ : IsZero (tateCohomology S.X₂ n))
    (h₂' : IsZero (tateCohomology S.X₂ (n + 1))) :
    tateCohomology S.X₃ n ≅ tateCohomology S.X₁ (n + 1) := by
  let f := TateCohomology.δ hS n
  haveI : Mono f := (TateCohomology.exact₃ hS n).mono_g (h₂.eq_of_src _ _)
  haveI : Epi f := (TateCohomology.exact₁ hS n).epi_f (h₂'.eq_of_tgt _ _)
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- An upward dimension shift through a Tate-acyclic regular tensor. -/
theorem dimensionShiftAcyclic (M : Rep k G) :
    ∃ (M₁ : Rep k G)
      (i : M ⟶ Rep.leftRegular k G ⊗ M)
      (p : Rep.leftRegular k G ⊗ M ⟶ M₁)
      (hzero : i ≫ p = 0),
      (ShortComplex.mk i p hzero).ShortExact ∧
        IsTateAcyclic (Rep.leftRegular k G ⊗ M) ∧
        ∀ (K : Subgroup G) [Fintype K] (n : ℤ),
          Nonempty
              (tateCohomology (Rep.res K.subtype M₁) n ≅
                tateCohomology (Rep.res K.subtype M) (n + 1)) := by
  let i := leftRegularTensorEmbedding M
  let M₁ := cokernel i
  let p : Rep.leftRegular k G ⊗ M ⟶ M₁ := cokernel.π i
  have hzero : i ≫ p = 0 := cokernel.condition i
  let S := ShortComplex.mk i p hzero
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel i
      mono_f := inferInstance
      epi_g := inferInstance }
  have hacyclic := isTateAcyclic_leftRegular_tensor M
  refine ⟨M₁, i, p, hzero, hS, hacyclic, ?_⟩
  intro K _ n
  let SK := S.map (Rep.resFunctor K.subtype)
  have hSK : SK.ShortExact := (Rep.shortExact_res K.subtype).2 hS
  exact ⟨tateDeltaIsoOfMiddleIsZero hSK n
    (hacyclic K n) (hacyclic K (n + 1))⟩

/-- A downward dimension shift through a Tate-acyclic regular tensor. -/
theorem dimensionShiftAcyclic_down (M : Rep k G) :
    ∃ (Mprev : Rep k G)
      (i : Mprev ⟶ Rep.leftRegular k G ⊗ M)
      (p : Rep.leftRegular k G ⊗ M ⟶ M)
      (hzero : i ≫ p = 0),
      (ShortComplex.mk i p hzero).ShortExact ∧
        IsTateAcyclic (Rep.leftRegular k G ⊗ M) ∧
        ∀ (K : Subgroup G) [Fintype K] (n : ℤ),
          Nonempty
            (tateCohomology (Rep.res K.subtype M) n ≅
              tateCohomology (Rep.res K.subtype Mprev) (n + 1)) := by
  let p := leftRegularTensorProjection M
  let Mprev := kernel p
  let i : Mprev ⟶ Rep.leftRegular k G ⊗ M := kernel.ι p
  have hzero : i ≫ p = 0 := kernel.condition p
  let S := ShortComplex.mk i p hzero
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel p
      mono_f := inferInstance
      epi_g := inferInstance }
  have hacyclic := isTateAcyclic_leftRegular_tensor M
  refine ⟨Mprev, i, p, hzero, hS, hacyclic, ?_⟩
  intro K _ n
  let SK := S.map (Rep.resFunctor K.subtype)
  have hSK : SK.ShortExact := (Rep.shortExact_res K.subtype).2 hS
  exact ⟨tateDeltaIsoOfMiddleIsZero hSK n
    (hacyclic K n) (hacyclic K (n + 1))⟩

/-- Degree-one inflation is an isomorphism when the normal subgroup has vanishing first Tate
cohomology. -/
private noncomputable def tateInflationIsoOneOfH1IsZero
    (A : Rep k G) (N : Subgroup G) [N.Normal] [Fintype N]
    [Fintype (G ⧸ N)]
    (hH1 : IsZero (tateCohomology (Rep.res N.subtype A) 1)) :
    tateCohomology (A.quotientToInvariants N) 1 ≅ tateCohomology A 1 := by
  have hH1' : IsZero (groupCohomology (Rep.res N.subtype A) 1) :=
    hH1.of_iso
      ((TateCohomology.isoGroupCohomology (G := N) 1).app
        (Rep.res N.subtype A)).symm
  let f := (groupCohomology.H1InfRes A N).f
  letI : Mono f := by
    dsimp [f]
    infer_instance
  letI : Epi f := (groupCohomology.H1InfRes_exact A N).epi_f
    (hH1'.eq_of_tgt _ _)
  let hf : IsIso f := isIso_of_mono_of_epi f
  exact (TateCohomology.isoGroupCohomology (G := G ⧸ N) 1).app
      (A.quotientToInvariants N) ≪≫
    @asIso _ _ _ _ f hf ≪≫
    ((TateCohomology.isoGroupCohomology (G := G) 1).app A).symm

/-- If the restriction to a finite normal subgroup is Tate-acyclic, inflation identifies the Tate
cohomology of the quotient invariants with the ambient Tate cohomology in every integer degree. -/
theorem inflation_iso_of_acyclic_normal (A : Rep k G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (hN : IsTateAcyclic (Rep.res N.subtype A)) (n : ℤ) :
    Nonempty
      (tateCohomology (A.quotientToInvariants N) n ≅
        tateCohomology A n) := by
  letI : Fintype N := Fintype.ofFinite _
  let P : ℤ → Prop := fun m =>
    ∀ (B : Rep k G),
      (∀ j : ℤ, IsZero (tateCohomology (Rep.res N.subtype B) j)) →
        Nonempty
          (tateCohomology (B.quotientToInvariants N) m ≅
            tateCohomology B m)
  have hP : ∀ m : ℤ, P m := by
    intro m
    apply Int.inductionOn' (motive := P) m 1
    · intro B hB
      exact ⟨tateInflationIsoOneOfH1IsZero B N (hB 1)⟩
    · intro dgr _ ih B hB
      obtain ⟨B₁, i, p, hzero, hS, hmiddle, hshift⟩ :=
        dimensionShiftAcyclic B
      let S := ShortComplex.mk i p hzero
      let Q := S.map (Rep.quotientToInvariantsFunctor k N)
      have hQ : Q.ShortExact :=
        quotientToInvariants_shortExact_of_H1_isZero S N hS (hB 1)
      have hQmiddle : IsTateAcyclic Q.X₂ := by
        simpa [Q, S, Rep.quotientToInvariantsFunctor] using
          isTateAcyclic_regularTensor_invariants B N
      have hB₁ (j : ℤ) :
          IsZero (tateCohomology (Rep.res N.subtype B₁) j) :=
        (hB (j + 1)).of_iso (Classical.choice (hshift N j))
      obtain ⟨eih⟩ := ih B₁ hB₁
      let eQ := tateDeltaIsoOfMiddleIsZero hQ dgr
        (isZero_tate_of_isTateAcyclic_top Q.X₂ hQmiddle dgr)
        (isZero_tate_of_isTateAcyclic_top Q.X₂ hQmiddle (dgr + 1))
      let eG := tateDeltaIsoOfMiddleIsZero hS dgr
        (isZero_tate_of_isTateAcyclic_top S.X₂ hmiddle dgr)
        (isZero_tate_of_isTateAcyclic_top S.X₂ hmiddle (dgr + 1))
      exact ⟨eQ.symm ≪≫ eih ≪≫ eG⟩
    · intro dgr _ ih B hB
      obtain ⟨Bprev, i, p, hzero, hS, hmiddle, hshift⟩ :=
        dimensionShiftAcyclic_down B
      let S := ShortComplex.mk i p hzero
      let Q := S.map (Rep.quotientToInvariantsFunctor k N)
      have hQ : Q.ShortExact :=
        quotientToInvariants_shortExact_of_H1_isZero S N hS (by
          have hBprev1 :
              IsZero (tateCohomology (Rep.res N.subtype Bprev) 1) :=
            (hB 0).of_iso (Classical.choice (hshift N 0)).symm
          exact hBprev1)
      have hQmiddle : IsTateAcyclic Q.X₂ := by
        simpa [Q, S, Rep.quotientToInvariantsFunctor] using
          isTateAcyclic_regularTensor_invariants B N
      have hBprev (j : ℤ) :
          IsZero (tateCohomology (Rep.res N.subtype Bprev) j) := by
        have e := (Classical.choice (hshift N (j - 1))).symm
        rw [sub_add_cancel] at e
        exact (hB (j - 1)).of_iso e
      obtain ⟨eih⟩ := ih Bprev hBprev
      let eQ0 := tateDeltaIsoOfMiddleIsZero hQ (dgr - 1)
        (isZero_tate_of_isTateAcyclic_top Q.X₂ hQmiddle (dgr - 1))
        (isZero_tate_of_isTateAcyclic_top Q.X₂ hQmiddle (dgr - 1 + 1))
      let eG0 := tateDeltaIsoOfMiddleIsZero hS (dgr - 1)
        (isZero_tate_of_isTateAcyclic_top S.X₂ hmiddle (dgr - 1))
        (isZero_tate_of_isTateAcyclic_top S.X₂ hmiddle (dgr - 1 + 1))
      have eQ : tateCohomology (B.quotientToInvariants N) (dgr - 1) ≅
          tateCohomology (Bprev.quotientToInvariants N) dgr := by
        dsimp [Q, S, ShortComplex.map, Rep.quotientToInvariantsFunctor] at eQ0
        simpa only [sub_add_cancel] using eQ0
      have eG : tateCohomology B (dgr - 1) ≅ tateCohomology Bprev dgr := by
        simpa only [S, sub_add_cancel] using eG0
      exact ⟨eQ ≪≫ eih ≪≫ eG.symm⟩
  apply hP n A
  intro j
  exact isZero_tate_of_isTateAcyclic_top (Rep.res N.subtype A) hN j


/-- For a finite cyclic group, if every subgroup restriction has two consecutive zero Tate
cohomology groups, then the representation is Tate-acyclic.

Proved by combining:
- cyclicity of every subgroup of a cyclic group;
- `isZero_tate_of_two_periodic` for each finite subgroup restriction. -/
theorem isTateAcyclic_of_two_consecutive {G : Type u} [Group G] [Fintype G] [IsCyclic G]
    (M : Rep k G) (r : ℤ)
    (h : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype M) r) ∧
      IsZero (tateCohomology (Rep.res H.subtype M) (r + 1))) :
    IsTateAcyclic M := by
  letI : CommGroup G := IsCyclic.commGroup
  intro H _ n
  letI : CommGroup H := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  exact Rep.TateLowDegree.isZero_tate_of_two_periodic
    (Rep.res H.subtype M) g hg r n (h H).1 (h H).2

/-- For a finite solvable group, subgroupwise vanishing in Tate degrees one and two implies Tate
acyclicity in every integer degree. -/
theorem isTateAcyclic_of_H1_H2_of_solvable [IsSolvable G]
    (M : Rep k G)
    (h : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype M) 1) ∧
      IsZero (tateCohomology (Rep.res H.subtype M) 2)) :
    IsTateAcyclic M := by
  let P : ℕ → Prop := fun d =>
    ∀ (H : Subgroup G), ∀ [Fintype H], Nat.card H = d →
      IsTateAcyclic (Rep.res H.subtype M)
  have hP : ∀ d : ℕ, P d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro H _ hHd
        by_cases hcyclic : IsCyclic H
        · letI : IsCyclic H := hcyclic
          apply isTateAcyclic_of_two_consecutive (Rep.res H.subtype M) 1
          intro L _
          let LH : Subgroup G := L.map H.subtype
          letI : Fintype LH := Fintype.ofFinite _
          refine ⟨(h LH).1.of_iso (tateIsoResSubgroupMap M H L 1), ?_⟩
          simpa using (h LH).2.of_iso (tateIsoResSubgroupMap M H L 2)
        · haveI : Nontrivial H := by
            rw [← not_subsingleton_iff_nontrivial]
            intro hsub
            letI : Subsingleton H := hsub
            exact hcyclic inferInstance
          letI : IsSolvable H := inferInstance
          obtain ⟨K, hKnormal, hQnontrivial, hQcyclic⟩ :=
            exists_normal_cyclic_quotient_of_solvable (G := H)
          letI : K.Normal := hKnormal
          letI : Fintype K := Fintype.ofFinite _
          letI : Nontrivial (H ⧸ K) := hQnontrivial
          letI : IsCyclic (H ⧸ K) := hQcyclic
          letI : Fintype (H ⧸ K) := Fintype.ofFinite _
          let KH : Subgroup G := K.map H.subtype
          letI : Fintype KH := Fintype.ofFinite _
          let eK : K ≃* KH :=
            Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
          have hKproper : K ≠ ⊤ :=
            QuotientGroup.nontrivial_iff.mp hQnontrivial
          have hKlt : Nat.card K < Nat.card H := by
            apply lt_of_le_of_ne (Subgroup.card_le_card_group K)
            intro hcard
            exact hKproper ((Subgroup.card_eq_iff_eq_top K).mp hcard)
          have hKHcard : Nat.card KH = Nat.card K :=
            (Nat.card_congr eK.toEquiv).symm
          have hKHlt : Nat.card KH < d := by
            rw [hKHcard, ← hHd]
            exact hKlt
          have hKHacyclic : IsTateAcyclic (Rep.res KH.subtype M) :=
            ih (Nat.card KH) hKHlt KH rfl
          have hKacyclic :
              IsTateAcyclic (Rep.res K.subtype (Rep.res H.subtype M)) :=
            isTateAcyclic_of_mulEquiv
              (Rep.res K.subtype (Rep.res H.subtype M))
              (Rep.res KH.subtype M) eK (LinearEquiv.refl k M.V)
              (by intro k x; rfl) hKHacyclic
          have hQ1 : IsZero (tateCohomology
              ((Rep.res H.subtype M).quotientToInvariants K) 1) :=
            (h H).1.of_iso (Classical.choice
              (inflation_iso_of_acyclic_normal (Rep.res H.subtype M) K hKacyclic 1))
          have hQ2 : IsZero (tateCohomology
              ((Rep.res H.subtype M).quotientToInvariants K) 2) :=
            (h H).2.of_iso (Classical.choice
              (inflation_iso_of_acyclic_normal (Rep.res H.subtype M) K hKacyclic 2))
          letI : CommGroup (H ⧸ K) := IsCyclic.commGroup
          let ⟨g, hg⟩ := IsCyclic.exists_generator (α := H ⧸ K)
          have hQzero (j : ℤ) : IsZero (tateCohomology
              ((Rep.res H.subtype M).quotientToInvariants K) j) :=
            Rep.TateLowDegree.isZero_tate_of_two_periodic
              ((Rep.res H.subtype M).quotientToInvariants K) g hg 1 j hQ1
                (by simpa using hQ2)
          have hHzero (j : ℤ) :
              IsZero (tateCohomology (Rep.res H.subtype M) j) :=
            (hQzero j).of_iso (Classical.choice
              (inflation_iso_of_acyclic_normal
                (Rep.res H.subtype M) K hKacyclic j)).symm
          intro L _ j
          by_cases hLtop : L = ⊤
          · subst L
            exact (hHzero j).of_iso
              (tateIsoResTop (Rep.res H.subtype M) j)
          · let LH : Subgroup G := L.map H.subtype
            letI : Fintype LH := Fintype.ofFinite _
            let eL : L ≃* LH :=
              Subgroup.equivMapOfInjective L H.subtype H.subtype_injective
            have hLlt : Nat.card L < Nat.card H := by
              apply lt_of_le_of_ne (Subgroup.card_le_card_group L)
              intro hcard
              exact hLtop ((Subgroup.card_eq_iff_eq_top L).mp hcard)
            have hLHcard : Nat.card LH = Nat.card L :=
              (Nat.card_congr eL.toEquiv).symm
            have hLHlt : Nat.card LH < d := by
              rw [hLHcard, ← hHd]
              exact hLlt
            have hLHacyclic : IsTateAcyclic (Rep.res LH.subtype M) :=
              ih (Nat.card LH) hLHlt LH rfl
            exact (isZero_tate_of_isTateAcyclic_top
              (Rep.res LH.subtype M) hLHacyclic j).of_iso
                (tateIsoResSubgroupMap M H L j)
  intro H _ n
  exact isZero_tate_of_isTateAcyclic_top (Rep.res H.subtype M)
    (hP (Nat.card H) H rfl) n

/-! ## Cocycle-twisted class modules -/

section ClassModuleConstruction

variable {R G : Type u} [CommRing R] [Group G]

/-- The group-ring augmentation used internally over a general coefficient ring.  Generality in
`R` avoids the competing canonical and representation-carried `Module R` instances. -/
private noncomputable def classModuleAugmentation :
    Rep.leftRegular R G ⟶ Rep.trivial R G R :=
  Rep.leftRegularHom _ 1

/-- The kernel of the general-coefficient augmentation.  At `R = R` this is definitionally the
previously defined `groupRingAugmentationIdeal`. -/
private noncomputable def classModuleAugmentationIdeal : Rep R G :=
  kernel (classModuleAugmentation (R := R) (G := G))

/-- An element of the augmentation ideal has coefficient sum zero. -/
private theorem classModule_coeffSum_eq_zero (x : classModuleAugmentationIdeal (R := R) (G := G)) :
    (Finsupp.lift R R G (fun _ => (1 : R)))
      ((MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] G →₀ R)
        ((kernel.ι (classModuleAugmentation (R := R) (G := G))).hom x)) = 0 := by
  have hx : (classModuleAugmentation (R := R) (G := G)).hom
      ((kernel.ι (classModuleAugmentation (R := R) (G := G))).hom x) = 0 := by
    change ((kernel.ι (classModuleAugmentation (R := R) (G := G)) ≫
      classModuleAugmentation (R := R) (G := G)).hom x) = 0
    rw [kernel.condition]
    rfl
  simpa [classModuleAugmentation, Rep.leftRegularHom] using hx

/-- The linear correction term `x ↦ ∑ h, x_h • c(g,h)` in the twisted action. -/
private noncomputable def classModuleTwist (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g : G) :
    classModuleAugmentationIdeal (R := R) (G := G) →ₗ[R] A :=
  (Finsupp.lift A R G (fun h : G => c (g, h))).comp
    ((MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] G →₀ R).toLinearMap.comp
      (kernel.ι (classModuleAugmentation (R := R) (G := G))).hom.toLinearMap)

/-- The twist functional before restriction to the augmentation ideal. -/
private noncomputable def classModuleFullTwist (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g : G) : MonoidAlgebra R G →ₗ[R] A :=
  (Finsupp.lift A R G (fun h : G => c (g, h))).comp
    (MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] G →₀ R).toLinearMap

/-- Coefficient summation on the full group ring. -/
private noncomputable def classModuleFullAugmentation : MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.lift R R G (fun _ : G => (1 : R))).comp
    (MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] G →₀ R).toLinearMap

/-- The full twist evaluates on a group-ring basis vector as the cocycle value. -/
private theorem classModuleFullTwist_of (A : Rep R G) (c : groupCohomology.cocycles₂ A)
    (g j : G) :
    classModuleFullTwist A c g (MonoidAlgebra.of R G j) = c (g, j) := by
  simp [classModuleFullTwist]

/-- Coefficient summation sends every group-ring basis vector to one. -/
private theorem classModuleFullAugmentation_of (j : G) :
    classModuleFullAugmentation (R := R) (G := G) (MonoidAlgebra.of R G j) = 1 := by
  simp [classModuleFullAugmentation]

/-- The left-regular action sends the basis vector at `j` to the one at `g*j`. -/
private theorem classModule_leftRegular_of (g j : G) :
    (Rep.leftRegular R G).ρ g (MonoidAlgebra.of R G j) =
      MonoidAlgebra.of R G (g * j) := by
  simp

/-- The cocycle identity, extended linearly from group-ring basis vectors. -/
private theorem classModuleFullTwist_mul (A : Rep R G) (c : groupCohomology.cocycles₂ A)
    (g h : G) (z : MonoidAlgebra R G) :
    classModuleFullTwist A c (g * h) z + classModuleFullAugmentation z • c (g, h) =
      A.ρ g (classModuleFullTwist A c h z) +
        classModuleFullTwist A c g ((Rep.leftRegular R G).ρ h z) := by
  induction z using MonoidAlgebra.induction_on with
  | hM j =>
      rw [classModule_leftRegular_of]
      simp only [classModuleFullTwist_of, classModuleFullAugmentation_of, one_smul]
      exact (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2 g h j
  | hadd x y hx hy =>
      simp only [map_add, add_smul]
      calc
        classModuleFullTwist A c (g * h) x + classModuleFullTwist A c (g * h) y +
            (classModuleFullAugmentation x • c (g, h) +
              classModuleFullAugmentation y • c (g, h)) =
            (classModuleFullTwist A c (g * h) x +
              classModuleFullAugmentation x • c (g, h)) +
            (classModuleFullTwist A c (g * h) y +
              classModuleFullAugmentation y • c (g, h)) := by abel
        _ = (A.ρ g (classModuleFullTwist A c h x) +
              classModuleFullTwist A c g ((Rep.leftRegular R G).ρ h x)) +
            (A.ρ g (classModuleFullTwist A c h y) +
              classModuleFullTwist A c g ((Rep.leftRegular R G).ρ h y)) := by rw [hx, hy]
        _ = A.ρ g (classModuleFullTwist A c h x) +
            A.ρ g (classModuleFullTwist A c h y) +
            (classModuleFullTwist A c g ((Rep.leftRegular R G).ρ h x) +
              classModuleFullTwist A c g ((Rep.leftRegular R G).ρ h y)) := by abel
  | hsmul r x hx =>
      simp only [map_smul]
      change r • classModuleFullTwist A c (g * h) x +
        (r * classModuleFullAugmentation x) • c (g, h) = _
      rw [← smul_smul, ← smul_add, hx, smul_add]

/-- On the augmentation ideal the correction term satisfies the multiplicative action law. -/
private theorem classModuleTwist_mul (A : Rep R G) (c : groupCohomology.cocycles₂ A)
    (g h : G) (x : classModuleAugmentationIdeal (R := R) (G := G)) :
    classModuleTwist A c (g * h) x = A.ρ g (classModuleTwist A c h x) +
      classModuleTwist A c g (classModuleAugmentationIdeal.ρ h x) := by
  let z := (kernel.ι (classModuleAugmentation (R := R) (G := G))).hom x
  have hsum : classModuleFullAugmentation (R := R) (G := G) z = 0 :=
    classModule_coeffSum_eq_zero x
  have hι : (kernel.ι (classModuleAugmentation (R := R) (G := G))).hom
      (classModuleAugmentationIdeal.ρ h x) = (Rep.leftRegular R G).ρ h z := by
    exact Rep.hom_comm_apply (kernel.ι (classModuleAugmentation (R := R) (G := G))) h x
  have hc := classModuleFullTwist_mul A c g h z
  rw [hsum, zero_smul, add_zero, ← hι] at hc
  change classModuleFullTwist A c (g * h) z = A.ρ g (classModuleFullTwist A c h z) +
    classModuleFullTwist A c g
      ((kernel.ι (classModuleAugmentation (R := R) (G := G))).hom
        (classModuleAugmentationIdeal.ρ h x))
  exact hc

/-- A constant linear combination is its coefficient sum times the constant value. -/
private theorem classModule_lift_const_apply {A : Rep R G} (x : G →₀ R) (a : A) :
    (Finsupp.lift A R G (fun _ => a)) x =
      (Finsupp.lift R R G (fun _ => (1 : R)) x) • a := by
  change (Finsupp.lift A R G (fun _ => a)) x =
    (LinearMap.smulRight (Finsupp.lift R R G (fun _ => (1 : R))) a) x
  congr 1
  apply Finsupp.lhom_ext'
  intro g
  ext
  simp

/-- The correction term at the identity element vanishes on the augmentation ideal. -/
private theorem classModuleTwist_one (A : Rep R G) (c : groupCohomology.cocycles₂ A)
    (x : classModuleAugmentationIdeal (R := R) (G := G)) :
    classModuleTwist A c 1 x = 0 := by
  rw [classModuleTwist]
  simp only [LinearMap.comp_apply]
  let y := (MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] G →₀ R)
    ((kernel.ι (classModuleAugmentation (R := R) (G := G))).hom x)
  calc
    (Finsupp.lift A R G (fun h => c (1, h))) y =
        (Finsupp.lift A R G (fun _ => c (1, 1))) y := by
      apply LinearMap.congr_fun
      apply Finsupp.lhom_ext'
      intro h
      simp [groupCohomology.cocycles₂_map_one_fst]
    _ = (Finsupp.lift R R G (fun _ => (1 : R)) y) • c (1, 1) :=
      classModule_lift_const_apply y (c (1, 1))
    _ = 0 := by rw [classModule_coeffSum_eq_zero x, zero_smul]

/-- The linear action on `A × I_G` twisted by the cocycle `c`. -/
private noncomputable def classModuleAction (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g : G) :
    (A × classModuleAugmentationIdeal (R := R) (G := G)) →ₗ[R]
      (A × classModuleAugmentationIdeal (R := R) (G := G)) where
  toFun p := (A.ρ g p.1 + classModuleTwist A c g p.2,
    classModuleAugmentationIdeal.ρ g p.2)
  map_add' p q := by
    apply Prod.ext
    · change A.ρ g (p.1 + q.1) + classModuleTwist A c g (p.2 + q.2) =
        (A.ρ g p.1 + classModuleTwist A c g p.2) +
          (A.ρ g q.1 + classModuleTwist A c g q.2)
      simp only [map_add]
      abel
    · change classModuleAugmentationIdeal.ρ g (p.2 + q.2) =
        classModuleAugmentationIdeal.ρ g p.2 + classModuleAugmentationIdeal.ρ g q.2
      exact map_add _ _ _
  map_smul' r p := by
    apply Prod.ext
    · change A.ρ g (r • p.1) + classModuleTwist A c g (r • p.2) =
        r • (A.ρ g p.1 + classModuleTwist A c g p.2)
      simp
    · change classModuleAugmentationIdeal.ρ g (r • p.2) =
        r • classModuleAugmentationIdeal.ρ g p.2
      exact map_smul _ _ _

/-- The cocycle-twisted representation carried by `A × I_G`. -/
private noncomputable def classModuleRepresentation (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) :
    Representation R G (A × classModuleAugmentationIdeal (R := R) (G := G)) where
  toFun := classModuleAction A c
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [classModuleAction, classModuleTwist_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change A.ρ (g * h) p.1 + classModuleTwist A c (g * h) p.2 =
        A.ρ g (A.ρ h p.1 + classModuleTwist A c h p.2) +
          classModuleTwist A c g (classModuleAugmentationIdeal.ρ h p.2)
      rw [classModuleTwist_mul, map_add]
      have hA : A.ρ (g * h) p.1 = A.ρ g (A.ρ h p.1) := by
        simpa [← Module.End.mul_apply] using congrArg (fun q : Module.End R A => q p.1)
          (map_mul A.ρ g h)
      rw [hA]
      abel
    · change classModuleAugmentationIdeal.ρ (g * h) p.2 =
        classModuleAugmentationIdeal.ρ g (classModuleAugmentationIdeal.ρ h p.2)
      simpa [← Module.End.mul_apply] using
        congrArg (fun q : Module.End R classModuleAugmentationIdeal => q p.2)
          (map_mul classModuleAugmentationIdeal.ρ g h)

/-- The general-coefficient class module underlying `tateClassModule`. -/
private noncomputable def classModuleAux (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) : Rep R G :=
  Rep.of (classModuleRepresentation A c)

/-- The inclusion into the general-coefficient cocycle-twisted class module. -/
private noncomputable def classModuleInclusionAux (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) : A ⟶ classModuleAux A c :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun a => (a, 0)
          map_add' := by intros; ext <;> simp
          map_smul' := by intros; ext <;> simp }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro a
        apply Prod.ext <;> simp [classModuleRepresentation, classModuleAction] }

/-- The projection from the general-coefficient class module onto its augmentation ideal. -/
private noncomputable def classModuleProjectionAux (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) :
    classModuleAux A c ⟶ classModuleAugmentationIdeal (R := R) (G := G) :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := Prod.snd
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro p
        rfl }

/-- The general-coefficient class-module extension complex. -/
private noncomputable def classModuleShortComplexAux (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) : ShortComplex (Rep R G) :=
  ShortComplex.mk (classModuleInclusionAux A c) (classModuleProjectionAux A c) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl)

/-- The general-coefficient cocycle-twisted class-module extension is short exact. -/
private theorem classModuleShortExactAux (A : Rep R G) (c : groupCohomology.cocycles₂ A) :
    (classModuleShortComplexAux A c).ShortExact := by
  have hmono : Mono (classModuleInclusionAux A c) :=
    (Rep.mono_iff_injective (classModuleInclusionAux A c)).2 (by
      intro x y h
      exact congrArg Prod.fst h)
  have hepi : Epi (classModuleProjectionAux A c) :=
    (Rep.epi_iff_surjective (classModuleProjectionAux A c)).2 (by
      intro x
      exact ⟨(0, x), rfl⟩)
  have hexact : (classModuleShortComplexAux A c).Exact :=
    rep_shortComplex_exact (classModuleShortComplexAux A c) (by
      intro x hx
      refine ⟨x.1, ?_⟩
      change x.2 = 0 at hx
      exact Prod.ext rfl hx.symm)
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

/-- The Tate class module `C_c`: the module `A × I_G` with action twisted by the two-cocycle
`c`.  For a Tate class `u`, use `c = tateH2Representative A u`. -/
noncomputable def tateClassModule (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) : Rep R G :=
  classModuleAux A c

/-- The class-module extension complex `0 → A → C_c → I_G → 0`. -/
noncomputable def tateClassModuleShortComplex (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) : ShortComplex (Rep R G) :=
  ShortComplex.mk (classModuleInclusionAux A c)
    (show classModuleAux A c ⟶ groupRingAugmentationIdeal G from classModuleProjectionAux A c)
    (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      rfl)

/-- The cocycle-twisted class-module extension is short exact. -/
theorem tateClassModuleShortExact (A : Rep R G) (c : groupCohomology.cocycles₂ A) :
    (tateClassModuleShortComplex A c).ShortExact := by
  exact classModuleShortExactAux A c

end ClassModuleConstruction

/-! ## Connecting morphisms -/

section ClassModuleConnecting

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Lift a group-ring element of augmentation zero into the categorical augmentation ideal. -/
private noncomputable def augmentationIdealLift (z : Rep.leftRegular R G)
    (hz : (groupRingAugmentation (R := R) G).hom z = 0) :
    groupRingAugmentationIdeal (R := R) G := by
  let f : Rep.leftRegular R G ⟶ Rep.leftRegular R G :=
    (Rep.leftRegularHomEquiv (Rep.leftRegular R G)).symm z
  have hf : f ≫ groupRingAugmentation (R := R) G = 0 := by
    apply (Rep.leftRegularHomEquiv (Rep.trivial R G R)).injective
    change (groupRingAugmentation (R := R) G).hom (f.hom (MonoidAlgebra.single 1 1)) = 0
    rw [Rep.leftRegularHomEquiv_symm_single]
    simpa using hz
  exact (kernel.lift (groupRingAugmentation (R := R) G) f hf).hom (MonoidAlgebra.single 1 1)

/-- The chosen augmentation-ideal lift maps back to the specified group-ring element. -/
private theorem augmentationIdealLift_spec (z : Rep.leftRegular R G)
    (hz : (groupRingAugmentation (R := R) G).hom z = 0) :
    (groupRingAugmentationIdealι (R := R) G).hom (augmentationIdealLift z hz) = z := by
  let f : Rep.leftRegular R G ⟶ Rep.leftRegular R G :=
    (Rep.leftRegularHomEquiv (Rep.leftRegular R G)).symm z
  have hf : f ≫ groupRingAugmentation (R := R) G = 0 := by
    apply (Rep.leftRegularHomEquiv (Rep.trivial R G R)).injective
    change (groupRingAugmentation (R := R) G).hom (f.hom (MonoidAlgebra.single 1 1)) = 0
    rw [Rep.leftRegularHomEquiv_symm_single]
    simpa using hz
  change (kernel.ι (groupRingAugmentation (R := R) G)).hom
    ((kernel.lift (groupRingAugmentation (R := R) G) f hf).hom (MonoidAlgebra.single 1 1)) = z
  have h := congrArg (fun q : Rep.leftRegular R G ⟶ Rep.leftRegular R G =>
    q.hom (MonoidAlgebra.single 1 1)) (kernel.lift_ι (groupRingAugmentation (R := R) G) f hf)
  change (kernel.ι (groupRingAugmentation (R := R) G)).hom
    ((kernel.lift (groupRingAugmentation (R := R) G) f hf).hom (MonoidAlgebra.single 1 1)) =
      f.hom (MonoidAlgebra.single 1 1) at h
  rw [Rep.leftRegularHomEquiv_symm_single] at h
  simpa using h

/-- The group-ring difference `[g] - [1]`, whose augmentation is zero. -/
private noncomputable def augmentationDifference (g : G) : Rep.leftRegular R G :=
  MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1

/-- The group-ring difference `[g] - [1]` lies in the augmentation kernel. -/
private theorem augmentationDifference_mem (g : G) :
    (groupRingAugmentation (R := R) G).hom (augmentationDifference g) = 0 := by
  rw [augmentationDifference, map_sub]
  change (Rep.leftRegularHom (Rep.trivial R G R) 1).hom (MonoidAlgebra.single g 1) -
    (Rep.leftRegularHom (Rep.trivial R G R) 1).hom (MonoidAlgebra.single 1 1) = 0
  rw [Rep.leftRegularHom_hom_single, Rep.leftRegularHom_hom_single]
  simp

/-- The chosen augmentation-ideal element represented by `[g] - [1]`. -/
private noncomputable def augmentationCochainValue (g : G) :
    groupRingAugmentationIdeal (R := R) G :=
  augmentationIdealLift (augmentationDifference g) (augmentationDifference_mem g)

/-- The chosen augmentation cochain value includes as `[g] - [1]`. -/
private theorem augmentationCochainValue_spec (g : G) :
    (groupRingAugmentationIdealι (R := R) G).hom (augmentationCochainValue g) =
      augmentationDifference g :=
  augmentationIdealLift_spec _ _

/-- The standard one-cocycle `h ↦ [h]-[1]` with values in the restricted augmentation ideal. -/
private noncomputable def augmentationCocycle (H : Subgroup G) :
    groupCohomology.cocycles₁ (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) := by
  refine ⟨fun h => augmentationCochainValue (h : G), ?_⟩
  rw [groupCohomology.mem_cocycles₁_iff]
  intro g h
  change augmentationCochainValue ((g * h : H) : G) =
    (groupRingAugmentationIdeal (R := R) G).ρ (g : G) (augmentationCochainValue (h : G)) +
      augmentationCochainValue (g : G)
  letI : Mono (groupRingAugmentationIdealι (R := R) G) := by
    change Mono (kernel.ι (groupRingAugmentation (R := R) G))
    infer_instance
  apply (Rep.mono_iff_injective (groupRingAugmentationIdealι (R := R) G)).1 inferInstance
  rw [map_add, Rep.hom_comm_apply, augmentationCochainValue_spec,
    augmentationCochainValue_spec, augmentationCochainValue_spec]
  simp [augmentationDifference]

/-- Evaluating the class-module twist on `[h]-[1]` gives `c(g,h)-c(g,1)`. -/
private theorem classModuleTwist_augmentationCochainValue (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (g h : G) :
    classModuleTwist A c g (augmentationCochainValue h) = c (g, h) - c (g, 1) := by
  change classModuleFullTwist A c g
    ((groupRingAugmentationIdealι (R := R) G).hom (augmentationCochainValue h)) = _
  rw [augmentationCochainValue_spec, augmentationDifference, map_sub]
  change classModuleFullTwist A c g (MonoidAlgebra.of R G h) -
    classModuleFullTwist A c g (MonoidAlgebra.of R G 1) = _
  rw [classModuleFullTwist_of, classModuleFullTwist_of]

/-- The degree `-1` Tate class represented by the augmentation-ideal element `[g] - [1]`. -/
noncomputable def augmentationHm1Generator (g : G) :
    ↥(tateCohomology (groupRingAugmentationIdeal (R := R) G) (-1)) := by
  refine Rep.TateLowDegree.tateHm1π (groupRingAugmentationIdeal (R := R) G)
    ⟨augmentationCochainValue g, ?_⟩
  let f := groupRingAugmentationIdealι (R := R) G
  letI : Mono f := by
    change Mono (kernel.ι (groupRingAugmentation (R := R) G))
    infer_instance
  apply (Rep.mono_iff_injective f).1 inferInstance
  rw [map_zero]
  calc
    f.hom ((Rep.norm (groupRingAugmentationIdeal (R := R) G)).hom
        (augmentationCochainValue g)) =
        (Rep.norm (Rep.leftRegular R G)).hom
          (f.hom (augmentationCochainValue g)) :=
      congrArg (fun q : groupRingAugmentationIdeal (R := R) G ⟶ Rep.leftRegular R G =>
        q.hom (augmentationCochainValue g)) (Rep.norm_comm f).symm
    _ = (Rep.norm (Rep.leftRegular R G)).hom (augmentationDifference g) := by
      rw [augmentationCochainValue_spec]
    _ = 0 := by
      rw [Rep.norm_apply, augmentationDifference, map_sub]
      have hs : MonoidAlgebra.single g (1 : R) =
          (Rep.leftRegular R G).ρ g (MonoidAlgebra.single 1 1) := by
        simp [Representation.ofMulAction_single]
      rw [hs, Representation.norm_self_apply, sub_self]

/-- The subgroup orbit sum of the augmentation difference `[k]-[1]` vanishes. -/
private theorem restrictedAugmentationCochainValue_sum_eq_zero
    (H : Subgroup G) [Fintype H] (k : H) :
    (∑ h : H, (groupRingAugmentationIdeal (R := R) G).ρ (h : G)
      (augmentationCochainValue (k : G))) = 0 := by
  let f := groupRingAugmentationIdealι (R := R) G
  letI : Mono f := by
    change Mono (kernel.ι (groupRingAugmentation (R := R) G))
    infer_instance
  apply (Rep.mono_iff_injective f).1 inferInstance
  rw [map_zero, map_sum]
  calc
    ∑ h : H, f.hom
        ((groupRingAugmentationIdeal (R := R) G).ρ (h : G)
          (augmentationCochainValue (k : G))) =
        ∑ h : H, (Rep.leftRegular R G).ρ (h : G)
          (augmentationDifference (k : G)) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Rep.hom_comm_apply f (h : G), augmentationCochainValue_spec]
    _ = 0 := by
      rw [augmentationDifference]
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      have hs : (∑ h : H,
          (Rep.leftRegular R G).ρ (h : G) (MonoidAlgebra.single (k : G) 1)) =
          ∑ h : H,
            (Rep.leftRegular R G).ρ (h : G) (MonoidAlgebra.single 1 1) := by
        simpa [Representation.ofMulAction_single] using
          (Equiv.sum_comp (Equiv.mulRight k)
            (fun h : H => MonoidAlgebra.single (h : G) (1 : R)))
      rw [hs, sub_self]

/-- The augmentation difference at an element of `H` has zero `H`-norm in the restricted ambient
augmentation ideal. -/
private theorem restrictedAugmentationCochainValue_norm (H : Subgroup G) [Fintype H]
    (k : H) :
    (Rep.norm (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).hom
      (augmentationCochainValue (k : G)) = 0 := by
  let f : Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G) ⟶
      Rep.res H.subtype (Rep.leftRegular R G) :=
    (Rep.resFunctor H.subtype).map (groupRingAugmentationIdealι (R := R) G)
  letI : Mono (groupRingAugmentationIdealι (R := R) G) := by
    change Mono (kernel.ι (groupRingAugmentation (R := R) G))
    infer_instance
  apply (Rep.mono_iff_injective (groupRingAugmentationIdealι (R := R) G)).1 inferInstance
  rw [map_zero]
  change f.hom
      ((Rep.norm (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).hom
        (augmentationCochainValue (k : G))) = 0
  calc
    f.hom ((Rep.norm (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).hom
        (augmentationCochainValue (k : G))) =
        (Rep.norm (Rep.res H.subtype (Rep.leftRegular R G))).hom
          (f.hom (augmentationCochainValue (k : G))) :=
      congrArg
        (fun q : Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G) ⟶
            Rep.res H.subtype (Rep.leftRegular R G) =>
          q.hom (augmentationCochainValue (k : G)))
        (Rep.norm_comm f).symm
    _ = (Rep.norm (Rep.res H.subtype (Rep.leftRegular R G))).hom
        (augmentationDifference (k : G)) := by
      rw [show f.hom (augmentationCochainValue (k : G)) =
          augmentationDifference (k : G) from augmentationCochainValue_spec (k : G)]
    _ = 0 := by
      rw [augmentationDifference, map_sub, Rep.norm_apply, Rep.norm_apply]
      rw [Representation.norm]
      simp only [LinearMap.coe_sum, Finset.sum_apply]
      have hs : (∑ h : H,
          (Rep.res H.subtype (Rep.leftRegular R G)).ρ h
            (MonoidAlgebra.single (k : G) 1)) =
          ∑ h : H,
            (Rep.res H.subtype (Rep.leftRegular R G)).ρ h
              (MonoidAlgebra.single 1 1) := by
        simpa [Representation.ofMulAction_single] using
          (Equiv.sum_comp (Equiv.mulRight k)
            (fun h : H => MonoidAlgebra.single (h : G) (1 : R)))
      rw [hs, sub_self]

/-- The raw degree `-2` class at `k` for the ambient trivial representation restricted to `H`. -/
private noncomputable def restrictedAugmentationRawHm2Generator
    (H : Subgroup G) [Fintype H] (k : H) :
    ↥(tateCohomology (Rep.res H.subtype (Rep.trivial R G R)) (-2)) :=
  (tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
    ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
      (i := -2)
      ((groupHomology.chainsIso₁
        (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (-1 : R))) (-1) (by simp)
      (by
        change ((forget₂ (ModuleCat R) Ab).map
          ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)))
            ((groupHomology.chainsIso₁
              (Rep.res H.subtype (Rep.trivial R G R))).inv
                (Finsupp.single k (-1 : R))) = 0
        change (groupHomology.inhomogeneousChains
            (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
            ((groupHomology.chainsIso₁
              (Rep.res H.subtype (Rep.trivial R G R))).inv
                (Finsupp.single k (-1 : R))) = 0
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          groupHomology.eq_d₁₀_comp_inv]
        rw [ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [show (ModuleCat.Hom.hom (groupHomology.d₁₀
            (Rep.res H.subtype (Rep.trivial R G R))))
            (Finsupp.single k (-1 : R)) = 0 from by
          rw [groupHomology.d₁₀_single]
          show (-1 : R) - (-1) = 0
          simp]
        simp))

/-- The degree `-1` Tate class for a subgroup `H`, represented in the restricted ambient
augmentation ideal by `[k] - [1]`. -/
noncomputable def restrictedAugmentationHm1Generator (H : Subgroup G) [Fintype H]
    (k : H) :
    ↥(tateCohomology (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) (-1)) :=
  TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact (R := R) G)) (-2)
    (restrictedAugmentationRawHm2Generator H k)

/-- The restricted categorical augmentation connecting map represents its raw generator by the
augmentation difference `[k]-[1]`. -/
theorem restrictedAugmentationHm1Generator_eq_π
    (H : Subgroup G) [Fintype H] (k : H) :
    restrictedAugmentationHm1Generator H k =
      Rep.TateLowDegree.tateHm1π
        (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
          ⟨augmentationCochainValue (k : G),
            restrictedAugmentationCochainValue_norm H k⟩ := by
  let z₃ := (groupHomology.chainsIso₁
    (Rep.res H.subtype (Rep.trivial R G R))).inv
      (Finsupp.single k (-1 : R))
  let z₂ := (groupHomology.chainsIso₁
    (Rep.res H.subtype (Rep.leftRegular R G))).inv
      (Finsupp.single k (-MonoidAlgebra.single (k : G) 1))
  have hz₃ : ConcreteCategory.hom
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)) z₃ = 0 := by
    change (groupHomology.inhomogeneousChains
        (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
        ((groupHomology.chainsIso₁
          (Rep.res H.subtype (Rep.trivial R G R))).inv
            (Finsupp.single k (-1 : R))) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      groupHomology.eq_d₁₀_comp_inv]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show (ModuleCat.Hom.hom (groupHomology.d₁₀
        (Rep.res H.subtype (Rep.trivial R G R))))
        (Finsupp.single k (-1 : R)) = 0 from by
      rw [groupHomology.d₁₀_single]
      show (-1 : R) - (-1) = 0
      simp]
    simp
  have hz₂ : ConcreteCategory.hom
      ((tateComplex.map
        ((groupRingAugmentationShortComplex (R := R) G).map
          (Rep.resFunctor H.subtype)).g).f (-2)) z₂ = z₃ := by
    change (groupHomology.chainsMap (MonoidHom.id H)
        ((Rep.resFunctor H.subtype).map
          (groupRingAugmentationShortComplex (R := R) G).g)).f 1
          ((groupHomology.chainsIso₁
            (Rep.res H.subtype (Rep.leftRegular R G))).inv
              (Finsupp.single k (-MonoidAlgebra.single (k : G) 1))) =
      (groupHomology.chainsIso₁
        (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (-1 : R))
    exact Finsupp.ext fun x => by
      by_cases hx : x 0 = k
      · simp [groupHomology.chainsIso₁, groupRingAugmentationShortComplex,
          groupRingAugmentation, hx]
        rw [Finsupp.sum_neg_index (fun _ => rfl)]
        simp
      · simp [groupHomology.chainsIso₁, groupRingAugmentationShortComplex,
          groupRingAugmentation, hx]
  have hd : (groupRingAugmentationIdealι (R := R) G).hom
        (augmentationCochainValue (k : G)) =
      -(groupHomology.d₁₀ (Rep.res H.subtype (Rep.leftRegular R G))
        (Finsupp.single k (MonoidAlgebra.single (k : G) 1))) := by
    rw [augmentationCochainValue_spec, augmentationDifference,
      groupHomology.d₁₀_single]
    rw [show (Rep.res H.subtype (Rep.leftRegular R G)).ρ k⁻¹
        (MonoidAlgebra.single (k : G) 1) =
        MonoidAlgebra.single 1 (1 : R) from by
      show Representation.ofMulAction R G G (((k⁻¹ : H) : G))
        (MonoidAlgebra.single (k : G) 1) = _
      rw [Representation.ofMulAction_single]
      simp]
    show MonoidAlgebra.single (k : G) (1 : R) - MonoidAlgebra.single 1 1 = _
    abel
  have hz₁ : ConcreteCategory.hom
      ((tateComplex.map
        ((Rep.resFunctor H.subtype).map
          (groupRingAugmentationShortComplex (R := R) G).f)).f (-1))
        (ConcreteCategory.hom
          (groupHomology.chainsIso₀
            (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).inv
          (augmentationCochainValue (k : G))) =
      ConcreteCategory.hom
        ((tateComplex (Rep.res H.subtype (Rep.leftRegular R G))).d (-2) (-1)) z₂ := by
    change (groupHomology.chainsMap (MonoidHom.id H)
        ((Rep.resFunctor H.subtype).map
          (groupRingAugmentationShortComplex (R := R) G).f)).f 0
          ((groupHomology.chainsIso₀
            (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).inv
              (augmentationCochainValue (k : G))) =
      (groupHomology.inhomogeneousChains
        (Rep.res H.subtype (Rep.leftRegular R G))).d 1 0
          ((groupHomology.chainsIso₁
            (Rep.res H.subtype (Rep.leftRegular R G))).inv
              (Finsupp.single k (-MonoidAlgebra.single (k : G) 1)))
    refine Finsupp.ext fun _ => ?_
    conv_rhs =>
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        groupHomology.eq_d₁₀_comp_inv]
    simp [groupHomology.chainsIso₀]
    change (Finsupp.single default
        ((groupRingAugmentationIdealι (R := R) G).hom
          (augmentationCochainValue (k : G)))) _ = _
    rw [hd]
    simp
  unfold restrictedAugmentationHm1Generator restrictedAugmentationRawHm2Generator
  exact Rep.TateLowDegree.tateDeltaHm2Hm1_raw_apply_stable
    ((Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact (R := R) G))
      z₃ hz₃ z₂ hz₂ (augmentationCochainValue (k : G)) hz₁
        (restrictedAugmentationCochainValue_norm H k)

/-- The augmentation connecting map sends the raw degree `-2` generator at `g` to the
augmentation-ideal class represented by `[g] - [1]`. -/
theorem augmentation_delta_raw_generator (g : G) :
    TateCohomology.δ (groupRingAugmentationShortExact (R := R) G) (-2)
        ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((groupHomology.chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-1))) (-1) (by simp)
            (by
              change (groupHomology.inhomogeneousChains (Rep.trivial R G R)).d 1 0
                  ((groupHomology.chainsIso₁ (Rep.trivial R G R)).inv
                    (Finsupp.single g (-1))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
                groupHomology.eq_d₁₀_comp_inv]
              simp))) =
      augmentationHm1Generator g := by
  let z₃ := (groupHomology.chainsIso₁ (Rep.trivial R G R)).inv
    (Finsupp.single g (-1))
  let z₂ := (groupHomology.chainsIso₁ (Rep.leftRegular R G)).inv
    (Finsupp.single g (-MonoidAlgebra.single g 1))
  have hz₃ : ConcreteCategory.hom
      ((tateComplex (Rep.trivial R G R)).d (-2) (-1)) z₃ = 0 := by
    change (groupHomology.inhomogeneousChains (Rep.trivial R G R)).d 1 0
        ((groupHomology.chainsIso₁ (Rep.trivial R G R)).inv
          (Finsupp.single g (-1))) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      groupHomology.eq_d₁₀_comp_inv]
    simp
  have hz₂ : ConcreteCategory.hom
      ((tateComplex.map (groupRingAugmentationShortComplex (R := R) G).g).f (-2)) z₂ = z₃ := by
    change (groupHomology.chainsMap (MonoidHom.id G)
        (groupRingAugmentationShortComplex (R := R) G).g).f 1
          ((groupHomology.chainsIso₁ (Rep.leftRegular R G)).inv
            (Finsupp.single g (-MonoidAlgebra.single g 1))) =
      (groupHomology.chainsIso₁ (Rep.trivial R G R)).inv
        (Finsupp.single g (-1))
    exact Finsupp.ext fun x => by
      by_cases hx : x 0 = g
      · simp [groupHomology.chainsIso₁, groupRingAugmentationShortComplex,
          groupRingAugmentation, hx]
        rw [Finsupp.sum_neg_index (fun _ => rfl)]
        simp
      · simp [groupHomology.chainsIso₁, groupRingAugmentationShortComplex,
          groupRingAugmentation, hx]
  have hraw : (groupRingAugmentationIdealι (R := R) G).hom (augmentationCochainValue g) =
        groupHomology.d₁₀ (Rep.leftRegular R G)
          (Finsupp.single g (-MonoidAlgebra.single g 1)) := by
    rw [augmentationCochainValue_spec, augmentationDifference,
      groupHomology.d₁₀_single]
    simp [Representation.ofMulAction_single]
    abel
  have hz₁ : ConcreteCategory.hom
      ((tateComplex.map (groupRingAugmentationShortComplex (R := R) G).f).f (-1))
        (ConcreteCategory.hom
          (groupHomology.chainsIso₀ (groupRingAugmentationIdeal (R := R) G)).inv
          (augmentationCochainValue g)) =
      ConcreteCategory.hom
        ((tateComplex (Rep.leftRegular R G)).d (-2) (-1)) z₂ := by
    change (groupHomology.chainsMap (MonoidHom.id G)
        (groupRingAugmentationShortComplex (R := R) G).f).f 0
          ((groupHomology.chainsIso₀ (groupRingAugmentationIdeal (R := R) G)).inv
            (augmentationCochainValue g)) =
      (groupHomology.inhomogeneousChains (Rep.leftRegular R G)).d 1 0
        ((groupHomology.chainsIso₁ (Rep.leftRegular R G)).inv
          (Finsupp.single g (-MonoidAlgebra.single g 1)))
    exact Finsupp.ext fun _ => by
      conv_rhs =>
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          groupHomology.eq_d₁₀_comp_inv]
      simp [groupHomology.chainsIso₀, groupRingAugmentationShortComplex, hraw]
  have hnorm : ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexHm1 (groupRingAugmentationIdeal (R := R) G)).g
        (augmentationCochainValue g) = 0 := by
    let f := groupRingAugmentationIdealι (R := R) G
    letI : Mono f := by
      change Mono (kernel.ι (groupRingAugmentation (R := R) G))
      infer_instance
    apply (Rep.mono_iff_injective f).1 inferInstance
    rw [map_zero]
    calc
      f.hom ((Rep.norm (groupRingAugmentationIdeal (R := R) G)).hom
          (augmentationCochainValue g)) =
          (Rep.norm (Rep.leftRegular R G)).hom
            (f.hom (augmentationCochainValue g)) :=
        congrArg (fun q : groupRingAugmentationIdeal (R := R) G ⟶ Rep.leftRegular R G =>
          q.hom (augmentationCochainValue g)) (Rep.norm_comm f).symm
      _ = (Rep.norm (Rep.leftRegular R G)).hom (augmentationDifference g) := by
        rw [augmentationCochainValue_spec]
      _ = 0 := by
        rw [Rep.norm_apply, augmentationDifference, map_sub]
        have hs : MonoidAlgebra.single g (1 : R) =
            (Rep.leftRegular R G).ρ g (MonoidAlgebra.single 1 1) := by
          simp [Representation.ofMulAction_single]
        rw [hs, Representation.norm_self_apply, sub_self]
  change _ = Rep.TateLowDegree.tateHm1π (groupRingAugmentationIdeal (R := R) G)
    ⟨augmentationCochainValue g, hnorm⟩
  exact Rep.TateLowDegree.tateDeltaHm2Hm1_raw_apply_stable
    (groupRingAugmentationShortExact (R := R) G) z₃ hz₃ z₂ hz₂
      (augmentationCochainValue g) hz₁ hnorm

/-- The class-module connecting map sends the augmentation generator to the invariant raw
Nakayama cocycle sum. -/
theorem classModule_delta_augmentationHm1Generator
    (A : Rep R G) (c : groupCohomology.cocycles₂ A) (g : G)
    (hinv : ∀ x : G,
      A.ρ x (∑ h : G, c (h, g)) = ∑ h : G, c (h, g)) :
    TateCohomology.δ (tateClassModuleShortExact A c) (-1)
        (augmentationHm1Generator g) =
      Rep.TateLowDegree.tateH0π A
        ⟨∑ h : G, c (h, g), by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact hinv⟩ := by
  have hnorm : ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexHm1 (groupRingAugmentationIdeal (R := R) G)).g
        (augmentationCochainValue g) = 0 := by
    let f := groupRingAugmentationIdealι (R := R) G
    letI : Mono f := by
      change Mono (kernel.ι (groupRingAugmentation (R := R) G))
      infer_instance
    apply (Rep.mono_iff_injective f).1 inferInstance
    rw [map_zero]
    calc
      f.hom ((Rep.norm (groupRingAugmentationIdeal (R := R) G)).hom
          (augmentationCochainValue g)) =
          (Rep.norm (Rep.leftRegular R G)).hom
            (f.hom (augmentationCochainValue g)) :=
        congrArg (fun q : groupRingAugmentationIdeal (R := R) G ⟶ Rep.leftRegular R G =>
          q.hom (augmentationCochainValue g)) (Rep.norm_comm f).symm
      _ = (Rep.norm (Rep.leftRegular R G)).hom (augmentationDifference g) := by
        rw [augmentationCochainValue_spec]
      _ = 0 := by
        rw [Rep.norm_apply, augmentationDifference, map_sub]
        have hs : MonoidAlgebra.single g (1 : R) =
            (Rep.leftRegular R G).ρ g (MonoidAlgebra.single 1 1) := by
          simp [Representation.ofMulAction_single]
        rw [hs, Representation.norm_self_apply, sub_self]
  let x₂ : tateClassModule A c :=
    (c (1, 1), augmentationCochainValue g)
  let x₁ : A := ∑ h : G, c (h, g)
  have hx₂ : ConcreteCategory.hom (tateClassModuleShortComplex A c).g x₂ =
      augmentationCochainValue g := by
    rfl
  have hx₁ : ConcreteCategory.hom (tateClassModuleShortComplex A c).f x₁ =
      ConcreteCategory.hom (Rep.norm (tateClassModule A c)) x₂ := by
    calc
      _ = (x₁, 0) := rfl
      _ = ∑ h : G, classModuleAction A c h x₂ := by
        apply Prod.ext
        · simp only [Prod.fst_sum]
          change (∑ h : G, c (h, g)) =
            ∑ h : G, (A.ρ h (c (1, 1)) +
              classModuleTwist A c h (augmentationCochainValue g))
          simp_rw [classModuleTwist_augmentationCochainValue]
          apply Finset.sum_congr rfl
          intro h _
          rw [groupCohomology.cocycles₂_map_one_snd c h]
          abel
        · simp only [Prod.snd_sum]
          change 0 = ∑ h : G,
            (groupRingAugmentationIdeal (R := R) G).ρ h (augmentationCochainValue g)
          let f := groupRingAugmentationIdealι (R := R) G
          letI : Mono f := by
            change Mono (kernel.ι (groupRingAugmentation (R := R) G))
            infer_instance
          apply (Rep.mono_iff_injective f).1 inferInstance
          rw [map_zero, map_sum]
          symm
          calc
            ∑ h : G, f.hom
                ((groupRingAugmentationIdeal (R := R) G).ρ h (augmentationCochainValue g)) =
                ∑ h : G, (Rep.leftRegular R G).ρ h (augmentationDifference g) := by
              apply Finset.sum_congr rfl
              intro h _
              rw [Rep.hom_comm_apply f h, augmentationCochainValue_spec]
            _ = 0 := by
              rw [augmentationDifference]
              simp_rw [map_sub]
              rw [Finset.sum_sub_distrib]
              have hs : (∑ h : G,
                  (Rep.leftRegular R G).ρ h (MonoidAlgebra.single g 1)) =
                  ∑ h : G,
                    (Rep.leftRegular R G).ρ h (MonoidAlgebra.single 1 1) := by
                simpa [Representation.ofMulAction_single] using
                  (Equiv.sum_comp (Equiv.mulRight g)
                    (fun h : G => MonoidAlgebra.single h (1 : R)))
              rw [hs, sub_self]
      _ = _ := by
        change (∑ h : G, classModuleAction A c h x₂) =
          (∑ h : G, classModuleAction A c h) x₂
        symm
        classical
        generalize (Finset.univ : Finset G) = s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change classModuleAction A c a x₂ +
                (∑ h ∈ s, classModuleAction A c h) x₂ =
              classModuleAction A c a x₂ +
                ∑ h ∈ s, classModuleAction A c h x₂
            rw [ih]
  have hx₁cycle : ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 A).g x₁ = 0 := by
    change (fun x : G => A.ρ x x₁ - x₁) = 0
    funext x
    rw [hinv]
    simp [x₁]
  change TateCohomology.δ (tateClassModuleShortExact A c) (-1)
      (Rep.TateLowDegree.tateHm1π (groupRingAugmentationIdeal (R := R) G)
        ⟨augmentationCochainValue g, hnorm⟩) =
    Rep.TateLowDegree.tateH0π A ⟨x₁, hx₁cycle⟩
  exact Rep.TateLowDegree.tateDeltaHm1H0_apply_stable
    (tateClassModuleShortExact A c) ⟨augmentationCochainValue g, hnorm⟩
      x₂ hx₂ x₁ hx₁ hx₁cycle

/-- After restriction to `H`, the class-module connecting map sends the augmentation generator at
`k` to the invariant subgroup sum of the defining two-cocycle. -/
theorem restrictedClassModule_delta_augmentationHm1Generator
    (A : Rep R G) (c : groupCohomology.cocycles₂ A)
    (H : Subgroup G) [Fintype H] (k : H)
    (hinv : ∀ x : H,
      A.ρ (x : G) (∑ h : H, c ((h : G), (k : G))) =
        ∑ h : H, c ((h : G), (k : G))) :
    TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)) (-1)
        (restrictedAugmentationHm1Generator H k) =
      Rep.TateLowDegree.tateH0π (Rep.res H.subtype A)
        ⟨∑ h : H, c ((h : G), (k : G)), by
          rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
          exact hinv⟩ := by
  rw [restrictedAugmentationHm1Generator_eq_π]
  let x₂ : Rep.res H.subtype (tateClassModule A c) :=
    (c (1, 1), augmentationCochainValue (k : G))
  let x₁ : Rep.res H.subtype A := ∑ h : H, c ((h : G), (k : G))
  have hx₂ : ConcreteCategory.hom
      ((tateClassModuleShortComplex A c).map (Rep.resFunctor H.subtype)).g x₂ =
        augmentationCochainValue (k : G) := by
    rfl
  have hx₁ : ConcreteCategory.hom
      ((tateClassModuleShortComplex A c).map (Rep.resFunctor H.subtype)).f x₁ =
        ConcreteCategory.hom (Rep.norm (Rep.res H.subtype (tateClassModule A c))) x₂ := by
    calc
      _ = (x₁, 0) := rfl
      _ = ∑ h : H, classModuleAction A c (h : G) x₂ := by
        apply Prod.ext
        · simp only [Prod.fst_sum]
          change (∑ h : H, c ((h : G), (k : G))) =
            ∑ h : H, (A.ρ (h : G) (c (1, 1)) +
              classModuleTwist A c (h : G)
                (augmentationCochainValue (k : G)))
          simp_rw [classModuleTwist_augmentationCochainValue]
          apply Finset.sum_congr rfl
          intro h _
          rw [groupCohomology.cocycles₂_map_one_snd c (h : G)]
          abel
        · simp only [Prod.snd_sum]
          change 0 = ∑ h : H,
            (groupRingAugmentationIdeal (R := R) G).ρ (h : G)
              (augmentationCochainValue (k : G))
          exact (restrictedAugmentationCochainValue_sum_eq_zero H k).symm
      _ = _ := by
        change (∑ h : H, classModuleAction A c (h : G) x₂) =
          (∑ h : H, classModuleAction A c (h : G)) x₂
        symm
        classical
        generalize (Finset.univ : Finset H) = s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change classModuleAction A c (a : G) x₂ +
                (∑ h ∈ s, classModuleAction A c (h : G)) x₂ =
              classModuleAction A c (a : G) x₂ +
                ∑ h ∈ s, classModuleAction A c (h : G) x₂
            rw [ih]
  have hx₁cycle : ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (Rep.res H.subtype A)).g x₁ = 0 := by
    change (fun x : H => A.ρ (x : G) x₁ - x₁) = 0
    funext x
    rw [hinv]
    simp [x₁]
  change TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)) (-1)
      (Rep.TateLowDegree.tateHm1π
        (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
          ⟨augmentationCochainValue (k : G),
            restrictedAugmentationCochainValue_norm H k⟩) =
    Rep.TateLowDegree.tateH0π (Rep.res H.subtype A) ⟨x₁, hx₁cycle⟩
  exact Rep.TateLowDegree.tateDeltaHm1H0_apply_stable
    ((Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c))
      ⟨augmentationCochainValue (k : G),
        restrictedAugmentationCochainValue_norm H k⟩
      x₂ hx₂ x₁ hx₁ hx₁cycle

/-- The canonical class in `Ĥ¹(H, Res I_G)`, represented by the augmentation connecting
one-cocycle `h ↦ [h]-[1]`. -/
noncomputable def augmentationConnectingGenerator (H : Subgroup G) [Fintype H] :
    ↥(tateCohomology (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) 1) :=
  (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).inv.app
    (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
      (groupCohomology.H1π _ (augmentationCocycle H))

/-- The class-module extension restricted to a subgroup. -/
private noncomputable abbrev restrictedClassModuleShortComplex (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (H : Subgroup G) : ShortComplex (Rep R H) :=
  (tateClassModuleShortComplex A c).map (Rep.resFunctor H.subtype)

/-- Restriction preserves short exactness of the class-module extension. -/
private theorem restrictedClassModuleShortExact (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (H : Subgroup G) :
    (restrictedClassModuleShortComplex A c H).ShortExact :=
  (Rep.shortExact_res H.subtype).2 (tateClassModuleShortExact A c)

/-- The degree-one connecting morphism for the class-module extension after restriction to a
finite subgroup `H`. -/
noncomputable def classModuleConnecting (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (H : Subgroup G) [Fintype H] :
    tateCohomology (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) 1 ⟶
      tateCohomology (Rep.res H.subtype A) 2 := by
  exact (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).hom.app
      (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) ≫
    groupCohomology.δ (restrictedClassModuleShortExact A c H) 1 2 rfl ≫
      (TateCohomology.isoGroupCohomology (R := R) (G := H) 2).inv.app
        (Rep.res H.subtype A)

/-- Restrict a two-cocycle to a subgroup, retaining the concrete cocycle representative. -/
private noncomputable def restrictedClassCocycle (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (H : Subgroup G) :
    groupCohomology.cocycles₂ (Rep.res H.subtype A) :=
  groupCohomology.mapCocycles₂ H.subtype (𝟙 _) c

/-- The class-module connecting map sends the augmentation cocycle to the restriction of the
two-cocycle defining the extension. -/
private theorem classModuleConnecting_augmentation (A : Rep R G)
    (c : groupCohomology.cocycles₂ A) (H : Subgroup G) [Fintype H] :
    classModuleConnecting A c H (augmentationConnectingGenerator H) =
      (TateCohomology.isoGroupCohomology (R := R) (G := H) 2).inv.app
        (Rep.res H.subtype A)
          (groupCohomology.H2π _ (restrictedClassCocycle A c H)) := by
  let S := restrictedClassModuleShortComplex A c H
  let y : H → S.X₂ := fun h =>
    (c ((h : G), 1), augmentationCochainValue (h : G))
  have hy : S.g.hom ∘ y = augmentationCocycle H := by
    funext h
    rfl
  let x : H × H → S.X₁ := fun gh => c ((gh.1 : G), (gh.2 : G))
  have hx : S.f.hom ∘ x = groupCohomology.d₁₂ S.X₂ y := by
    funext gh
    rcases gh with ⟨g, h⟩
    rw [groupCohomology.d₁₂_hom_apply]
    apply Prod.ext
    · change c ((g : G), (h : G)) =
        A.ρ (g : G) (c ((h : G), 1)) +
          classModuleTwist A c (g : G) (augmentationCochainValue (h : G)) -
            c (((g * h : H) : G), 1) + c ((g : G), 1)
      rw [classModuleTwist_augmentationCochainValue]
      have hc := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2
        (g : G) (h : G) 1
      simp only [mul_one] at hc
      have hc' : A.ρ (g : G) (c ((h : G), 1)) = c (((g * h : H) : G), 1) :=
        (add_right_cancel hc).symm
      rw [hc']
      abel
    · have hz0 := (groupCohomology.mem_cocycles₁_iff
        (⇑(augmentationCocycle (R := R) H))).1
        (augmentationCocycle (R := R) H).2 g h
      have hz : augmentationCochainValue (((g * h : H) : G)) =
          (groupRingAugmentationIdeal (R := R) G).ρ (g : G)
              (augmentationCochainValue (h : G)) +
            augmentationCochainValue (g : G) := hz0
      have hgoal : (0 : groupRingAugmentationIdeal (R := R) G) =
          (groupRingAugmentationIdeal (R := R) G).ρ (g : G)
              (augmentationCochainValue (h : G)) -
            augmentationCochainValue (((g * h : H) : G)) +
              augmentationCochainValue (g : G) := by
        rw [hz]
        abel
      exact hgoal
  have hδ := groupCohomology.δ₁_apply (restrictedClassModuleShortExact A c H)
    (augmentationCocycle H) y hy x hx
  have hcancel :
      (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).hom.app
          (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
          (augmentationConnectingGenerator H) =
        groupCohomology.H1π S.X₃ (augmentationCocycle H) := by
    rw [augmentationConnectingGenerator]
    exact ((TateCohomology.isoGroupCohomology
      (R := R) (G := H) 1).app
        (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))).inv_hom_id_apply _
  dsimp only [classModuleConnecting]
  simp only [ConcreteCategory.comp_apply]
  apply congrArg ((TateCohomology.isoGroupCohomology
    (R := R) (G := H) 2).inv.app (Rep.res H.subtype A))
  rw [hcancel]
  calc
    _ = groupCohomology.H2π S.X₁
        ⟨x, groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂
          (restrictedClassModuleShortExact A c H) hx⟩ := by
      convert hδ using 1
      congr
    _ = groupCohomology.H2π (Rep.res H.subtype A)
        (restrictedClassCocycle A c H) := by
      apply congrArg (groupCohomology.H2π (Rep.res H.subtype A))
      apply groupCohomology.cocycles₂_ext
      intro g h
      rfl

/-- The class-module connecting map sends the canonical augmentation generator to the restriction
of the Tate class defining the extension. -/
theorem classModule_connecting_generator (A : Rep R G)
    (u : ↥(tateCohomology A 2)) (H : Subgroup G) [Fintype H] :
    classModuleConnecting A (tateH2Representative A u) H
        (augmentationConnectingGenerator H) =
      tateRes2 A H u := by
  rw [classModuleConnecting_augmentation]
  change (TateCohomology.isoGroupCohomology (R := R) (G := H) 2).inv.app
      (Rep.res H.subtype A)
        (groupCohomology.H2π (Rep.res H.subtype A)
          (restrictedClassCocycle A (tateH2Representative A u) H)) =
    (TateCohomology.isoGroupCohomology (R := R) (G := H) 2).inv.app
      (Rep.res H.subtype A)
        ((groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A
          ((TateCohomology.isoGroupCohomology
            (R := R) (G := G) 2).hom.app A u))
  apply congrArg ((TateCohomology.isoGroupCohomology
    (R := R) (G := H) 2).inv.app (Rep.res H.subtype A))
  calc
    _ = groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 2
        (groupCohomology.H2π A (tateH2Representative A u).1) := by
      symm
      simpa only [restrictedClassCocycle] using
        (groupCohomology.H2π_comp_map_apply (f := H.subtype)
          (φ := 𝟙 (Rep.res H.subtype A)) (tateH2Representative A u).1)
    _ = (groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A
        (groupCohomology.H2π A (tateH2Representative A u).1) := rfl
    _ = _ := congrArg
      ((groupCohomology.resNatTrans (k := R) (f := H.subtype) 2).app A)
      (tateH2Representative A u).property

/-! ## Low-degree vanishing ingredients -/

/-- A fixed representative of the right coset of `g` modulo `H`. -/
private noncomputable def classModuleCosetRepresentative {K : Type u} [Group K]
    (H : Subgroup K) (g : K) : K :=
  Quotient.out (Quot.mk (QuotientGroup.rightRel H) g)

/-- The chosen representative differs from `g` by left multiplication by an element of `H`. -/
private theorem classModuleCosetRepresentative_mem {K : Type u} [Group K]
    (H : Subgroup K) (g : K) :
    classModuleCosetRepresentative H g * g⁻¹ ∈ H := by
  have hq : Quot.mk (QuotientGroup.rightRel H) (classModuleCosetRepresentative H g) =
      Quot.mk (QuotientGroup.rightRel H) g :=
    Quotient.out_eq _
  have hm : g * (classModuleCosetRepresentative H g)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact hq)
  simpa only [mul_inv_rev, inv_inv] using H.inv_mem hm

/-- The subgroup coordinate of `g` relative to its chosen right-coset representative. -/
private noncomputable def classModuleSubgroupCoordinate {K : Type u} [Group K]
    (H : Subgroup K) (g : K) : H :=
  ⟨classModuleCosetRepresentative H g * g⁻¹, classModuleCosetRepresentative_mem H g⟩

/-- The subgroup coordinate reconstructs the original group element. -/
private theorem classModuleSubgroupCoordinate_spec {K : Type u} [Group K]
    (H : Subgroup K) (g : K) :
    (classModuleSubgroupCoordinate H g : K)⁻¹ * classModuleCosetRepresentative H g = g := by
  simp [classModuleSubgroupCoordinate]

/-- Left multiplication by a subgroup element does not change the chosen right-coset
representative. -/
private theorem classModuleCosetRepresentative_smul {K : Type u} [Group K]
    (H : Subgroup K) (h : H) (g : K) :
    classModuleCosetRepresentative H ((h : K)⁻¹ * g) =
      classModuleCosetRepresentative H g := by
  apply congrArg Quotient.out
  apply Quotient.sound
  exact QuotientGroup.rightRel_apply.2 (by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h.property)

/-- Left multiplication updates the subgroup coordinate by right multiplication. -/
private theorem classModuleSubgroupCoordinate_smul {K : Type u} [Group K]
    (H : Subgroup K) (h : H) (g : K) :
    classModuleSubgroupCoordinate H ((h : K)⁻¹ * g) =
      classModuleSubgroupCoordinate H g * h := by
  apply Subtype.ext
  simp [classModuleSubgroupCoordinate, classModuleCosetRepresentative_smul, mul_assoc]

/-- Contracting primitive for a one-cocycle with values in the restricted ambient group ring. -/
private noncomputable def leftRegularH1Primitive (H : Subgroup G)
    (z : groupCohomology.cocycles₁ (Rep.res H.subtype (Rep.leftRegular R G))) :
    Rep.res H.subtype (Rep.leftRegular R G) :=
  show MonoidAlgebra R G from
    MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm fun g =>
      (z (classModuleSubgroupCoordinate H g) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H g)

/-- The explicit one-cochain primitive has coboundary equal to the original one-cocycle. -/
private theorem leftRegularH1Primitive_spec (H : Subgroup G)
    (z : groupCohomology.cocycles₁ (Rep.res H.subtype (Rep.leftRegular R G))) :
    groupCohomology.d₀₁ (Rep.res H.subtype (Rep.leftRegular R G))
      (leftRegularH1Primitive H z) = z := by
  funext h
  ext g
  rw [groupCohomology.d₀₁_hom_apply]
  change ((Rep.leftRegular R G).ρ (h : G) (leftRegularH1Primitive H z) :
      MonoidAlgebra R G).coeff g -
    (leftRegularH1Primitive H z : MonoidAlgebra R G).coeff g =
      (z h : MonoidAlgebra R G).coeff g
  rw [Representation.coeff_ofMulAction]
  simp only [leftRegularH1Primitive, MonoidAlgebra.coeff_ofCoeff, smul_eq_mul]
  change (z (classModuleSubgroupCoordinate H ((h : G)⁻¹ * g)) :
      MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H ((h : G)⁻¹ * g)) -
    (z (classModuleSubgroupCoordinate H g) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H g) = (z h : MonoidAlgebra R G).coeff g
  rw [classModuleCosetRepresentative_smul, classModuleSubgroupCoordinate_smul]
  have hz := (groupCohomology.mem_cocycles₁_iff (⇑z)).1 z.2
    (classModuleSubgroupCoordinate H g) h
  have hz' := congrArg (fun q : MonoidAlgebra R G =>
    q.coeff (classModuleCosetRepresentative H g)) hz
  change (z (classModuleSubgroupCoordinate H g * h) : MonoidAlgebra R G).coeff
      (classModuleCosetRepresentative H g) =
    (((Rep.leftRegular R G).ρ (classModuleSubgroupCoordinate H g : G) (z h) :
      MonoidAlgebra R G) + z (classModuleSubgroupCoordinate H g)).coeff
        (classModuleCosetRepresentative H g) at hz'
  rw [MonoidAlgebra.coeff_add] at hz'
  change (z (classModuleSubgroupCoordinate H g * h) : MonoidAlgebra R G).coeff
      (classModuleCosetRepresentative H g) =
    ((Rep.leftRegular R G).ρ (classModuleSubgroupCoordinate H g : G) (z h) :
      MonoidAlgebra R G).coeff (classModuleCosetRepresentative H g) +
        (z (classModuleSubgroupCoordinate H g) : MonoidAlgebra R G).coeff
          (classModuleCosetRepresentative H g) at hz'
  rw [Representation.coeff_ofMulAction] at hz'
  simp only [smul_eq_mul] at hz'
  rw [classModuleSubgroupCoordinate_spec] at hz'
  linear_combination hz'

/-- The first ordinary cohomology of the restricted ambient group ring vanishes. -/
private theorem groupCohomologyH1_leftRegular_isZero (H : Subgroup G) [Fintype H] :
    IsZero (groupCohomology (Rep.res H.subtype (Rep.leftRegular R G)) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  intro q r
  have hq : q = 0 := by
    induction q using groupCohomology.H1_induction_on with
    | h z =>
        rw [groupCohomology.H1π_eq_zero_iff]
        exact ⟨leftRegularH1Primitive H z, leftRegularH1Primitive_spec H z⟩
  have hr : r = 0 := by
    induction r using groupCohomology.H1_induction_on with
    | h z =>
        rw [groupCohomology.H1π_eq_zero_iff]
        exact ⟨leftRegularH1Primitive H z, leftRegularH1Primitive_spec H z⟩
  rw [hq, hr]

/-- Contracting primitive for a two-cocycle with values in the restricted ambient group ring. -/
private noncomputable def leftRegularH2Primitive (H : Subgroup G)
    (c : groupCohomology.cocycles₂ (Rep.res H.subtype (Rep.leftRegular R G))) :
    H → Rep.res H.subtype (Rep.leftRegular R G) := fun h =>
  show MonoidAlgebra R G from
    MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm fun g =>
      (c (classModuleSubgroupCoordinate H g, h) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H g)

/-- The explicit one-cochain primitive has coboundary equal to the original two-cocycle. -/
private theorem leftRegularH2Primitive_spec (H : Subgroup G)
    (c : groupCohomology.cocycles₂ (Rep.res H.subtype (Rep.leftRegular R G))) :
    groupCohomology.d₁₂ (Rep.res H.subtype (Rep.leftRegular R G))
      (leftRegularH2Primitive H c) = c := by
  funext gh
  rcases gh with ⟨g, h⟩
  ext j
  rw [groupCohomology.d₁₂_hom_apply]
  change ((Rep.leftRegular R G).ρ (g : G) (leftRegularH2Primitive H c h) :
      MonoidAlgebra R G).coeff j -
      (leftRegularH2Primitive H c (g * h) : MonoidAlgebra R G).coeff j +
        (leftRegularH2Primitive H c g : MonoidAlgebra R G).coeff j =
          (c (g, h) : MonoidAlgebra R G).coeff j
  rw [Representation.coeff_ofMulAction]
  simp only [leftRegularH2Primitive, MonoidAlgebra.coeff_ofCoeff, smul_eq_mul]
  change (c (classModuleSubgroupCoordinate H ((g : G)⁻¹ * j), h) :
      MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H ((g : G)⁻¹ * j)) -
    (c (classModuleSubgroupCoordinate H j, g * h) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H j) +
      (c (classModuleSubgroupCoordinate H j, g) : MonoidAlgebra R G).coeff
          (classModuleCosetRepresentative H j) = (c (g, h) : MonoidAlgebra R G).coeff j
  rw [classModuleCosetRepresentative_smul, classModuleSubgroupCoordinate_smul]
  have hc := (groupCohomology.mem_cocycles₂_iff (⇑c)).1 c.2
    (classModuleSubgroupCoordinate H j) g h
  have hc' := congrArg (fun q : MonoidAlgebra R G =>
    q.coeff (classModuleCosetRepresentative H j)) hc
  change ((c (classModuleSubgroupCoordinate H j * g, h) : MonoidAlgebra R G) +
      c (classModuleSubgroupCoordinate H j, g)).coeff
        (classModuleCosetRepresentative H j) =
    (((Rep.leftRegular R G).ρ (classModuleSubgroupCoordinate H j : G) (c (g, h)) :
      MonoidAlgebra R G) + c (classModuleSubgroupCoordinate H j, g * h)).coeff
        (classModuleCosetRepresentative H j) at hc'
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add] at hc'
  change (c (classModuleSubgroupCoordinate H j * g, h) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H j) +
      (c (classModuleSubgroupCoordinate H j, g) : MonoidAlgebra R G).coeff
        (classModuleCosetRepresentative H j) =
    ((Rep.leftRegular R G).ρ (classModuleSubgroupCoordinate H j : G) (c (g, h)) :
      MonoidAlgebra R G).coeff (classModuleCosetRepresentative H j) +
        (c (classModuleSubgroupCoordinate H j, g * h) : MonoidAlgebra R G).coeff
          (classModuleCosetRepresentative H j) at hc'
  rw [Representation.coeff_ofMulAction] at hc'
  simp only [smul_eq_mul] at hc'
  rw [classModuleSubgroupCoordinate_spec] at hc'
  linear_combination hc'

/-- The second ordinary cohomology of the restricted ambient group ring vanishes. -/
private theorem groupCohomologyH2_leftRegular_isZero (H : Subgroup G) [Fintype H] :
    IsZero (groupCohomology (Rep.res H.subtype (Rep.leftRegular R G)) 2) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  constructor
  intro q r
  have hq : q = 0 := by
    induction q using groupCohomology.H2_induction_on with
    | h c =>
        rw [groupCohomology.H2π_eq_zero_iff]
        exact ⟨leftRegularH2Primitive H c, leftRegularH2Primitive_spec H c⟩
  have hr : r = 0 := by
    induction r using groupCohomology.H2_induction_on with
    | h c =>
        rw [groupCohomology.H2π_eq_zero_iff]
        exact ⟨leftRegularH2Primitive H c, leftRegularH2Primitive_spec H c⟩
  rw [hq, hr]

section IntegralClassModuleTail

/-!
The remainder of this section is genuinely integral: `additiveHomToInt_eq_zero` (finite groups
have no nonzero additive maps to the coefficients), the resulting vanishing of `H¹(K, R)`, and
the `ZMod`-divisibility criterion `card_dvd_of_generator` all use `ℤ`-arithmetic that has no
analogue over an arbitrary commutative coefficient ring.  They are therefore stated over a
coefficient ring carrying a chosen isomorphism with the integers, i.e. an `IsIntegerRing`.
Instantiating at `R := ℤ` recovers the former integral statements verbatim, and `R := ULift.{u} ℤ`
makes them available for groups in an arbitrary universe.
-/

/-- Every additive homomorphism from a finite group to an integer coefficient ring is zero. -/
private theorem additiveHomToInt_eq_zero [IsIntegerRing R] {K : Type u} [Group K] [Fintype K]
    (f : Additive K →+ R) : f = 0 := by
  apply AddMonoidHom.ext
  intro h
  have hh : Fintype.card K • h = 0 := by
    change h.toMul ^ Fintype.card K = 1
    exact pow_card_eq_one
  have hf := f.map_nsmul (Fintype.card K) h
  rw [hh, map_zero] at hf
  have hcard : 0 < Fintype.card K := Fintype.card_pos
  change f h = 0
  apply (intRingEquiv R).injective
  rw [map_zero]
  have hz : (Fintype.card K) • intRingEquiv R (f h) = 0 := by
    rw [← map_nsmul, ← hf, map_zero]
  rw [nsmul_eq_mul] at hz
  rcases mul_eq_zero.1 hz with h3 | h3
  · exact absurd (Nat.cast_eq_zero.1 h3) hcard.ne'
  · exact h3

/-- The first cohomology of a finite group with trivial integer coefficients vanishes. -/
private theorem groupCohomologyH1_trivialInt_isZero [IsIntegerRing R] {K : Type u} [Group K]
    [Fintype K] : IsZero (groupCohomology (Rep.trivial R K R) 1) := by
  have hsub : Subsingleton (Additive K →+ R) :=
    ⟨fun f g => by rw [additiveHomToInt_eq_zero f, additiveHomToInt_eq_zero g]⟩
  have hzero : IsZero (ModuleCat.of R (Additive K →+ R)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hsub
  exact hzero.of_iso (groupCohomology.H1IsoOfIsTrivial (Rep.trivial R K R))

/-- The group-ring augmentation extension restricted to `H`. -/
private noncomputable abbrev restrictedAugmentationShortComplex (H : Subgroup G) :
    ShortComplex (Rep R H) :=
  (groupRingAugmentationShortComplex (R := R) G).map (Rep.resFunctor H.subtype)

/-- The restricted group-ring augmentation extension remains short exact. -/
private theorem restrictedAugmentationShortExact (H : Subgroup G) :
    (restrictedAugmentationShortComplex (R := R) H).ShortExact :=
  (Rep.shortExact_res H.subtype).2 (groupRingAugmentationShortExact (R := R) G)

/-- The second cohomology of the restricted augmentation ideal vanishes. -/
private theorem groupCohomologyH2_augmentationIdeal_isZero [IsIntegerRing R] (H : Subgroup G)
    [Fintype H] :
    IsZero (groupCohomology (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) 2) :=
  (groupCohomology.mapShortComplex₁_exact
      (restrictedAugmentationShortExact (R := R) H) rfl).isZero_X₂
    (groupCohomologyH1_trivialInt_isZero.eq_of_src _ _)
    ((groupCohomologyH2_leftRegular_isZero H).eq_of_tgt _ _)

/-- The invariant element `1` in the trivial quotient of the augmentation sequence. -/
private noncomputable def augmentationInvariantOne (H : Subgroup G) :
    (restrictedAugmentationShortComplex (R := R) H).X₃.ρ.invariants :=
  ⟨(1 : R), by intro h; rfl⟩

/-- The ordinary augmentation connecting map sends `1` to the cocycle `h ↦ [h]-[1]`. -/
private theorem augmentationOrdinaryConnecting_generator (H : Subgroup G) [Fintype H] :
    groupCohomology.δ (restrictedAugmentationShortExact (R := R) H) 0 1 rfl
        ((groupCohomology.H0Iso
          (restrictedAugmentationShortComplex (R := R) H).X₃).inv
            (augmentationInvariantOne H)) =
      groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
        (augmentationCocycle (R := R) H) := by
  let S := restrictedAugmentationShortComplex (R := R) H
  let z : S.X₃.ρ.invariants := augmentationInvariantOne H
  let y : S.X₂ := MonoidAlgebra.single (1 : G) 1
  have hy : S.g.hom y = z := by
    change (groupRingAugmentation (R := R) G).hom (MonoidAlgebra.single (1 : G) 1) = (1 : R)
    simp [groupRingAugmentation]
  have hx : S.f.hom ∘ (⇑(augmentationCocycle (R := R) H)) =
      groupCohomology.d₀₁ S.X₂ y := by
    funext h
    rw [groupCohomology.d₀₁_hom_apply]
    change (groupRingAugmentationIdealι (R := R) G).hom (augmentationCochainValue (h : G)) =
      (Rep.leftRegular R G).ρ (h : G) (MonoidAlgebra.single (1 : G) 1) -
        MonoidAlgebra.single (1 : G) 1
    rw [augmentationCochainValue_spec]
    simp [augmentationDifference]
    rfl
  have hδ := groupCohomology.δ₀_apply (restrictedAugmentationShortExact (R := R) H)
    z y hy (⇑(augmentationCocycle (R := R) H)) hx
  exact hδ

/-- The canonical augmentation class spans degree-one Tate cohomology of the augmentation ideal. -/
private theorem augmentationConnectingGenerator_spans [IsIntegerRing R] (H : Subgroup G)
    [Fintype H]
    (x : ↥(tateCohomology
      (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)) 1)) :
    ∃ n : ℤ, n • augmentationConnectingGenerator (R := R) H = x := by
  let S := restrictedAugmentationShortComplex (R := R) H
  let e := (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).app
    (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
  let d := groupCohomology.δ (restrictedAugmentationShortExact (R := R) H) 0 1 rfl
  letI : Epi d := groupCohomology.epi_δ_of_isZero
    (restrictedAugmentationShortExact (R := R) H) 0 (groupCohomologyH1_leftRegular_isZero H)
  obtain ⟨q, hq⟩ := (ModuleCat.epi_iff_surjective d).1 inferInstance (e.hom x)
  induction q using groupCohomology.H0_induction_on with
  | h z =>
      let n : ℤ := intRingEquiv R z.1
      have hz : z = n • augmentationInvariantOne (R := R) H := by
        apply Subtype.ext
        change (z.1 : R) = (n : ℤ) • (1 : R)
        rw [zsmul_eq_mul, mul_one]
        exact (intCast_intRingEquiv (R := R) z.1).symm
      have hgen : e.hom (augmentationConnectingGenerator (R := R) H) =
          groupCohomology.H1π S.X₁ (augmentationCocycle (R := R) H) := by
        rw [augmentationConnectingGenerator]
        exact e.inv_hom_id_apply _
      refine ⟨n, ?_⟩
      apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
      rw [map_zsmul, hgen]
      calc
        n • groupCohomology.H1π S.X₁ (augmentationCocycle (R := R) H) =
            n • d ((groupCohomology.H0Iso S.X₃).inv (augmentationInvariantOne H)) := by
              rw [augmentationOrdinaryConnecting_generator]
        _ = d ((groupCohomology.H0Iso S.X₃).inv
            (n • augmentationInvariantOne H)) := by
              rw [map_zsmul, map_zsmul]
        _ = d ((groupCohomology.H0Iso S.X₃).inv z) := by rw [hz]
        _ = e.hom x := hq

/-- A primitive witnessing that the order of the canonical augmentation class divides `|H|`. -/
private noncomputable def augmentationNormPrimitive (H : Subgroup G) [Fintype H] :
    Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G) :=
  augmentationIdealLift
    ((Fintype.card H : ℤ) • MonoidAlgebra.single (1 : G) (1 : R) -
      (Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
        (MonoidAlgebra.single (1 : G) 1)) (by
      rw [map_sub, map_zsmul]
      simp only [Representation.norm, LinearMap.sum_apply, map_sum]
      simp [groupRingAugmentation])

/-- The norm primitive has coboundary `|H|` times the canonical augmentation cocycle. -/
private theorem augmentationNormPrimitive_spec (H : Subgroup G) [Fintype H] :
    groupCohomology.d₀₁ (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
      (augmentationNormPrimitive H) =
        (Fintype.card H : ℤ) • augmentationCocycle (R := R) H := by
  funext h
  rw [groupCohomology.d₀₁_hom_apply]
  change ((Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G)).ρ h)
      (augmentationNormPrimitive H) - augmentationNormPrimitive H =
    (Fintype.card H : ℤ) • augmentationCocycle (R := R) H h
  apply ((Rep.mono_iff_injective (kernel.ι (groupRingAugmentation (R := R) G))).1 inferInstance)
  change (groupRingAugmentationIdealι (R := R) G).hom
        (((groupRingAugmentationIdeal (R := R) G).ρ (h : G))
          (augmentationNormPrimitive H) - augmentationNormPrimitive H) =
      (groupRingAugmentationIdealι (R := R) G).hom
        (((Fintype.card H : ℤ) • augmentationCocycle (R := R) H) h)
  rw [map_sub, Rep.hom_comm_apply]
  change (Rep.leftRegular R G).ρ (h : G)
        ((groupRingAugmentationIdealι (R := R) G).hom (augmentationNormPrimitive H)) -
      (groupRingAugmentationIdealι (R := R) G).hom (augmentationNormPrimitive H) =
    (groupRingAugmentationIdealι (R := R) G).hom
      ((Fintype.card H : ℤ) • augmentationCocycle (R := R) H h)
  rw [map_zsmul]
  have hprim : (groupRingAugmentationIdealι (R := R) G).hom (augmentationNormPrimitive H) =
      (Fintype.card H : ℤ) • MonoidAlgebra.single (1 : G) (1 : R) -
        (Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
          (MonoidAlgebra.single (1 : G) 1) := by
    apply augmentationIdealLift_spec
  rw [hprim]
  change _ = (Fintype.card H : ℤ) •
    (groupRingAugmentationIdealι (R := R) G).hom (augmentationCochainValue (h : G))
  rw [augmentationCochainValue_spec]
  change (Rep.leftRegular R G).ρ (h : G)
        ((Fintype.card H : ℤ) • MonoidAlgebra.single (1 : G) (1 : R) -
          (Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
            (MonoidAlgebra.single (1 : G) 1)) -
      ((Fintype.card H : ℤ) • MonoidAlgebra.single (1 : G) (1 : R) -
        (Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
          (MonoidAlgebra.single (1 : G) 1)) =
        (Fintype.card H : ℤ) • augmentationDifference (h : G)
  have hnorm := (Rep.res H.subtype (Rep.leftRegular R G)).ρ.self_norm_apply h
    (MonoidAlgebra.single (1 : G) 1)
  change (Rep.leftRegular R G).ρ (h : G)
      ((Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
        (MonoidAlgebra.single (1 : G) 1)) =
    (Rep.res H.subtype (Rep.leftRegular R G)).ρ.norm
      (MonoidAlgebra.single (1 : G) 1) at hnorm
  rw [map_sub, map_zsmul, hnorm]
  simp only [augmentationDifference, smul_sub]
  simp

/-- The order of the canonical augmentation class divides the subgroup cardinality. -/
private theorem augmentationConnectingGenerator_card_smul_eq_zero
    (H : Subgroup G) [Fintype H] :
    (Fintype.card H : ℤ) • augmentationConnectingGenerator (R := R) H = 0 := by
  let e := (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).app
    (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
  apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
  have hgen : e.hom (augmentationConnectingGenerator (R := R) H) =
      groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
        (augmentationCocycle (R := R) H) := by
    rw [augmentationConnectingGenerator]
    exact e.inv_hom_id_apply _
  have hπ : (Fintype.card H : ℤ) •
        groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
          (augmentationCocycle (R := R) H) =
      groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
        ((Fintype.card H : ℤ) • augmentationCocycle (R := R) H) := by
    exact (map_zsmul (groupCohomology.H1π
      (restrictedAugmentationShortComplex (R := R) H).X₁).hom
        (Fintype.card H) (augmentationCocycle (R := R) H)).symm
  rw [map_zsmul, map_zero]
  calc
    (Fintype.card H : ℤ) • e.hom (augmentationConnectingGenerator (R := R) H) =
        (Fintype.card H : ℤ) •
          groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
            (augmentationCocycle (R := R) H) := congrArg _ hgen
    _ = groupCohomology.H1π (restrictedAugmentationShortComplex (R := R) H).X₁
          ((Fintype.card H : ℤ) • augmentationCocycle (R := R) H) := hπ
    _ = 0 := by
      rw [groupCohomology.H1π_eq_zero_iff]
      exact ⟨augmentationNormPrimitive H, augmentationNormPrimitive_spec H⟩

/-- If a cyclic additive group is identified with `ℤ/dℤ`, every integer annihilating a generator
is divisible by `d`. -/
private theorem card_dvd_of_generator {M : Type v} [AddCommGroup M] (d : ℕ)
    (e : M ≃+ ZMod d) (r : M)
    (hspan : ∀ x : M, ∃ m : ℤ, m • r = x) {n : ℤ} (hn : n • r = 0) :
    (d : ℤ) ∣ n := by
  obtain ⟨m, hm⟩ := hspan (e.symm (1 : ZMod d))
  have hm' : m • e r = (1 : ZMod d) := by
    rw [← map_zsmul, hm]
    exact e.apply_symm_apply _
  have hn' : n • e r = 0 := by
    rw [← map_zsmul, hn, map_zero]
  have hcast : (n : ZMod d) = 0 := by
    calc
      (n : ZMod d) = n • (1 : ZMod d) := by simp
      _ = n • (m • e r) := by rw [hm']
      _ = m • (n • e r) := by rw [smul_smul, smul_smul, mul_comm]
      _ = 0 := by rw [hn', smul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n d).1 hcast

/-- A Tate fundamental class restricts to a generator in degree two for every finite subgroup. -/
def IsTateFundamentalClass (A : Rep R G) (u : ↥(tateCohomology A 2)) : Prop :=
  ∀ (H : Subgroup G) [Fintype H]
    (x : ↥(tateCohomology (Rep.res H.subtype A) 2)),
    ∃ n : ℤ, n • tateRes2 A H u = x

namespace IsTateFundamentalClass

/-- Exact order equal to each subgroup cardinality implies the fundamental-class generator
condition when the restricted degree-two Tate cohomology is finite and has no larger
cardinality. -/
theorem of_restrictionOrder_of_card_le (A : Rep R G)
    (u : ↥(tateCohomology A 2))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H) :
    IsTateFundamentalClass A u := by
  intro H _ x
  letI : Finite ↥(tateCohomology (Rep.res H.subtype A) 2) := hfinite H
  let Z := AddSubgroup.zmultiples (tateRes2 A H u)
  have hZcard : Nat.card Z = Fintype.card H := by
    rw [Nat.card_zmultiples, hord H]
  have hZle : Nat.card Z ≤
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) :=
    Nat.card_le_card_of_injective (fun z : Z =>
      (z : ↥(tateCohomology (Rep.res H.subtype A) 2))) Subtype.val_injective
  have hMcard : Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) =
      Fintype.card H :=
    le_antisymm (hcard H) (hZcard ▸ hZle)
  have htop : Z = ⊤ :=
    (AddSubgroup.card_eq_iff_eq_top Z).mp (hZcard.trans hMcard.symm)
  have hx : x ∈ AddSubgroup.zmultiples (tateRes2 A H u) := by
    change x ∈ Z
    rw [htop]
    exact AddSubgroup.mem_top x
  exact AddSubgroup.mem_zmultiples_iff.mp hx

end IsTateFundamentalClass

/-- The class module has vanishing subgroup Tate cohomology in degrees one and two when every
integer annihilating the restricted class is divisible by the subgroup cardinality. -/
private theorem classModule_H1_H2_isZero_of_restrictionDivisibility [IsIntegerRing R]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hdiv : ∀ (H : Subgroup G) [Fintype H] {n : ℤ},
      n • tateRes2 A H u = 0 → (Fintype.card H : ℤ) ∣ n)
    (hu : IsTateFundamentalClass A u) :
    ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 1) ∧
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 2) := by
  intro H _
  let c := tateH2Representative A u
  let conn := classModuleConnecting A c H
  have hgen : conn (augmentationConnectingGenerator (R := R) H) = tateRes2 A H u := by
    simpa [conn, c] using classModule_connecting_generator A u H
  have hsurj : Function.Surjective conn := by
    intro y
    obtain ⟨n, hn⟩ := hu H y
    refine ⟨n • augmentationConnectingGenerator (R := R) H, ?_⟩
    rw [map_zsmul, hgen, hn]
  have hinj : Function.Injective conn := by
    intro x y hxy
    obtain ⟨m, hm⟩ := augmentationConnectingGenerator_spans H x
    obtain ⟨n, hn⟩ := augmentationConnectingGenerator_spans H y
    have heq : m • tateRes2 A H u = n • tateRes2 A H u := by
      calc
        m • tateRes2 A H u = conn (m • augmentationConnectingGenerator (R := R) H) := by
          rw [map_zsmul, hgen]
        _ = conn x := congrArg conn hm
        _ = conn y := hxy
        _ = conn (n • augmentationConnectingGenerator (R := R) H) := congrArg conn hn.symm
        _ = n • tateRes2 A H u := by rw [map_zsmul, hgen]
    have hzero : (m - n) • tateRes2 A H u = 0 := by
      rw [sub_zsmul]
      exact add_neg_eq_zero.mpr heq
    obtain ⟨k, hk⟩ := hdiv H hzero
    have hsource : (m - n) • augmentationConnectingGenerator (R := R) H = 0 := by
      rw [hk, mul_comm, mul_zsmul,
        augmentationConnectingGenerator_card_smul_eq_zero, zsmul_zero]
    have hmn : m • augmentationConnectingGenerator (R := R) H =
        n • augmentationConnectingGenerator (R := R) H := by
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg, ← sub_zsmul]
      exact hsource
    exact hm.symm.trans (hmn.trans hn)
  letI : Mono conn := (ModuleCat.mono_iff_injective conn).2 hinj
  letI : Epi conn := (ModuleCat.epi_iff_surjective conn).2 hsurj
  letI : IsIso conn := isIso_of_mono_of_epi conn
  let S := restrictedClassModuleShortComplex A c H
  let hS := restrictedClassModuleShortExact A c H
  have hSX1 : S.X₁ = Rep.res H.subtype A := rfl
  have hSX2 : S.X₂ = Rep.res H.subtype (tateClassModule A c) := rfl
  have hSX3 : S.X₃ = Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G) := rfl
  let δ := groupCohomology.δ hS 1 2 rfl
  let e1 := (TateCohomology.isoGroupCohomology (R := R) (G := H) 1).app
    (Rep.res H.subtype (groupRingAugmentationIdeal (R := R) G))
  let e2 := (TateCohomology.isoGroupCohomology (R := R) (G := H) 2).app
    (Rep.res H.subtype A)
  have hconn : conn = e1.hom ≫ δ ≫ e2.inv := by
    rfl
  letI : IsIso (e1.hom ≫ δ ≫ e2.inv) := by
    rw [← hconn]
    infer_instance
  letI : IsIso (e1.hom ≫ δ) :=
    IsIso.of_isIso_comp_right (e1.hom ≫ δ) e2.inv
  letI : IsIso δ := IsIso.of_isIso_comp_left e1.hom δ
  have hA1 : IsZero (groupCohomology S.X₁ 1) := by
    rw [hSX1]
    have h := (h1 H).of_iso
      ((TateCohomology.isoGroupCohomology (R := R) (G := H) 1).app
        (Rep.res H.subtype A)).symm
    exact h
  have hI2 : IsZero (groupCohomology S.X₃ 2) := by
    rw [hSX3]
    exact groupCohomologyH2_augmentationIdeal_isZero H
  let T1 := groupCohomology.mapShortComplex₂ S 1
  have hT1f : T1.f = 0 := hA1.eq_of_src _ _
  have hT1g : T1.g = 0 := by
    apply (cancel_mono δ).1
    have hz := (groupCohomology.mapShortComplex₃
      (i := 1) (j := 2) hS rfl).zero
    change T1.g ≫ δ = 0 at hz
    exact hz.trans (zero_comp (f := δ)).symm
  have hC1 : IsZero (groupCohomology S.X₂ 1) :=
    (groupCohomology.mapShortComplex₂_exact hS 1).isZero_X₂ hT1f hT1g
  let T2 := groupCohomology.mapShortComplex₂ S 2
  have hT2f : T2.f = 0 := by
    apply (cancel_epi δ).1
    have hz := (groupCohomology.mapShortComplex₁
      (i := 1) (j := 2) hS rfl).zero
    change δ ≫ T2.f = 0 at hz
    exact hz.trans (comp_zero (f := δ)).symm
  have hT2g : T2.g = 0 := hI2.eq_of_tgt _ _
  have hC2 : IsZero (groupCohomology S.X₂ 2) :=
    (groupCohomology.mapShortComplex₂_exact hS 2).isZero_X₂ hT2f hT2g
  have ht1 : IsZero (tateCohomology S.X₂ 1) :=
    hC1.of_iso ((TateCohomology.isoGroupCohomology (R := R) (G := H) 1).app S.X₂)
  have ht2 : IsZero (tateCohomology S.X₂ 2) :=
    hC2.of_iso ((TateCohomology.isoGroupCohomology (R := R) (G := H) 2).app S.X₂)
  rw [hSX2] at ht1 ht2
  exact And.intro ht1 ht2

/-- The class module has vanishing subgroup Tate cohomology in degrees one and two under the
Hilbert-90 hypothesis together with additive cyclic-order identifications in degree two and the
fundamental-class generator condition. -/
theorem classModule_H1_H2_isZero_of_addEquiv [IsIntegerRing R] (A : Rep R G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (↥(tateCohomology (Rep.res H.subtype A) 2) ≃+ ZMod (Fintype.card H)))
    (hu : IsTateFundamentalClass A u) :
    ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 1) ∧
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 2) := by
  apply classModule_H1_H2_isZero_of_restrictionDivisibility A u h1 _ hu
  intro H _ n hn
  obtain ⟨eH⟩ := h2 H
  exact card_dvd_of_generator (Fintype.card H) eH
    (tateRes2 A H u) (hu H) hn

/-- The class module has vanishing subgroup Tate cohomology in degrees one and two when the
restricted fundamental class has order equal to the subgroup cardinality and separately
satisfies the generator condition. -/
theorem classModule_H1_H2_isZero_of_restrictionOrder [IsIntegerRing R] (A : Rep R G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H)
    (hu : IsTateFundamentalClass A u) :
    ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 1) ∧
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 2) := by
  apply classModule_H1_H2_isZero_of_restrictionDivisibility A u h1 _ hu
  intro H _ n hn
  rw [← hord H]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn

/-- The class module has vanishing subgroup Tate cohomology in degrees one and two when exact
restricted orders meet finite degree-two cardinality upper bounds.  The generator condition is
then automatic. -/
theorem classModule_H1_H2_isZero_of_restrictionOrder_of_card_le [IsIntegerRing R] (A : Rep R G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H) :
    ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 1) ∧
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 2) :=
  classModule_H1_H2_isZero_of_restrictionOrder A u h1 hord
    (IsTateFundamentalClass.of_restrictionOrder_of_card_le A u hfinite hcard hord)

/-- Over a finite solvable group, the class module attached to a Tate fundamental class with
additive cyclic-order identifications in degree two is Tate-acyclic. -/
theorem classModule_isTateAcyclic_of_solvable_of_addEquiv [IsIntegerRing R] [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (↥(tateCohomology (Rep.res H.subtype A) 2) ≃+ ZMod (Fintype.card H)))
    (hu : IsTateFundamentalClass A u) :
    IsTateAcyclic (tateClassModule A (tateH2Representative A u)) :=
  isTateAcyclic_of_H1_H2_of_solvable
    (tateClassModule A (tateH2Representative A u))
    (classModule_H1_H2_isZero_of_addEquiv A u h1 h2 hu)

/-- Over a finite solvable group, the class module is Tate-acyclic when the restricted
fundamental class has order equal to each subgroup cardinality and separately satisfies the
generator condition. -/
theorem classModule_isTateAcyclic_of_solvable_of_restrictionOrder [IsIntegerRing R] [IsSolvable G]
    (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H)
    (hu : IsTateFundamentalClass A u) :
    IsTateAcyclic (tateClassModule A (tateH2Representative A u)) :=
  isTateAcyclic_of_H1_H2_of_solvable
    (tateClassModule A (tateH2Representative A u))
    (classModule_H1_H2_isZero_of_restrictionOrder A u h1 hord hu)

/-- Over a finite solvable group, exact restricted orders and finite degree-two cardinality
upper bounds make the class module Tate-acyclic without a separate generator hypothesis. -/
theorem classModule_isTateAcyclic_of_solvable_of_restrictionOrder_of_card_le
    [IsIntegerRing R] [IsSolvable G] (A : Rep R G) (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H) :
    IsTateAcyclic (tateClassModule A (tateH2Representative A u)) :=
  isTateAcyclic_of_H1_H2_of_solvable
    (tateClassModule A (tateH2Representative A u))
    (classModule_H1_H2_isZero_of_restrictionOrder_of_card_le
      A u h1 hfinite hcard hord)

section IntegralZModCoefficients

/-!
The two `ZMod`-flavoured criteria below phrase their degree-two hypothesis as an isomorphism of
`ℤ`-modules with `ZMod (Fintype.card H)`.  That form of the hypothesis only makes sense over `ℤ`
itself -- a general integer coefficient ring carries no canonical module structure on `ZMod n` --
so these two statements stay at `R := ℤ`, `u := 0`; they are the `ℤ`-shadows of
`classModule_H1_H2_isZero_of_addEquiv` and
`classModule_isTateAcyclic_of_solvable_of_addEquiv`.
-/

variable {G : Type} [Group G] [Fintype G]

/-- The class module has vanishing subgroup Tate cohomology in degrees one and two under the
Hilbert-90, cyclic-order, and fundamental-class hypotheses. -/
theorem classModule_H1_H2_isZero (A : Rep ℤ G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (tateCohomology (Rep.res H.subtype A) 2 ≅
        ModuleCat.of ℤ (ZMod (Fintype.card H))))
    (hu : IsTateFundamentalClass A u) :
    ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 1) ∧
      IsZero (tateCohomology
        (Rep.res H.subtype (tateClassModule A (tateH2Representative A u))) 2) :=
  classModule_H1_H2_isZero_of_addEquiv A u h1
    (fun H _ => (h2 H).map fun e => e.toLinearEquiv.toAddEquiv) hu

/-- Over a finite solvable group, the class module attached to a Tate fundamental class is
Tate-acyclic. -/
theorem classModule_isTateAcyclic_of_solvable [IsSolvable G] (A : Rep ℤ G)
    (u : ↥(tateCohomology A 2))
    (h1 : ∀ (H : Subgroup G) [Fintype H],
      IsZero (tateCohomology (Rep.res H.subtype A) 1))
    (h2 : ∀ (H : Subgroup G) [Fintype H],
      Nonempty (tateCohomology (Rep.res H.subtype A) 2 ≅
        ModuleCat.of ℤ (ZMod (Fintype.card H))))
    (hu : IsTateFundamentalClass A u) :
    IsTateAcyclic (tateClassModule A (tateH2Representative A u)) :=
  isTateAcyclic_of_H1_H2_of_solvable
    (tateClassModule A (tateH2Representative A u))
    (classModule_H1_H2_isZero A u h1 h2 hu)

end IntegralZModCoefficients

end IntegralClassModuleTail

end ClassModuleConnecting

end LocalFieldBasics
