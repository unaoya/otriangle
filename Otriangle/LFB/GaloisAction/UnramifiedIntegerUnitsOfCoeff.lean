import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# The unramified integer-unit vanishing over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier module into a single
universe, so every statement about `Rep ℤ (L ≃ₐ[k] L)` pins the base field to `Type 0`.  This
module carries the whole unramified vanishing chain — residue units, first higher units, integer
units, the valuation isomorphism — over an arbitrary `IsIntegerCoeffRing`, and hence for a base
field in any universe.

## Main definitions

* `LocalFieldBasics.repOfCoeff`: a commutative group with a multiplicative `G`-action, read as a
  representation over an arbitrary integer coefficient ring.
* `LocalFieldBasics.galIntegerUnitsOfCoeff` / `higherUnitRepOfCoeff` /
  `residueUnitsRepOfCoeff` / `galResidueUnitsRepOfCoeff`: the four carriers of the unit
  filtration over such a ring.
* `LocalFieldBasics.valShortComplexOfCoeff` / `integerUnitsResidueShortComplexOfCoeff`: the two
  short exact sequences over such a ring.
* `LocalFieldBasics.invUnramifiedOfCoeff` / `LocalFieldBasics.fundamentalClassOfCoeff`: the
  Frobenius-normalized unramified invariant and the fundamental class it specifies.

## Main results

* `LocalFieldBasics.isZero_tateH0_residueUnitsOfCoeff`: degree-zero Tate vanishing for the units
  of a finite residue field in any universe.
* `LocalFieldBasics.isZero_tate_integerUnitsOfCoeff_of_unramified`: integer units are
  Tate-acyclic in every integral degree for an unramified extension, over any integer coefficient
  ring and hence in any universe.
* `LocalFieldBasics.tateUnitsOrdIsoOfCoeff_of_unramified`: the induced valuation isomorphism.
* `LocalFieldBasics.tateH0TrivialIntIsoZModOfCoeff` /
  `LocalFieldBasics.tateH2TrivialIntIsoZModOfCoeff`: the trivial-coefficient computation
  `Ĥ⁰ ≅ Ĥ² ≅ ZMod |G|` over such a ring.

## 宇宙と ULift

`ModuleCat R`（`R : Type u`）の対象の台は `Type u` にあるので、`ZMod n : Type 0` を係数圏の
対象にするには `ULift.{u}` を挟む必要がある。したがって `invUnramifiedOfCoeff` の終域は
`ModuleCat.of R (ULift.{u} (ZMod [L : k]))` である。既存の `invUnramified`（`ℤ` 係数・`Type 0`・
`ZMod` そのもの）は一字一句そのまま残り、本ファイルの版はその任意宇宙版として併存する。

## mathlib の `Type 0` 制約

剰余体単数の `Ĥ⁰` 消滅は mathlib の `groupCohomology.norm_ofAlgebraAutOnUnits_eq` を経由するが、
この補題は `variable (K L : Type)` の下にあり `Type 0` に固定されている（同ファイルの他の補題は
`Type*`）。これは数学的制約ではなく `*` の欠落なので、ここでは
`Representation.norm` の定義と `Algebra.norm_eq_prod_automorphisms` から
`toMul_norm_repOfCoeff` / `norm_residueUnitsRepOfCoeff_eq` を任意宇宙で直接証明して迂回する。
同様に `Representation.norm_ofMulDistribMulAction_eq` も `{G M : Type}` 固定なので使わない。
-/

open CategoryTheory Limits
open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Multiplicative modules over an integer coefficient ring -/

section RepOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **A multiplicative `G`-module as a representation over an integer coefficient ring.**  The
carrier and the action are those of `Rep.ofMulDistribMulAction`; only the coefficient ring is a
parameter, so that Tate cohomology may be formed for a group in any universe. -/
abbrev repOfCoeff (G : Type u) [Group G] (M : Type u) [CommGroup M]
    [MulDistribMulAction G M] : Rep R G :=
  Rep.of (X := Additive M)
    { toFun := fun g =>
        coeffIntLinearMap (Representation.ofMulDistribMulAction G M g)
      map_one' := LinearMap.ext fun x =>
        congrArg Additive.ofMul (one_smul G (Additive.toMul x))
      map_mul' := fun a b => LinearMap.ext fun x =>
        congrArg Additive.ofMul (mul_smul a b (Additive.toMul x)) }

variable {R}

/-- The action of `repOfCoeff` is the given multiplicative action. -/
theorem repOfCoeff_ρ_apply {G : Type u} [Group G] {M : Type u} [CommGroup M]
    [MulDistribMulAction G M] (g : G) (x : Additive M) :
    (repOfCoeff R G M).ρ g x = Additive.ofMul (g • x.toMul) := rfl

/-- At integral coefficients `repOfCoeff` is the canonical integral representation. -/
theorem repOfCoeff_int (G : Type) [Group G] (M : Type) [CommGroup M]
    [MulDistribMulAction G M] :
    repOfCoeff ℤ G M = Rep.ofMulDistribMulAction G M := rfl

/-- **The representation norm of `repOfCoeff` is the product over the group.**  This is
`Representation.norm_ofMulDistribMulAction_eq`, which mathlib states only for `Type 0`. -/
theorem toMul_norm_repOfCoeff {G : Type u} [Group G] [Fintype G] {M : Type u} [CommGroup M]
    [MulDistribMulAction G M] (x : Additive M) :
    Additive.toMul (α := M) ((repOfCoeff R G M).ρ.norm x) =
      ∏ g : G, g • Additive.toMul x := by
  have hnorm : ((repOfCoeff R G M).ρ.norm x : Additive M)
      = ∑ g : G, (Additive.ofMul (g • Additive.toMul x) : Additive M) := by
    simp only [Representation.norm]
    exact LinearMap.sum_apply _ _ _
  rw [hnorm, toMul_sum]
  simp

/-- **The integral representation norm is the product over the group.**  This is
`Representation.norm_ofMulDistribMulAction_eq`, which mathlib states only for `Type 0`. -/
theorem toMul_norm_ofMulDistribMulAction {G : Type u} [Group G] [Fintype G] {M : Type u}
    [CommGroup M] [MulDistribMulAction G M] (x : Additive M) :
    Additive.toMul (α := M) ((Rep.ofMulDistribMulAction G M).ρ.norm x) =
      ∏ g : G, g • Additive.toMul x := by
  have hnorm : ((Rep.ofMulDistribMulAction G M).ρ.norm x : Additive M)
      = ∑ g : G, (Additive.ofMul (g • Additive.toMul x) : Additive M) := by
    simp only [Representation.norm]
    exact LinearMap.sum_apply _ _ _
  rw [hnorm, toMul_sum]
  simp

variable (R) in
/-- **The representation norm does not depend on the integer coefficient ring.**  Both norms are
the product over the group, so the carrier map is the same. -/
theorem norm_repOfCoeff_apply {G : Type u} [Group G] [Fintype G] {M : Type u} [CommGroup M]
    [MulDistribMulAction G M] (x : Additive M) :
    ((repOfCoeff R G M).norm.hom.toLinearMap x : Additive M) =
      (Rep.ofMulDistribMulAction G M).norm.hom.toLinearMap x := by
  apply (Additive.toMul (α := M)).injective
  exact (toMul_norm_repOfCoeff (R := R) x).trans (toMul_norm_ofMulDistribMulAction x).symm

variable (R) in
/-- Membership in the integral representation-norm range transfers to any integer coefficient
ring. -/
theorem mem_range_norm_repOfCoeff_of_int {G : Type u} [Group G] [Fintype G] {M : Type u}
    [CommGroup M] [MulDistribMulAction G M] (x : Additive M)
    (h : x ∈ LinearMap.range (Rep.ofMulDistribMulAction G M).norm.hom.toLinearMap) :
    x ∈ LinearMap.range (repOfCoeff R G M).norm.hom.toLinearMap := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, (norm_repOfCoeff_apply R (M := M) (G := G) y).trans hy⟩

end RepOfCoeff

/-! ## Residue-field units over an integer coefficient ring -/

section ResidueUnits

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **The residue-unit representation over an integer coefficient ring.**  This is
`ResidueCohomology.residueUnitsRep` with the coefficient ring as a parameter. -/
abbrev residueUnitsRepOfCoeff (F F' : Type u) [Field F] [Field F'] [Algebra F F'] :
    Rep R (F' ≃ₐ[F] F') :=
  repOfCoeff R (F' ≃ₐ[F] F') F'ˣ

/-- At integral coefficients the parametrized residue-unit representation is the original one. -/
theorem residueUnitsRepOfCoeff_int (F F' : Type) [Field F] [Field F'] [Algebra F F'] :
    residueUnitsRepOfCoeff ℤ F F' = ResidueCohomology.residueUnitsRep (F := F) (F' := F') := rfl

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [Finite F']

/-- **The representation norm computes the field norm.**  This is mathlib's
`groupCohomology.norm_ofAlgebraAutOnUnits_eq`, which is stated only for `Type 0`, rebuilt here
for a residue field in any universe and over any integer coefficient ring. -/
theorem norm_residueUnitsRepOfCoeff_eq (x : F'ˣ) :
    ((Additive.toMul (α := F'ˣ)
        ((residueUnitsRepOfCoeff R F F').ρ.norm (Additive.ofMul (α := F'ˣ) x)) : F'ˣ) : F') =
      algebraMap F F' (Algebra.norm F (x : F')) := by
  rw [toMul_norm_repOfCoeff, Algebra.norm_eq_prod_automorphisms]
  simp

/-- **Invariant residue units lie in the representation-norm range.**  This is
`ResidueCohomology.mem_range_norm_of_invariant` over an arbitrary integer coefficient ring. -/
theorem mem_range_norm_of_invariantOfCoeff
    (a : (residueUnitsRepOfCoeff R F F'))
    (ha : a ∈ (residueUnitsRepOfCoeff R F F').ρ.invariants) :
    a ∈ LinearMap.range (residueUnitsRepOfCoeff R F F').norm.hom.toLinearMap := by
  set u : F'ˣ := Additive.toMul (α := F'ˣ) a with hu
  have hfix : ∀ σ : F' ≃ₐ[F] F', σ • u = u := by
    intro σ
    have h1 : (residueUnitsRepOfCoeff R F F').ρ σ a = a := ha σ
    have h2 : (residueUnitsRepOfCoeff R F F').ρ σ a = Additive.ofMul (σ • u) := rfl
    rw [h2] at h1
    exact congrArg (Additive.toMul (α := F'ˣ)) h1
  have hmem : (u : F') ∈ (⊥ : IntermediateField F F') := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    have hval : ((σ • u : F'ˣ) : F') = ((u : F'ˣ) : F') := congrArg Units.val (hfix σ)
    simpa using hval
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hv
    exact u.ne_zero hv.symm
  obtain ⟨w, hw⟩ := FiniteField.unitsMap_norm_surjective F F' (Units.mk0 v hv0)
  refine ⟨Additive.ofMul w, ?_⟩
  apply (Additive.toMul (α := F'ˣ)).injective
  apply Units.ext
  have key := norm_residueUnitsRepOfCoeff_eq (F := F) (F' := F') R w
  have hval : Algebra.norm F (w : F') = v := by
    have := congrArg Units.val hw
    simpa using this
  have huv : ((u : F'ˣ) : F') = algebraMap F F' (Algebra.norm F (w : F')) := by
    rw [hval]; exact hv.symm
  exact key.trans huv.symm

/-- **Degree-zero Tate vanishing for residue units over an integer coefficient ring.**  This is
`ResidueCohomology.isZero_tateH0_residueUnits`, valid for a residue field in any universe. -/
theorem isZero_tateH0_residueUnitsOfCoeff :
    IsZero (tateCohomology (residueUnitsRepOfCoeff R F F') 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : (tateCohomology (residueUnitsRepOfCoeff R F F') 0), y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (residueUnitsRepOfCoeff R F F'))).1 inferInstance y
  rw [← hx]
  have hxinv : (↑x : (residueUnitsRepOfCoeff R F F')) ∈
      (residueUnitsRepOfCoeff R F F').ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]; exact x.2
  exact (Rep.TateLowDegree.tateH0π_eq_zero_iff (residueUnitsRepOfCoeff R F F') x).2
    (mem_range_norm_of_invariantOfCoeff R _ hxinv)

end ResidueUnits

/-! ## The unit filtration of a local extension over an integer coefficient ring -/

section UnitFiltration

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

variable (k L) in
/-- **The integer-unit representation over an integer coefficient ring.**  This is
`galIntegerUnits` with the coefficient ring as a parameter. -/
abbrev galIntegerUnitsOfCoeff : Rep R (L ≃ₐ[k] L) :=
  repOfCoeff R (L ≃ₐ[k] L) 𝒪[L]ˣ

variable (k L) in
/-- **The higher-unit representation over an integer coefficient ring.**  This is
`higherUnitRep` with the coefficient ring as a parameter. -/
abbrev higherUnitRepOfCoeff (i : ℕ) : Rep R (L ≃ₐ[k] L) :=
  repOfCoeff R (L ≃ₐ[k] L) ↥(higherUnitGroup L i)

variable (k L) in
/-- **The residue-unit representation pulled back to `Gal(L/k)`, over an integer coefficient
ring.**  This is `galResidueUnitsRep` with the coefficient ring as a parameter. -/
abbrev galResidueUnitsRepOfCoeff : Rep R (L ≃ₐ[k] L) :=
  Rep.res (residueGalHom k L) (residueUnitsRepOfCoeff R 𝓀[k] 𝓀[L])

/-- At integral coefficients the parametrized integer-unit representation is the original one. -/
theorem galIntegerUnitsOfCoeff_int (k L : Type)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] :
    galIntegerUnitsOfCoeff ℤ k L = galIntegerUnits k L := rfl

/-- At integral coefficients the parametrized higher-unit representation is the original one. -/
theorem higherUnitRepOfCoeff_int (k L : Type)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] (i : ℕ) :
    higherUnitRepOfCoeff ℤ k L i = higherUnitRep k L i := rfl

/-- At integral coefficients the parametrized residue-unit representation pulled back to
`Gal(L/k)` is the original one. -/
theorem galResidueUnitsRepOfCoeff_int (k L : Type)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L] :
    galResidueUnitsRepOfCoeff ℤ k L = galResidueUnitsRep k L := rfl

variable (k L) in
/-- The Galois-equivariant reduction morphism from integer units to residue-field units, over an
integer coefficient ring. -/
def integerUnitsResidueRepHomOfCoeff :
    galIntegerUnitsOfCoeff R k L ⟶ galResidueUnitsRepOfCoeff R k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galIntegerUnitsOfCoeff R k L).ρ (galResidueUnitsRepOfCoeff R k L).ρ
    (coeffAddLinearMap (integerUnitsResidueAddHom (L := L))) (by
      intro σ a
      apply (Additive.toMul (α := 𝓀[L]ˣ)).injective
      apply Units.ext
      rfl)

variable (k L) in
/-- The Galois-equivariant inclusion of first higher units into integer units, over an integer
coefficient ring. -/
def higherUnitOneInclRepHomOfCoeff :
    higherUnitRepOfCoeff R k L 1 ⟶ galIntegerUnitsOfCoeff R k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRepOfCoeff R k L 1).ρ (galIntegerUnitsOfCoeff R k L).ρ
    (coeffAddLinearMap (higherUnitOneInclMonoidHom (L := L)).toAdditive) (by intro σ a; rfl)

variable (k L) in
set_option maxRecDepth 8000 in
/-- The representation short complex `0 → U⁽¹⁾ → 𝒪[L]ˣ → 𝓀[L]ˣ → 0` over an integer
coefficient ring. -/
def integerUnitsResidueShortComplexOfCoeff : ShortComplex (Rep R (L ≃ₐ[k] L)) :=
  ShortComplex.mk (higherUnitOneInclRepHomOfCoeff R k L)
    (integerUnitsResidueRepHomOfCoeff R k L) (by
      ext a
      apply (Additive.toMul (α := 𝓀[L]ˣ)).injective
      exact MonoidHom.mem_ker.mp (by
        rw [integerUnitsResidueMonoidHom_ker (L := L)]
        exact (Additive.toMul (α := ↥(higherUnitGroup L 1)) a).2))

variable (k L) in
/-- The unit-filtration short complex over an integer coefficient ring is short exact. -/
theorem integerUnitsResidueShortComplexOfCoeff_shortExact :
    (integerUnitsResidueShortComplexOfCoeff R k L).ShortExact where
  exact := by
    refine rep_shortComplex_exact (integerUnitsResidueShortComplexOfCoeff R k L) ?_
    intro a ha
    have hker : Additive.toMul (α := 𝒪[L]ˣ) a ∈ (integerUnitsResidueMonoidHom (L := L)).ker := by
      rw [MonoidHom.mem_ker]
      exact congrArg (Additive.toMul (α := 𝓀[L]ˣ)) ha
    have hU : Additive.toMul (α := 𝒪[L]ˣ) a ∈ higherUnitGroup L 1 := by
      rw [← integerUnitsResidueMonoidHom_ker (L := L)]
      exact hker
    exact ⟨Additive.ofMul ⟨Additive.toMul (α := 𝒪[L]ˣ) a, hU⟩, rfl⟩
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    apply (Additive.toMul (α := ↥(higherUnitGroup L 1))).injective
    apply Subtype.ext
    exact congrArg (Additive.toMul (α := 𝒪[L]ˣ)) hab
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro z
    obtain ⟨w, hw⟩ := integerUnitsResidueMonoidHom_surjective (L := L)
      (Additive.toMul (α := 𝓀[L]ˣ) z)
    exact ⟨Additive.ofMul w, congrArg (Additive.ofMul (α := 𝓀[L]ˣ)) hw⟩

/-! ## Degree-zero vanishing over an integer coefficient ring -/

/-- For an unramified extension, the residue-unit representation pulled back to `Gal(L/k)` has
vanishing degree-zero Tate cohomology, over any integer coefficient ring. -/
theorem isZero_tateH0_galResidueUnitsOfCoeff (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galResidueUnitsRepOfCoeff R k L) 0) := by
  let A : Rep R (𝓀[L] ≃ₐ[𝓀[k]] 𝓀[L]) := residueUnitsRepOfCoeff R 𝓀[k] 𝓀[L]
  let M : Rep R (L ≃ₐ[k] L) := galResidueUnitsRepOfCoeff R k L
  let e : tateCohomology M 0 ≅ tateCohomology A 0 :=
    tateIsoOfMulEquiv M A (residueGalEquiv k L h)
      (LinearEquiv.refl R (Additive 𝓀[L]ˣ)) (by intro σ x; rfl) 0
  exact (isZero_tateH0_residueUnitsOfCoeff (F := 𝓀[k]) (F' := 𝓀[L]) R).of_iso e

/-- For an unramified extension, the first higher-unit representation has vanishing degree-zero
Tate cohomology, over any integer coefficient ring. -/
theorem isZero_tateH0_higherUnitOneOfCoeff_of_unramified (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (higherUnitRepOfCoeff R k L 1) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hzero : ∀ y : tateCohomology (higherUnitRepOfCoeff R k L 1) 0, y = 0 by
    exact ⟨fun y z => by rw [hzero y, hzero z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (higherUnitRepOfCoeff R k L 1))).1 inferInstance y
  rw [← hx]
  have hxinv : (↑x : higherUnitRepOfCoeff R k L 1) ∈
      (higherUnitRepOfCoeff R k L 1).ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  refine (Rep.TateLowDegree.tateH0π_eq_zero_iff (higherUnitRepOfCoeff R k L 1) x).2 ?_
  exact mem_range_norm_repOfCoeff_of_int R _
    (higherUnitOne_mem_norm_range_of_invariant (k := k) (L := L) h
      (↑x : higherUnitRepOfCoeff R k L 1) (fun σ => hxinv σ))

/-- For an unramified extension, the integer-unit representation has vanishing degree-zero Tate
cohomology, over any integer coefficient ring. -/
theorem isZero_tate_integerUnitsOfCoeff_zero_of_unramified (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galIntegerUnitsOfCoeff R k L) 0) :=
  TateCohomology.isZero_middle_of_shortExact
    (integerUnitsResidueShortComplexOfCoeff_shortExact R k L) 0
    (isZero_tateH0_higherUnitOneOfCoeff_of_unramified R h)
    (isZero_tateH0_galResidueUnitsOfCoeff R h)

/-! ## The valuation short exact sequence over an integer coefficient ring -/

variable (k L) in
/-- The inclusion of integer units into all units, over an integer coefficient ring. -/
def valInclHomOfCoeff : galIntegerUnitsOfCoeff R k L ⟶ galUnitsOfCoeff R k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galIntegerUnitsOfCoeff R k L).ρ (galUnitsOfCoeff R k L).ρ
    (coeffAddLinearMap (integerUnitsAddHom (L := L))) (by intro g a; rfl)

variable (k L) in
/-- Normalized valuation as a morphism to the trivial representation, over an integer
coefficient ring. -/
def valOrdHomOfCoeff : galUnitsOfCoeff R k L ⟶ Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (galUnitsOfCoeff R k L).ρ (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)).ρ
    (coeffAddLinearMap (ordAddHom (L := L)))
    (fun g a => congrArg ULift.up
      (congrArg Multiplicative.toAdd (ordHom_algEquiv_smul g (Additive.toMul a))))

variable (k L) in
/-- The valuation short complex `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0` over an integer coefficient ring. -/
def valShortComplexOfCoeff : ShortComplex (Rep R (L ≃ₐ[k] L)) :=
  ShortComplex.mk (valInclHomOfCoeff R k L) (valOrdHomOfCoeff R k L) (by
    ext a
    change Multiplicative.toAdd (ordHom L (integerUnitsHom L (Additive.toMul a))) = (0 : ℤ)
    rw [integerUnits_mem_ker_ord]; simp)

variable (k L) in
/-- The valuation short complex over an integer coefficient ring is short exact. -/
theorem valShortComplexOfCoeff_shortExact : (valShortComplexOfCoeff R k L).ShortExact where
  exact := by
    refine rep_shortComplex_exact (valShortComplexOfCoeff R k L) ?_
    intro a ha
    have h1 : ordHom L (Additive.toMul (α := Lˣ) a) = 1 := by
      have hd : Multiplicative.toAdd (ordHom L (Additive.toMul (α := Lˣ) a)) = 0 :=
        congrArg ULift.down ha
      exact Multiplicative.toAdd.injective (by simpa using hd)
    obtain ⟨w, hw⟩ := (ordHom_eq_one_iff (Additive.toMul (α := Lˣ) a)).mp h1
    exact ⟨Additive.ofMul w, (Additive.toMul (α := Lˣ)).injective hw⟩
  mono_f := by
    rw [Rep.mono_iff_injective]
    have hinj : Function.Injective (integerUnitsHom L) :=
      Units.map_injective (f := (𝒪[L]).subtype.toMonoidHom) Subtype.val_injective
    intro a b hab
    exact (Additive.toMul (α := 𝒪[L]ˣ)).injective (hinj hab)
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro n
    obtain ⟨u, hu⟩ := ordHom_surjective (L := L) (Multiplicative.ofAdd n.down)
    refine ⟨Additive.ofMul u, ?_⟩
    apply ULift.ext
    change Multiplicative.toAdd (ordHom L u) = n.down
    rw [hu, toAdd_ofAdd]

/-! ## Degree-one vanishing and Tate acyclicity over an integer coefficient ring -/

/-- For an unramified finite Galois extension, degree-one Tate cohomology of the integer units
vanishes, over any integer coefficient ring.

A base-field unit of normalized order one splits the valuation sequence equivariantly, so the
connecting morphism out of degree zero vanishes; Tate Hilbert 90 in the coefficient-free form
`tate_one_units_isZero_of_addEquiv` closes the sequence. -/
theorem isZero_tate_integerUnitsOfCoeff_one_of_unramified (h : IsUnramifiedLocalExt k L) :
    IsZero (tateCohomology (galIntegerUnitsOfCoeff R k L) 1) := by
  change IsZero (tateCohomology (valShortComplexOfCoeff R k L).X₁ 1)
  obtain ⟨c, hc⟩ := ordHom_surjective (L := k) (Multiplicative.ofAdd (1 : ℤ))
  let cL : Lˣ := Units.map (algebraMap k L).toMonoidHom c
  have hcL : ordHom L cL = Multiplicative.ofAdd (1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    rw [show cL = Units.map (algebraMap k L).toMonoidHom c from rfl,
      ordHom_map_eq_ramificationIdx c, ramificationIdx'_eq_one_of_unramified h, hc]
    simp
  let sA : ULift.{u} ℤ →+ Additive Lˣ :=
    { toFun := fun n => Additive.ofMul (cL ^ n.down)
      map_zero' := by simp
      map_add' := by
        intro a b
        apply (Additive.toMul (α := Lˣ)).injective
        exact zpow_add cL a.down b.down }
  let s : Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ) ⟶ galUnitsOfCoeff R k L :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
      (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)).ρ (galUnitsOfCoeff R k L).ρ
      (coeffAddLinearMap sA)
      (by
        intro g n
        rw [Rep.trivial_ρ]
        simp only [LinearMap.id_apply]
        have ha : ((g • cL : Lˣ) : L) = (cL : L) := by
          rw [coe_galSMulUnits]
          simp [cL]
        have hpow : ((g • cL ^ n.down : Lˣ) : L) = ((cL ^ n.down : Lˣ) : L) := by
          have hz : ((g • cL ^ n.down : Lˣ) : L) = ((g • cL : Lˣ) : L) ^ n.down := by
            rw [coe_galSMulUnits, coe_galSMulUnits]
            simp
          rw [hz, ha]
          simp
        exact ((Additive.toMul (α := Lˣ)).injective (Units.ext hpow)).symm)
  have hs : s ≫ valOrdHomOfCoeff R k L = 𝟙 _ := by
    ext n
    change Multiplicative.toAdd (ordHom L (cL ^ n.down)) = n.down
    rw [map_zpow, hcL]
    simp
  let f := (tateCohomologyFunctor (R := R) (G := L ≃ₐ[k] L) 0).map (valOrdHomOfCoeff R k L)
  let sf := (tateCohomologyFunctor (R := R) (G := L ≃ₐ[k] L) 0).map s
  have hsf : sf ≫ f = 𝟙 _ := by
    dsimp [sf, f]
    rw [← Functor.map_comp, hs]
    exact (tateCohomologyFunctor (R := R) (G := L ≃ₐ[k] L) 0).map_id _
  letI : IsSplitEpi f := ⟨⟨sf, hsf⟩⟩
  have hδ : TateCohomology.δ (valShortComplexOfCoeff_shortExact R k L) 0 = 0 := by
    apply (TateCohomology.exact₃ (valShortComplexOfCoeff_shortExact R k L) 0).epi_f_iff.mp
    change Epi f
    infer_instance
  have hzero :
      (tateCohomologyFunctor (R := R) (G := L ≃ₐ[k] L) 1).map (valInclHomOfCoeff R k L) = 0 :=
    (tate_one_units_isZero_of_addEquiv (galUnitsOfCoeff R k L) (AddEquiv.refl (Additive Lˣ))
      (fun _ _ => rfl)).eq_of_tgt _ _
  simpa using
    (TateCohomology.exact₁ (valShortComplexOfCoeff_shortExact R k L) 0).isZero_X₂ hδ hzero

/-- **For an unramified finite Galois extension, the integer-unit representation has vanishing
Tate cohomology in every integral degree, over any integer coefficient ring.**

The Galois group is cyclic, so its Tate cohomology is two-periodic, and the degree-zero and
degree-one vanishing theorems supply representatives for the two parity classes. -/
theorem isZero_tate_integerUnitsOfCoeff_of_unramified (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    IsZero (tateCohomology (galIntegerUnitsOfCoeff R k L) n) := by
  letI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  exact Rep.TateLowDegree.isZero_tate_of_two_periodic
    (galIntegerUnitsOfCoeff R k L) g hg 0 n
    (isZero_tate_integerUnitsOfCoeff_zero_of_unramified R h)
    (by simpa using isZero_tate_integerUnitsOfCoeff_one_of_unramified R h)

variable (k L) in
/-- **Normalized valuation induces a canonical Tate-cohomology isomorphism in every integral
degree for an unramified finite Galois extension, over any integer coefficient ring.** -/
noncomputable def tateUnitsOrdIsoOfCoeff_of_unramified (h : IsUnramifiedLocalExt k L) (n : ℤ) :
    tateCohomology (galUnitsOfCoeff R k L) n ≅
      tateCohomology (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)) n :=
  TateCohomology.iso_right_of_shortExact (valShortComplexOfCoeff_shortExact R k L) n
    (isZero_tate_integerUnitsOfCoeff_of_unramified R h n)
    (isZero_tate_integerUnitsOfCoeff_of_unramified R h (n + 1))

end UnitFiltration

/-! ## Trivial lifted-integer coefficients over an integer coefficient ring -/

section TrivialCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- The lifted integers as a copy of an integer coefficient ring.  Scalar multiplication over
such a ring is the integral one, so the additive identification is already linear. -/
def uliftIntLinearEquivOfCoeff : ULift.{u} ℤ ≃ₗ[R] R :=
  coeffAddLinearEquiv (ULift.ringEquiv.toAddEquiv.trans (intRingEquiv R).symm.toAddEquiv)

/-- The quotient of an integer coefficient ring by the multiples of `n`, as a copy of `ZMod n`
in the ambient universe. -/
def quotientSpanLinearEquivOfCoeff (n : ℕ) :
    (R ⧸ Ideal.span ({(n : R)} : Set R)) ≃ₗ[R] ULift.{u} (ZMod n) :=
  coeffAddLinearEquiv
    (((Ideal.quotientEquiv (Ideal.span ({(n : R)} : Set R))
          (Ideal.span ({(n : ℤ)} : Set ℤ)) (intRingEquiv R) (by
            rw [Ideal.map_span, Set.image_singleton]
            simp)).trans
        (Int.quotientSpanNatEquivZMod n)).toAddEquiv.trans
      ULift.ringEquiv.symm.toAddEquiv)

/-- **Degree-zero Tate cohomology of the trivial lifted-integer representation.**  The cocycles
are all of the coefficient ring and the coboundaries are its `|G|`-multiples, so the quotient is
`ZMod |G|`.  This is `Rep.TateLowDegree.tate_zero_trivial_int_iso_zmod` over an arbitrary integer
coefficient ring, hence for a group in any universe. -/
noncomputable def tateH0TrivialIntIsoZModOfCoeff (G : Type u) [Group G] [Fintype G] :
    tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 0 ≅
      ModuleCat.of R (ULift.{u} (ZMod (Fintype.card G))) :=
  Rep.TateLowDegree.tateH0Iso (Rep.trivial R G (ULift.{u} ℤ)) ≪≫ LinearEquiv.toModuleIso
    ((Submodule.Quotient.equiv _ _
        (TateCohomology.trivialCyclesEquiv R G (ULift.{u} ℤ) (uliftIntLinearEquivOfCoeff R))
        (TateCohomology.trivialBoundaries_map R G (ULift.{u} ℤ)
          (uliftIntLinearEquivOfCoeff R))).trans
      (quotientSpanLinearEquivOfCoeff R (Fintype.card G)))

/-- **Degree-two Tate cohomology of the trivial lifted-integer representation, normalized by a
generator.**  This is `Rep.TateLowDegree.tate_two_trivial_int_iso_zmod` over an arbitrary integer
coefficient ring. -/
noncomputable def tateH2TrivialIntIsoZModOfCoeff (G : Type u) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 2 ≅
      ModuleCat.of R (ULift.{u} (ZMod (Fintype.card G))) :=
  (Rep.TateLowDegree.tatePeriodicity_int (Rep.trivial R G (ULift.{u} ℤ)) g hg 0).symm ≪≫
    tateH0TrivialIntIsoZModOfCoeff R G

end TrivialCoeff

/-! ## The unramified invariant and the fundamental class over an integer coefficient ring -/

section Invariant

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- **The Frobenius-normalized invariant isomorphism for an unramified extension, over an
integer coefficient ring.**

This is `invUnramified` for a base field in any universe: the arithmetic Frobenius generates the
unramified Galois group, and composing the valuation isomorphism with cyclic Tate periodicity
identifies `Ĥ²(Gal(L/k), Lˣ)` with `ZMod [L : k]`.  No `p`-adic hypothesis is needed, because the
valuation isomorphism used here is the one supplied by the unramified vanishing chain.  The target
is the lift of `ZMod [L : k]` to the ambient universe, since `ModuleCat R` for `R : Type u` has
carriers in `Type u`. -/
noncomputable def invUnramifiedOfCoeff (h : IsUnramifiedLocalExt k L) :
    tateCohomology (galUnitsOfCoeff R k L) 2 ≅
      ModuleCat.of R (ULift.{u} (ZMod (Module.finrank k L))) := by
  letI : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_unramified h
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  have horder : orderOf (arithFrobenius k L h) = Nat.card (L ≃ₐ[k] L) := by
    calc
      orderOf (arithFrobenius k L h) = Module.finrank k L :=
        (orderOf_arithFrobenius h).trans h
      _ = Nat.card (L ≃ₐ[k] L) := (IsGalois.card_aut_eq_finrank k L).symm
  have hgen : ∀ x, x ∈ Subgroup.zpowers (arithFrobenius k L h) := by
    have htop : Subgroup.zpowers (arithFrobenius k L h) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, horder])
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank k L
  rw [← hcard]
  exact tateUnitsOrdIsoOfCoeff_of_unramified R k L h 2 ≪≫
    tateH2TrivialIntIsoZModOfCoeff R (L ≃ₐ[k] L) (arithFrobenius k L h) hgen

/-- **The fundamental class of an unramified local extension, over an integer coefficient
ring.**  It is the unique class in `Ĥ²(Gal(L/k), Lˣ)` corresponding to `1 : ZMod [L : k]` under
`invUnramifiedOfCoeff`. -/
noncomputable def fundamentalClassOfCoeff (h : IsUnramifiedLocalExt k L) :
    ↥(tateCohomology (galUnitsOfCoeff R k L) 2) :=
  (invUnramifiedOfCoeff R h).inv (ULift.up (1 : ZMod (Module.finrank k L)))

/-- The Frobenius-normalized invariant of `fundamentalClassOfCoeff` is `1`. -/
@[simp] theorem invUnramifiedOfCoeff_fundamentalClassOfCoeff (h : IsUnramifiedLocalExt k L) :
    (invUnramifiedOfCoeff R h).hom (fundamentalClassOfCoeff R h) =
      ULift.up (1 : ZMod (Module.finrank k L)) := by
  change ((invUnramifiedOfCoeff R h).inv ≫ (invUnramifiedOfCoeff R h).hom) _ = _
  rw [Iso.inv_hom_id]
  rfl

end Invariant

end LocalFieldBasics

end
