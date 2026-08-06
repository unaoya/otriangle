import Otriangle.LFB.GaloisAction.NormQuotientOfCoeff

/-!
# Coefficient restriction and the regular lattice over an integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier module into a single
universe, so every statement about `Rep ℤ (L ≃ₐ[k] L)` pins the base field to `Type 0`.  This
module carries the first half of the mixed-characteristic Herbrand chain of `UnitsHerbrand` over
an arbitrary `IsIntegerCoeffRing`: coefficient restriction of representations, morphisms and
short complexes, transport of low-degree Tate finiteness and of the Herbrand quotient along
isomorphisms, and the left-regular (normal-basis) lattice layer.  The deep-unit, maximal-ideal
and degree-two finiteness layer continues in `UnitsHerbrandOfCoeffDeep`.

Nothing in `UnitsHerbrand` changes: the existing declarations keep their names, statements and
proofs verbatim as the `R := ℤ` instance of the declarations below.

## Main definitions and results

* `LocalFieldBasics.restrictRepToCoeff` / `LocalFieldBasics.restrictRepHomToCoeff` /
  `LocalFieldBasics.restrictRepIsoToCoeff` / `LocalFieldBasics.restrictShortComplexToCoeff`:
  restriction of scalars of an integral representation to an integer coefficient ring, on
  objects, morphisms, isomorphisms and short complexes.
* `LocalFieldBasics.tateFinite01_of_isoOfCoeff` /
  `LocalFieldBasics.herbrandQuotient_eq_of_isoOfCoeff`: transport of low-degree Tate finiteness
  and of the Herbrand quotient along an isomorphism over an integer coefficient ring.
* `LocalFieldBasics.restrictedLeftRegularOfCoeff_tateFinite01` /
  `LocalFieldBasics.restrictedLeftRegularOfCoeff_herbrandQuotient_eq_one`: the left-regular
  lattice has finite low Tate cohomology and Herbrand quotient one for a cyclic group.
* `LocalFieldBasics.normalBasisData_tateFinite01OfCoeff` /
  `LocalFieldBasics.normalBasisData_herbrandQuotient_eq_oneOfCoeff`: the same conclusions for a
  representation admitting a normal-basis integral lattice.
-/

open scoped NNReal Nat
open ValuativeRel CategoryTheory
open CategoryTheory.Limits
open IsLocalRing Rep Rep.TateLowDegree

namespace LocalFieldBasics

universe u

noncomputable section

/-! ## Restriction of scalars to an integer coefficient ring -/

section CoeffRestriction

variable (S : Type u) [CommRing S] [IsIntegerCoeffRing S]

/-- The tagging equivalence identifying an additive group with the additive form of its
multiplicative copy.  Its target has `Additive` as head symbol, so the module structure supplied
by an integer coefficient ring attaches to it without competing with any structure already
present on the group itself. -/
def addTagEquiv (M : Type*) [AddCommGroup M] : M ≃+ Additive (Multiplicative M) where
  toFun x := Additive.ofMul (Multiplicative.ofAdd x)
  invFun x := Multiplicative.toAdd (Additive.toMul x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addTagEquiv_symm_apply_apply {M : Type*} [AddCommGroup M] (x : M) :
    (addTagEquiv M).symm (addTagEquiv M x) = x := rfl

@[simp] theorem addTagEquiv_apply_symm_apply {M : Type*} [AddCommGroup M]
    (x : Additive (Multiplicative M)) : addTagEquiv M ((addTagEquiv M).symm x) = x := rfl

variable {R G : Type u} [CommRing R] [Group G]

/-- **Restriction of the scalar ring of a representation to an integer coefficient ring.**  The
carrier and the action are those of the given representation, read through the tagging
equivalence; only the coefficient ring is a parameter, so that Tate cohomology may be formed for
a group in any universe. -/
def restrictRepToCoeff (A : Rep R G) : Rep S G :=
  Rep.of (X := Additive (Multiplicative ↥A))
    { toFun := fun g => coeffAddLinearMap
        ((addTagEquiv ↥A).toAddMonoidHom.comp
          ((A.ρ g).toAddMonoidHom.comp (addTagEquiv ↥A).symm.toAddMonoidHom))
      map_one' := by
        apply LinearMap.ext
        intro x
        change addTagEquiv ↥A (A.ρ 1 ((addTagEquiv ↥A).symm x)) = x
        rw [map_one]
        exact congrArg (addTagEquiv ↥A) rfl |>.trans (addTagEquiv_apply_symm_apply x)
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro x
        change addTagEquiv ↥A (A.ρ (g * h) ((addTagEquiv ↥A).symm x)) =
          addTagEquiv ↥A (A.ρ g ((addTagEquiv ↥A).symm
            (addTagEquiv ↥A (A.ρ h ((addTagEquiv ↥A).symm x)))))
        rw [addTagEquiv_symm_apply_apply, map_mul]
        rfl }

/-- The coefficient-restricted action is the original action, read through the tagging
equivalence. -/
@[simp] theorem restrictRepToCoeff_ρ_apply (A : Rep R G) (g : G) (x : A) :
    (restrictRepToCoeff S A).ρ g (addTagEquiv ↥A x) = addTagEquiv ↥A (A.ρ g x) := rfl

/-- The representation norm is unchanged by coefficient restriction. -/
theorem restrictRepToCoeff_norm_apply [Fintype G] (A : Rep R G) (x : A) :
    (restrictRepToCoeff S A).ρ.norm (addTagEquiv ↥A x) = addTagEquiv ↥A (A.ρ.norm x) := by
  simp only [Representation.norm]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ => restrictRepToCoeff_ρ_apply S A g x

/-- Restriction of an equivariant morphism to an integer coefficient ring. -/
def restrictRepHomToCoeff {A B : Rep R G} (f : A ⟶ B) :
    restrictRepToCoeff S A ⟶ restrictRepToCoeff S B :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (restrictRepToCoeff S A).ρ (restrictRepToCoeff S B).ρ
    (coeffAddLinearMap
      ((addTagEquiv ↥B).toAddMonoidHom.comp
        (f.hom.toLinearMap.toAddMonoidHom.comp (addTagEquiv ↥A).symm.toAddMonoidHom))) (by
      intro g x
      change addTagEquiv ↥B (f.hom.toLinearMap ((addTagEquiv ↥A).symm
          (addTagEquiv ↥A (A.ρ g ((addTagEquiv ↥A).symm x))))) =
        addTagEquiv ↥B (B.ρ g ((addTagEquiv ↥B).symm
          (addTagEquiv ↥B (f.hom.toLinearMap ((addTagEquiv ↥A).symm x)))))
      rw [addTagEquiv_symm_apply_apply, addTagEquiv_symm_apply_apply]
      exact congrArg (addTagEquiv ↥B) (Rep.hom_comm_apply f g _))

/-- Restricting a morphism to an integer coefficient ring does not change its underlying
function. -/
@[simp] theorem restrictRepHomToCoeff_apply {A B : Rep R G} (f : A ⟶ B) (x : A) :
    (restrictRepHomToCoeff S f).hom.toLinearMap (addTagEquiv ↥A x) =
      addTagEquiv ↥B (f.hom.toLinearMap x) := rfl

/-- Restriction of an equivariant isomorphism to an integer coefficient ring. -/
def restrictRepIsoToCoeff {A B : Rep R G} (e : A ≅ B) :
    restrictRepToCoeff S A ≅ restrictRepToCoeff S B where
  hom := restrictRepHomToCoeff S e.hom
  inv := restrictRepHomToCoeff S e.inv
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change addTagEquiv ↥A (e.inv.hom.toLinearMap ((addTagEquiv ↥B).symm
      (addTagEquiv ↥B (e.hom.hom.toLinearMap ((addTagEquiv ↥A).symm x))))) = x
    rw [addTagEquiv_symm_apply_apply]
    exact congrArg (addTagEquiv ↥A) (Iso.hom_inv_id_apply e _) |>.trans
      (addTagEquiv_apply_symm_apply x)
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change addTagEquiv ↥B (e.hom.hom.toLinearMap ((addTagEquiv ↥A).symm
      (addTagEquiv ↥A (e.inv.hom.toLinearMap ((addTagEquiv ↥B).symm x))))) = x
    rw [addTagEquiv_symm_apply_apply]
    exact congrArg (addTagEquiv ↥B) (Iso.inv_hom_id_apply e _) |>.trans
      (addTagEquiv_apply_symm_apply x)

/-- Restriction of a short complex to an integer coefficient ring. -/
def restrictShortComplexToCoeff (T : ShortComplex (Rep R G)) : ShortComplex (Rep S G) :=
  ShortComplex.mk (restrictRepHomToCoeff S T.f) (restrictRepHomToCoeff S T.g) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change addTagEquiv ↥T.X₃ (T.g.hom.toLinearMap ((addTagEquiv ↥T.X₂).symm
      (addTagEquiv ↥T.X₂ (T.f.hom.toLinearMap ((addTagEquiv ↥T.X₁).symm x))))) = 0
    rw [addTagEquiv_symm_apply_apply]
    have hz : T.g.hom.toLinearMap (T.f.hom.toLinearMap ((addTagEquiv ↥T.X₁).symm x)) = 0 := by
      have h : (T.f ≫ T.g).hom.toLinearMap ((addTagEquiv ↥T.X₁).symm x) = 0 := by
        rw [T.zero]
        rfl
      exact h
    rw [hz]
    exact map_zero _)

/-- Scalar restriction to an integer coefficient ring preserves short exactness. -/
theorem restrictShortComplexToCoeff_shortExact (T : ShortComplex (Rep R G))
    (hT : T.ShortExact) : (restrictShortComplexToCoeff S T).ShortExact := by
  have hTM := hT.map_of_exact (forget₂ (Rep R G) (ModuleCat R))
  have hfun :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hTM.exact
  refine {
    exact := ?_
    mono_f := ?_
    epi_g := ?_ }
  · apply rep_shortComplex_exact
    intro x hx
    have hx' : T.g.hom.toLinearMap ((addTagEquiv ↥T.X₂).symm x) = 0 := by
      have h := congrArg (addTagEquiv ↥T.X₃).symm hx
      exact h.trans (map_zero _)
    obtain ⟨y, hy⟩ := (hfun ((addTagEquiv ↥T.X₂).symm x)).mp hx'
    have hy' : T.f.hom.toLinearMap y = (addTagEquiv ↥T.X₂).symm x := hy
    refine ⟨addTagEquiv ↥T.X₁ y, ?_⟩
    change addTagEquiv ↥T.X₂ (T.f.hom.toLinearMap ((addTagEquiv ↥T.X₁).symm
      (addTagEquiv ↥T.X₁ y))) = x
    rw [addTagEquiv_symm_apply_apply, hy']
    exact addTagEquiv_apply_symm_apply x
  · rw [Rep.mono_iff_injective]
    have hf := (Rep.mono_iff_injective T.f).mp hT.mono_f
    intro x y hxy
    have hxy' : T.f.hom.toLinearMap ((addTagEquiv ↥T.X₁).symm x) =
        T.f.hom.toLinearMap ((addTagEquiv ↥T.X₁).symm y) := by
      have h := congrArg (addTagEquiv ↥T.X₂).symm hxy
      exact h
    exact (addTagEquiv ↥T.X₁).symm.injective (hf hxy')
  · rw [Rep.epi_iff_surjective]
    have hg := (Rep.epi_iff_surjective T.g).mp hT.epi_g
    intro y
    obtain ⟨x, hx⟩ := hg ((addTagEquiv ↥T.X₃).symm y)
    have hx' : T.g.hom.toLinearMap x = (addTagEquiv ↥T.X₃).symm y := hx
    refine ⟨addTagEquiv ↥T.X₂ x, ?_⟩
    change addTagEquiv ↥T.X₃ (T.g.hom.toLinearMap ((addTagEquiv ↥T.X₂).symm
      (addTagEquiv ↥T.X₂ x))) = y
    rw [addTagEquiv_symm_apply_apply, hx']
    exact addTagEquiv_apply_symm_apply y

end CoeffRestriction

/-! ## Transport of low-degree finiteness and the Herbrand quotient -/

section CoeffTateTransport

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Low-degree Tate finiteness transports across a representation isomorphism, over any
coefficient ring in the ambient universe. -/
theorem tateFinite01_of_isoOfCoeff {A B : Rep R G} (e : A ≅ B) [Rep.TateFinite01 A] :
    Rep.TateFinite01 B := by
  let e0 := (tateCohomologyFunctor (R := R) (G := G) 0).mapIso e
  let e1 := (tateCohomologyFunctor (R := R) (G := G) 1).mapIso e
  constructor
  · letI : Finite ↑(tateCohomology A 0) := Rep.TateFinite01.finite_zero
    exact Finite.of_injective e0.inv
      ((ModuleCat.mono_iff_injective e0.inv).mp inferInstance)
  · letI : Finite ↑(tateCohomology A 1) := Rep.TateFinite01.finite_one
    exact Finite.of_injective e1.inv
      ((ModuleCat.mono_iff_injective e1.inv).mp inferInstance)

/-- The Herbrand quotient is invariant under a representation isomorphism, over any coefficient
ring in the ambient universe. -/
theorem herbrandQuotient_eq_of_isoOfCoeff {A B : Rep R G} (e : A ≅ B)
    [Rep.TateFinite01 A] [Rep.TateFinite01 B] :
    Rep.herbrandQuotient A = Rep.herbrandQuotient B := by
  let e0 := (tateCohomologyFunctor (R := R) (G := G) 0).mapIso e
  let e1 := (tateCohomologyFunctor (R := R) (G := G) 1).mapIso e
  simp only [Rep.herbrandQuotient]
  rw [Nat.card_congr e0.toLinearEquiv.toEquiv,
    Nat.card_congr e1.toLinearEquiv.toEquiv]

end CoeffTateTransport

/-! ## The regular lattice over an integer coefficient ring -/

section CoeffRegularNorm

variable (S : Type u) [CommRing S] [IsIntegerCoeffRing S]
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The representation norm of a coefficient-restricted representation, as a morphism. -/
theorem restrictRepToCoeff_norm_hom_apply (A : Rep R G) (x : A) :
    (restrictRepToCoeff S A).norm.hom.toLinearMap (addTagEquiv ↥A x) =
      addTagEquiv ↥A (A.norm.hom.toLinearMap x) :=
  restrictRepToCoeff_norm_apply S A x

/-- Membership in the norm image transports across coefficient restriction. -/
theorem restrictRepToCoeff_mem_range_norm (A : Rep R G) (x : restrictRepToCoeff S A) :
    x ∈ LinearMap.range (restrictRepToCoeff S A).norm.hom.toLinearMap ↔
      (addTagEquiv ↥A).symm x ∈ LinearMap.range A.norm.hom.toLinearMap := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(addTagEquiv ↥A).symm y, ?_⟩
    apply (addTagEquiv ↥A).injective
    rw [← restrictRepToCoeff_norm_hom_apply S A ((addTagEquiv ↥A).symm y),
      addTagEquiv_apply_symm_apply, hy, addTagEquiv_apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨addTagEquiv ↥A y, ?_⟩
    rw [restrictRepToCoeff_norm_hom_apply S A y, hy, addTagEquiv_apply_symm_apply]

/-- Membership in the kernel of the norm transports across coefficient restriction. -/
theorem restrictRepToCoeff_mem_ker_norm (A : Rep R G) (x : restrictRepToCoeff S A) :
    x ∈ LinearMap.ker (restrictRepToCoeff S A).norm.hom.toLinearMap ↔
      (addTagEquiv ↥A).symm x ∈ LinearMap.ker A.norm.hom.toLinearMap := by
  constructor
  · intro hx
    apply (addTagEquiv ↥A).injective
    rw [map_zero, ← restrictRepToCoeff_norm_hom_apply S A ((addTagEquiv ↥A).symm x),
      addTagEquiv_apply_symm_apply]
    exact hx
  · intro hx
    have hx0 : A.norm.hom.toLinearMap ((addTagEquiv ↥A).symm x) = 0 := hx
    have hval := restrictRepToCoeff_norm_hom_apply S A ((addTagEquiv ↥A).symm x)
    rw [addTagEquiv_apply_symm_apply, hx0, map_zero] at hval
    exact hval

end CoeffRegularNorm

section CoeffRegularCyclic

variable (S : Type u) [CommRing S] [IsIntegerCoeffRing S]
variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

omit [Fintype G] in
/-- The generator-minus-one morphism acts as the action minus the identity. -/
theorem applyAsHom_sub_one_apply {k : Type u} [CommRing k] (B : Rep k G) (g : G) (y : B) :
    (Rep.applyAsHom B g - 𝟙 B).hom.toLinearMap y = B.ρ g y - y := rfl

omit [Fintype G] in
/-- The generator-minus-one morphism of a coefficient-restricted representation. -/
theorem restrictRepToCoeff_applyAsHom_sub_apply (A : Rep R G) (g : G) (x : A) :
    (Rep.applyAsHom (restrictRepToCoeff S A) g - 𝟙 _).hom.toLinearMap (addTagEquiv ↥A x) =
      addTagEquiv ↥A ((Rep.applyAsHom A g - 𝟙 _).hom.toLinearMap x) := by
  rw [applyAsHom_sub_one_apply, applyAsHom_sub_one_apply, map_sub,
    restrictRepToCoeff_ρ_apply]
  rfl

omit [Fintype G] in
/-- Membership in the kernel of the generator-minus-one morphism transports across coefficient
restriction. -/
theorem restrictRepToCoeff_mem_ker_sub (A : Rep R G) (g : G) (x : restrictRepToCoeff S A) :
    x ∈ LinearMap.ker (Rep.applyAsHom (restrictRepToCoeff S A) g - 𝟙 _).hom.toLinearMap ↔
      (addTagEquiv ↥A).symm x ∈
        LinearMap.ker (Rep.applyAsHom A g - 𝟙 _).hom.toLinearMap := by
  constructor
  · intro hx
    apply (addTagEquiv ↥A).injective
    rw [map_zero,
      ← restrictRepToCoeff_applyAsHom_sub_apply S A g ((addTagEquiv ↥A).symm x),
      addTagEquiv_apply_symm_apply]
    exact hx
  · intro hx
    have hx0 : (Rep.applyAsHom A g - 𝟙 _).hom.toLinearMap ((addTagEquiv ↥A).symm x) = 0 := hx
    have hval := restrictRepToCoeff_applyAsHom_sub_apply S A g ((addTagEquiv ↥A).symm x)
    rw [addTagEquiv_apply_symm_apply, hx0, map_zero] at hval
    exact hval

omit [Fintype G] in
/-- Membership in the image of the generator-minus-one morphism transports across coefficient
restriction. -/
theorem restrictRepToCoeff_mem_range_sub (A : Rep R G) (g : G) (x : restrictRepToCoeff S A) :
    x ∈ LinearMap.range (Rep.applyAsHom (restrictRepToCoeff S A) g - 𝟙 _).hom.toLinearMap ↔
      (addTagEquiv ↥A).symm x ∈
        LinearMap.range (Rep.applyAsHom A g - 𝟙 _).hom.toLinearMap := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(addTagEquiv ↥A).symm y, ?_⟩
    apply (addTagEquiv ↥A).injective
    rw [← restrictRepToCoeff_applyAsHom_sub_apply S A g ((addTagEquiv ↥A).symm y),
      addTagEquiv_apply_symm_apply, hy, addTagEquiv_apply_symm_apply]
  · rintro ⟨y, hy⟩
    refine ⟨addTagEquiv ↥A y, ?_⟩
    rw [restrictRepToCoeff_applyAsHom_sub_apply S A g y, hy, addTagEquiv_apply_symm_apply]

/-- The norm-image calculation transports across coefficient restriction. -/
theorem restrictRepToCoeff_range_norm_eq_ker_sub (A : Rep R G) (g : G)
    (h : LinearMap.range A.norm.hom.toLinearMap =
      LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    LinearMap.range (restrictRepToCoeff S A).norm.hom.toLinearMap =
      LinearMap.ker (Rep.applyAsHom (restrictRepToCoeff S A) g - 𝟙 _).hom.toLinearMap := by
  ext x
  rw [restrictRepToCoeff_mem_range_norm S A x, restrictRepToCoeff_mem_ker_sub S A g x, h]

/-- The generator-minus-one image calculation transports across coefficient restriction. -/
theorem restrictRepToCoeff_range_sub_eq_ker_norm (A : Rep R G) (g : G)
    (h : LinearMap.range (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap =
      LinearMap.ker A.norm.hom.toLinearMap) :
    LinearMap.range (Rep.applyAsHom (restrictRepToCoeff S A) g - 𝟙 _).hom.toLinearMap =
      LinearMap.ker (restrictRepToCoeff S A).norm.hom.toLinearMap := by
  ext x
  rw [restrictRepToCoeff_mem_range_sub S A g x, restrictRepToCoeff_mem_ker_norm S A x, h]

/-- Degree-zero Tate cohomology of the coefficient-restricted left-regular module vanishes. -/
theorem restrictedLeftRegularOfCoeff_isZero_tateH0
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsZero (tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 0, y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (restrictRepToCoeff S (Rep.leftRegular R G)))).1
      inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateH0π_eq_zero_iff
    (restrictRepToCoeff S (Rep.leftRegular R G)) x).2 ?_
  rw [restrictRepToCoeff_range_norm_eq_ker_sub S (Rep.leftRegular R G) g
    (Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub R g hg)]
  have hxinv : (x : restrictRepToCoeff S (Rep.leftRegular R G)) ∈
      (restrictRepToCoeff S (Rep.leftRegular R G)).ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  change (Rep.applyAsHom (restrictRepToCoeff S (Rep.leftRegular R G)) g - 𝟙 _).hom
    (x : restrictRepToCoeff S (Rep.leftRegular R G)) = 0
  simpa [Rep.applyAsHom, sub_hom, sub_eq_zero] using hxinv g

/-- Degree-one Tate cohomology of the coefficient-restricted left-regular module vanishes. -/
theorem restrictedLeftRegularOfCoeff_isZero_tateH1
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsZero (tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 1, y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateπOdd (restrictRepToCoeff S (Rep.leftRegular R G))
        g hg 1 odd_one)).1 inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateπOdd_eq_zero_iff
    (restrictRepToCoeff S (Rep.leftRegular R G)) g hg 1 odd_one x).2 ?_
  rw [restrictRepToCoeff_range_sub_eq_ker_norm S (Rep.leftRegular R G) g
    (Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_norm R g hg)]
  exact x.2

end CoeffRegularCyclic

section CoeffLattice

variable (S : Type u) [CommRing S] [IsIntegerCoeffRing S]
variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The coefficient-restricted left-regular module has finite low Tate cohomology. -/
theorem restrictedLeftRegularOfCoeff_tateFinite01 [IsCyclic G] :
    Rep.TateFinite01 (restrictRepToCoeff S (Rep.leftRegular R G)) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hzero := restrictedLeftRegularOfCoeff_isZero_tateH0 S (R := R) g hg
  have hone := restrictedLeftRegularOfCoeff_isZero_tateH1 S (R := R) g hg
  letI : Subsingleton ↑(tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 0) :=
    ModuleCat.subsingleton_of_isZero hzero
  letI : Subsingleton ↑(tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 1) :=
    ModuleCat.subsingleton_of_isZero hone
  exact ⟨Finite.of_subsingleton, Finite.of_subsingleton⟩

/-- The coefficient-restricted left-regular module has Herbrand quotient one. -/
theorem restrictedLeftRegularOfCoeff_herbrandQuotient_eq_one [IsCyclic G]
    [Rep.TateFinite01 (restrictRepToCoeff S (Rep.leftRegular R G))] :
    Rep.herbrandQuotient (restrictRepToCoeff S (Rep.leftRegular R G)) = 1 := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hzero := restrictedLeftRegularOfCoeff_isZero_tateH0 S (R := R) g hg
  have hone := restrictedLeftRegularOfCoeff_isZero_tateH1 S (R := R) g hg
  letI : Subsingleton ↑(tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 0) :=
    ModuleCat.subsingleton_of_isZero hzero
  letI : Subsingleton ↑(tateCohomology (restrictRepToCoeff S (Rep.leftRegular R G)) 1) :=
    ModuleCat.subsingleton_of_isZero hone
  simp [Rep.herbrandQuotient]

/-- A finite-index regular lattice gives finite low Tate cohomology after restricting
coefficients to an integer coefficient ring. -/
theorem normalBasisData_tateFinite01OfCoeff [IsCyclic G] {A : Rep R G}
    (D : NormalBasisIntegralLatticeData A) :
    Rep.TateFinite01 (restrictRepToCoeff S A) := by
  let T0 := ShortComplex.mk D.incl D.proj D.zero
  let T := restrictShortComplexToCoeff S T0
  have hT : T.ShortExact := restrictShortComplexToCoeff_shortExact S T0 D.shortExact
  let eReg : T.X₁ ≅ restrictRepToCoeff S (Rep.leftRegular R G) :=
    restrictRepIsoToCoeff S (Classical.choice D.regular)
  letI : Rep.TateFinite01 (restrictRepToCoeff S (Rep.leftRegular R G)) :=
    restrictedLeftRegularOfCoeff_tateFinite01 S
  letI : Rep.TateFinite01 T.X₁ := tateFinite01_of_isoOfCoeff eReg.symm
  letI : Finite T.X₃ := by
    change Finite (Additive (Multiplicative ↥D.quotient))
    haveI : Finite ↥D.quotient := D.finite_quotient
    exact Finite.of_equiv _ (addTagEquiv ↥D.quotient).toEquiv
  letI : Rep.TateFinite01 T.X₃ := TateCohomology.finite01_of_finite T.X₃
  letI : Rep.TateFinite01 T.X₂ := TateCohomology.finite01_middle_of_shortExact T hT
  change Rep.TateFinite01 T.X₂
  infer_instance

/-- A finite-index regular lattice has Herbrand quotient one after restricting coefficients to an
integer coefficient ring. -/
theorem normalBasisData_herbrandQuotient_eq_oneOfCoeff [IsCyclic G] {A : Rep R G}
    (D : NormalBasisIntegralLatticeData A)
    [Rep.TateFinite01 (restrictRepToCoeff S A)] :
    Rep.herbrandQuotient (restrictRepToCoeff S A) = 1 := by
  let T0 := ShortComplex.mk D.incl D.proj D.zero
  let T := restrictShortComplexToCoeff S T0
  have hT : T.ShortExact := restrictShortComplexToCoeff_shortExact S T0 D.shortExact
  let eReg : T.X₁ ≅ restrictRepToCoeff S (Rep.leftRegular R G) :=
    restrictRepIsoToCoeff S (Classical.choice D.regular)
  letI : Rep.TateFinite01 (restrictRepToCoeff S (Rep.leftRegular R G)) :=
    restrictedLeftRegularOfCoeff_tateFinite01 S
  letI : Rep.TateFinite01 T.X₁ := tateFinite01_of_isoOfCoeff eReg.symm
  letI : Finite T.X₃ := by
    change Finite (Additive (Multiplicative ↥D.quotient))
    haveI : Finite ↥D.quotient := D.finite_quotient
    exact Finite.of_equiv _ (addTagEquiv ↥D.quotient).toEquiv
  letI : Rep.TateFinite01 T.X₃ := TateCohomology.finite01_of_finite T.X₃
  letI : Rep.TateFinite01 T.X₂ := by
    change Rep.TateFinite01 (restrictRepToCoeff S A)
    infer_instance
  have hreg : Rep.herbrandQuotient T.X₁ = 1 := by
    rw [herbrandQuotient_eq_of_isoOfCoeff eReg]
    exact restrictedLeftRegularOfCoeff_herbrandQuotient_eq_one S
  have hquot : Rep.herbrandQuotient T.X₃ = 1 :=
    TateCohomology.herbrandQuotient_eq_one_of_finite T.X₃
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact T hT
  have hmiddle : Rep.herbrandQuotient T.X₂ = 1 := by
    rw [hmul, hreg, hquot, mul_one]
  exact hmiddle

end CoeffLattice

end

end LocalFieldBasics
