import Otriangle.LFB.GaloisAction.NormQuotientOfCoeff

/-!
# The local Herbrand chain over an arbitrary integer coefficient ring

`tateCohomology` forces the coefficient ring, the group and the carrier module into a single
universe, so every statement about `Rep ℤ (L ≃ₐ[k] L)` pins the base field to `Type 0`.  This
module carries the mixed-characteristic Herbrand chain of `UnitsHerbrand` — coefficient
restriction of representations, the regular lattice, the maximal-ideal powers, integer units,
field units, the cyclic norm index and the degree-two finiteness and cardinality estimates — over
an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.

Nothing in `UnitsHerbrand` changes: the existing declarations keep their names, statements and
proofs verbatim as the `R := ℤ` instance of the declarations below.

## Main results

* `LocalFieldBasics.tateFinite01_galUnitsOfCoeff` /
  `LocalFieldBasics.herbrandQuotient_unitsOfCoeff_eq_finrank`: low-degree finiteness and the
  Herbrand quotient of the unit representation for a cyclic extension.
* `LocalFieldBasics.local_cyclic_norm_index_eqOfCoeff`: the first local norm-index equality.
* `LocalFieldBasics.tate_two_unitsOfCoeff_finite` /
  `LocalFieldBasics.tate_two_unitsOfCoeff_card_le`: finiteness and the degree bound for the
  degree-two Tate cohomology of units.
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

/-! ## Local Herbrand data over an integer coefficient ring -/

section CoeffLocalHerbrand

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- The trivial lifted-integer representation has finite low Tate cohomology, over an integer
coefficient ring. -/
theorem tateFinite01_trivialIntOfCoeff (G : Type u) [Group G] [Fintype G] [IsCyclic G] :
    Rep.TateFinite01 (Rep.trivial R G (ULift.{u} ℤ)) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A := Rep.trivial R G (ULift.{u} ℤ)
  have hnorm : Function.Injective A.norm.hom := by
    intro x y hxy
    apply ULift.ext
    have hx : A.ρ.norm x = ∑ _g : G, x := by
      simp only [Representation.norm]
      rw [LinearMap.sum_apply]
      rfl
    have hy : A.ρ.norm y = ∑ _g : G, y := by
      simp only [Representation.norm]
      rw [LinearMap.sum_apply]
      rfl
    have hxy' : A.ρ.norm x = A.ρ.norm y := hxy
    rw [hx, hy, Finset.sum_const, Finset.sum_const] at hxy'
    have hcard : (Fintype.card G) • (x : ULift.{u} ℤ) = (Fintype.card G) • y := by
      simpa [Finset.card_univ] using hxy'
    have hdown : (Fintype.card G : ℤ) * x.down = (Fintype.card G : ℤ) * y.down := by
      have h3 : (Fintype.card G) • x.down = (Fintype.card G) • y.down :=
        congrArg ULift.down hcard
      simpa only [nsmul_eq_mul] using h3
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne') hdown
  let T := Rep.FiniteCyclicGroup.subCompNormHom A g
  have hT : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx0 : x = 0 := hnorm (by simpa [T] using hx)
    exact ⟨0, by simp [T, hx0]⟩
  have hzeroHomology : IsZero T.homology := T.exact_iff_isZero_homology.mp hT
  have hzeroOne : IsZero (tateCohomology A 1) :=
    hzeroHomology.of_iso (Rep.TateLowDegree.tateIsoOdd A g hg 1 odd_one)
  haveI : Subsingleton ↑(tateCohomology A 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  constructor
  · letI : Finite (ULift.{u} (ZMod (Fintype.card G))) := by
      have : Finite (ZMod (Fintype.card G)) := by
        haveI : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
        infer_instance
      exact Finite.of_equiv _ Equiv.ulift.symm
    exact Finite.of_injective (tateH0TrivialIntIsoZModOfCoeff R G).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · exact Finite.of_subsingleton

/-- The Herbrand quotient of the trivial lifted-integer representation is the group order, over
an integer coefficient ring. -/
theorem herbrandQuotient_trivialIntOfCoeff_eq_card (G : Type u) [Group G] [Fintype G]
    [IsCyclic G] [Rep.TateFinite01 (Rep.trivial R G (ULift.{u} ℤ))] :
    Rep.herbrandQuotient (Rep.trivial R G (ULift.{u} ℤ)) = (Fintype.card G : ℚ) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  haveI : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  have hzeroOne : IsZero (tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 1) := by
    have hnorm : Function.Injective (Rep.trivial R G (ULift.{u} ℤ)).norm.hom := by
      intro x y hxy
      apply ULift.ext
      have hx : (Rep.trivial R G (ULift.{u} ℤ)).ρ.norm x = ∑ _g : G, x := by
        simp only [Representation.norm]
        rw [LinearMap.sum_apply]
        rfl
      have hy : (Rep.trivial R G (ULift.{u} ℤ)).ρ.norm y = ∑ _g : G, y := by
        simp only [Representation.norm]
        rw [LinearMap.sum_apply]
        rfl
      have hxy' : (Rep.trivial R G (ULift.{u} ℤ)).ρ.norm x =
        (Rep.trivial R G (ULift.{u} ℤ)).ρ.norm y := hxy
      rw [hx, hy, Finset.sum_const, Finset.sum_const] at hxy'
      have hcard : (Fintype.card G) • (x : ULift.{u} ℤ) = (Fintype.card G) • y := by
        simpa [Finset.card_univ] using hxy'
      have hdown : (Fintype.card G : ℤ) * x.down = (Fintype.card G : ℤ) * y.down := by
        have h3 : (Fintype.card G) • x.down = (Fintype.card G) • y.down :=
          congrArg ULift.down hcard
        simpa only [nsmul_eq_mul] using h3
      exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne') hdown
    let T := Rep.FiniteCyclicGroup.subCompNormHom (Rep.trivial R G (ULift.{u} ℤ)) g
    have hT : T.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx0 : x = 0 := hnorm (by simpa [T] using hx)
      exact ⟨0, by simp [T, hx0]⟩
    exact (T.exact_iff_isZero_homology.mp hT).of_iso
      (Rep.TateLowDegree.tateIsoOdd (Rep.trivial R G (ULift.{u} ℤ)) g hg 1 odd_one)
  haveI : Subsingleton ↑(tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  have hone : Nat.card ↑(tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 1) = 1 :=
    Nat.card_unique
  have hzero : Nat.card ↑(tateCohomology (Rep.trivial R G (ULift.{u} ℤ)) 0) =
      Fintype.card G := by
    rw [Nat.card_congr (tateH0TrivialIntIsoZModOfCoeff R G).toLinearEquiv.toEquiv]
    calc
      Nat.card (ULift.{u} (ZMod (Fintype.card G)))
          = Nat.card (ZMod (Fintype.card G)) := Nat.card_congr Equiv.ulift
      _ = Fintype.card G := by
        rw [Nat.card_eq_fintype_card, ZMod.card]
  simp only [Rep.herbrandQuotient, hone, hzero, Nat.cast_one, div_one]

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

variable (k L) in
/-- **The maximal-ideal power representation over an integer coefficient ring.**  This is
`maximalIdealPowIntRep` with the coefficient ring as a parameter. -/
abbrev maximalIdealPowRepOfCoeff (n : ℕ) : Rep R (L ≃ₐ[k] L) :=
  restrictRepToCoeff R (maximalIdealPowRep (k := k) (L := L) n)

/-- Low-degree Tate finiteness for maximal-ideal powers over an integer coefficient ring. -/
theorem tateFinite01_maximalIdealPowOfCoeff [IsCyclic (L ≃ₐ[k] L)] (n : ℕ) :
    Rep.TateFinite01 (maximalIdealPowRepOfCoeff R k L n) := by
  obtain ⟨D⟩ := normalBasisIntegralLatticeData_of_localField (k := k) (L := L) n
  exact normalBasisData_tateFinite01OfCoeff R D

/-- Herbrand quotient calculation for maximal-ideal powers over an integer coefficient ring. -/
theorem herbrandQuotient_maximalIdealPowOfCoeff_eq_one [IsCyclic (L ≃ₐ[k] L)] (n : ℕ)
    [Rep.TateFinite01 (maximalIdealPowRepOfCoeff R k L n)] :
    Rep.herbrandQuotient (maximalIdealPowRepOfCoeff R k L n) = 1 := by
  obtain ⟨D⟩ := normalBasisIntegralLatticeData_of_localField (k := k) (L := L) n
  exact normalBasisData_herbrandQuotient_eq_oneOfCoeff R D

/-- **Deep higher units are the corresponding power of the maximal ideal**, over an integer
coefficient ring.  This is `deepHigherUnitRepIsoMaximalIdealPow` with the coefficient ring as a
parameter. -/
theorem deepHigherUnitRepIsoMaximalIdealPowOfCoeff (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    ∃ n : ℕ, n * (p - 1) > absRamificationIdx (p := p) L ∧
      Nonempty (higherUnitRepOfCoeff R k L n ≅ maximalIdealPowRepOfCoeff R k L n) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := deepHigherUnitRepIsoMaximalIdealPow (k := k) (L := L) p
  refine ⟨n, hn, ⟨?_⟩⟩
  let tag := addTagEquiv ↥(maximalIdealPowRep (k := k) (L := L) n)
  let eAdd : ↥(higherUnitRepOfCoeff R k L n) ≃+ ↥(maximalIdealPowRepOfCoeff R k L n) :=
    { toFun := fun x => tag (e.hom.hom.toLinearMap x)
      invFun := fun y => e.inv.hom.toLinearMap (tag.symm y)
      left_inv := fun x => by
        change e.inv.hom.toLinearMap (tag.symm (tag (e.hom.hom.toLinearMap x))) = x
        rw [addTagEquiv_symm_apply_apply]
        exact Iso.hom_inv_id_apply e x
      right_inv := fun y => by
        change tag (e.hom.hom.toLinearMap (e.inv.hom.toLinearMap (tag.symm y))) = y
        exact (congrArg tag (Iso.inv_hom_id_apply e (tag.symm y))).trans
          (addTagEquiv_apply_symm_apply y)
      map_add' := fun x y => by
        change tag (e.hom.hom.toLinearMap (x + y)) =
          tag (e.hom.hom.toLinearMap x) + tag (e.hom.hom.toLinearMap y)
        exact (congrArg tag (map_add e.hom.hom.toLinearMap x y)).trans (map_add tag _ _) }
  refine Rep.mkIso <| Representation.Equiv.mk
    (coeffAddLinearEquiv (R := R) eAdd) ?_
  intro σ
  apply LinearMap.ext
  intro x
  change tag (e.hom.hom.toLinearMap ((higherUnitRepOfCoeff R k L n).ρ σ x)) =
    (maximalIdealPowRepOfCoeff R k L n).ρ σ (tag (e.hom.hom.toLinearMap x))
  rw [restrictRepToCoeff_ρ_apply]
  exact congrArg tag (Rep.hom_comm_apply e.hom σ x)

/-- The submodule of integer units underlying the `n`-th higher-unit subgroup, over an integer
coefficient ring. -/
abbrev higherUnitSubmoduleOfCoeff (n : ℕ) : Submodule R (Additive 𝒪[L]ˣ) :=
  coeffAddSubgroupSubmodule (R := R) (higherUnitGroup L n).toAddSubgroup

/-- The submodule underlying the `n`-th higher-unit subgroup is Galois-stable. -/
theorem higherUnitSubmoduleOfCoeff_stable (n : ℕ) : ∀ σ,
    higherUnitSubmoduleOfCoeff R (L := L) n ≤
      (higherUnitSubmoduleOfCoeff R (L := L) n).comap
        ((galIntegerUnitsOfCoeff R k L).ρ σ) := by
  intro σ x hx
  change Additive.toMul ((galIntegerUnitsOfCoeff R k L).ρ σ x) ∈ higherUnitGroup L n
  let y : ↥(higherUnitGroup L n) := ⟨Additive.toMul x, hx⟩
  exact (σ • y).2

variable (k L) in
/-- The quotient representation `𝒪[L]ˣ/U⁽ⁿ⁾` over an integer coefficient ring. -/
abbrev higherUnitQuotientRepOfCoeff (n : ℕ) : Rep R (L ≃ₐ[k] L) :=
  Rep.quotient (galIntegerUnitsOfCoeff R k L) (higherUnitSubmoduleOfCoeff R (L := L) n)
    (higherUnitSubmoduleOfCoeff_stable R (k := k) (L := L) n)

variable (k L) in
/-- Galois-equivariant inclusion of the `n`-th higher-unit representation into integer units,
over an integer coefficient ring. -/
def higherUnitInclOfCoeff (n : ℕ) :
    higherUnitRepOfCoeff R k L n ⟶ galIntegerUnitsOfCoeff R k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRepOfCoeff R k L n).ρ (galIntegerUnitsOfCoeff R k L).ρ
    (coeffIntLinearMap (R := R) (higherUnitInclUnitsLinearMap (L := L) n)) (by
      intro σ x
      rfl)

variable (k L) in
/-- Canonical projection from integer units to the `n`-th higher-unit quotient representation,
over an integer coefficient ring. -/
def higherUnitProjOfCoeff (n : ℕ) :
    galIntegerUnitsOfCoeff R k L ⟶ higherUnitQuotientRepOfCoeff R k L n :=
  Rep.mkQ (galIntegerUnitsOfCoeff R k L) (higherUnitSubmoduleOfCoeff R (L := L) n)
    (higherUnitSubmoduleOfCoeff_stable R (k := k) (L := L) n)

variable (k L) in
/-- The higher-unit inclusion is killed by the canonical quotient projection. -/
theorem higherUnitCanonicalOfCoeff_zero (n : ℕ) :
    higherUnitInclOfCoeff R k L n ≫ higherUnitProjOfCoeff R k L n = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.2

variable (k L) in
/-- The representation-level complex `0 → U⁽ⁿ⁾ → 𝒪[L]ˣ → 𝒪[L]ˣ/U⁽ⁿ⁾ → 0` over an integer
coefficient ring. -/
def higherUnitShortComplexOfCoeff (n : ℕ) : ShortComplex (Rep R (L ≃ₐ[k] L)) :=
  ShortComplex.mk (higherUnitInclOfCoeff R k L n) (higherUnitProjOfCoeff R k L n)
    (higherUnitCanonicalOfCoeff_zero R k L n)

variable (k L) in
/-- The higher-unit quotient complex over an integer coefficient ring is short exact. -/
theorem higherUnitShortComplexOfCoeff_shortExact (n : ℕ) :
    (higherUnitShortComplexOfCoeff R k L n).ShortExact where
  exact := by
    refine rep_shortComplex_exact (higherUnitShortComplexOfCoeff R k L n) ?_
    intro x hx
    have hx' : x ∈ higherUnitSubmoduleOfCoeff R (L := L) n :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    exact ⟨Additive.ofMul ⟨Additive.toMul x, hx'⟩, rfl⟩
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro x y hxy
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul hxy
  epi_g := by
    rw [Rep.epi_iff_surjective]
    exact Submodule.mkQ_surjective _

variable (k L) in
/-- The higher-unit quotient representation over an integer coefficient ring is finite. -/
theorem higherUnitQuotientRepOfCoeff_finite (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (n : ℕ) (hn : 1 ≤ n) : Finite (higherUnitQuotientRepOfCoeff R k L n) := by
  letI : Finite (𝒪[L]ˣ ⧸ higherUnitGroup L n) :=
    finite_integerUnits_quotient_higherUnit (k := k) (L := L) p n hn
  exact Finite.of_injective
    (show higherUnitQuotientRepOfCoeff R k L n →
      Additive (𝒪[L]ˣ ⧸ higherUnitGroup L n) from fun x => x)
    (fun _ _ h => h)

/-- Low-degree Tate finiteness for integer units over an integer coefficient ring. -/
theorem tateFinite01_integerUnitsOfCoeff (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] : Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := deepHigherUnitRepIsoMaximalIdealPowOfCoeff R (k := k) (L := L) p
  have hnpos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [hn0] at hn
  letI : Rep.TateFinite01 (maximalIdealPowRepOfCoeff R k L n) :=
    tateFinite01_maximalIdealPowOfCoeff R n
  letI : Rep.TateFinite01 (higherUnitRepOfCoeff R k L n) := tateFinite01_of_isoOfCoeff e.symm
  let T := higherUnitShortComplexOfCoeff R k L n
  have hT : T.ShortExact := higherUnitShortComplexOfCoeff_shortExact R k L n
  letI : Finite T.X₃ := higherUnitQuotientRepOfCoeff_finite R k L p n hnpos
  letI : Rep.TateFinite01 T.X₃ := TateCohomology.finite01_of_finite T.X₃
  letI : Rep.TateFinite01 T.X₁ := by
    change Rep.TateFinite01 (higherUnitRepOfCoeff R k L n)
    infer_instance
  have h := TateCohomology.finite01_middle_of_shortExact T hT
  change Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L) at h
  exact h

/-- Herbrand quotient of integer units over an integer coefficient ring. -/
theorem herbrandQuotient_integerUnitsOfCoeff_eq_one (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] [Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L)] :
    Rep.herbrandQuotient (galIntegerUnitsOfCoeff R k L) = 1 := by
  obtain ⟨n, hn, ⟨e⟩⟩ := deepHigherUnitRepIsoMaximalIdealPowOfCoeff R (k := k) (L := L) p
  have hnpos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [hn0] at hn
  letI : Rep.TateFinite01 (maximalIdealPowRepOfCoeff R k L n) :=
    tateFinite01_maximalIdealPowOfCoeff R n
  letI : Rep.TateFinite01 (higherUnitRepOfCoeff R k L n) := tateFinite01_of_isoOfCoeff e.symm
  have hhigher : Rep.herbrandQuotient (higherUnitRepOfCoeff R k L n) = 1 := by
    rw [herbrandQuotient_eq_of_isoOfCoeff e]
    exact herbrandQuotient_maximalIdealPowOfCoeff_eq_one R n
  let T := higherUnitShortComplexOfCoeff R k L n
  have hT : T.ShortExact := higherUnitShortComplexOfCoeff_shortExact R k L n
  letI : Finite T.X₃ := higherUnitQuotientRepOfCoeff_finite R k L p n hnpos
  letI : Rep.TateFinite01 T.X₃ := TateCohomology.finite01_of_finite T.X₃
  letI : Rep.TateFinite01 T.X₁ := by
    change Rep.TateFinite01 (higherUnitRepOfCoeff R k L n)
    infer_instance
  letI : Rep.TateFinite01 T.X₂ := by
    change Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L)
    infer_instance
  have hquot : Rep.herbrandQuotient T.X₃ = 1 :=
    TateCohomology.herbrandQuotient_eq_one_of_finite T.X₃
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact T hT
  change Rep.herbrandQuotient (galIntegerUnitsOfCoeff R k L) =
    Rep.herbrandQuotient (higherUnitRepOfCoeff R k L n) *
      Rep.herbrandQuotient T.X₃ at hmul
  rw [hmul, hhigher, hquot, mul_one]

/-- Low-degree Tate finiteness for field units over an integer coefficient ring. -/
theorem tateFinite01_galUnitsOfCoeff (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] : Rep.TateFinite01 (galUnitsOfCoeff R k L) := by
  letI : Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L) :=
    tateFinite01_integerUnitsOfCoeff R p
  letI : Rep.TateFinite01 (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)) :=
    tateFinite01_trivialIntOfCoeff R (L ≃ₐ[k] L)
  let T := valShortComplexOfCoeff R k L
  letI : Rep.TateFinite01 T.X₁ := by
    change Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L)
    infer_instance
  letI : Rep.TateFinite01 T.X₃ := by
    change Rep.TateFinite01 (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ))
    infer_instance
  have h := TateCohomology.finite01_middle_of_shortExact T
    (valShortComplexOfCoeff_shortExact R k L)
  change Rep.TateFinite01 (galUnitsOfCoeff R k L) at h
  exact h

/-- Herbrand quotient of field units over an integer coefficient ring. -/
theorem herbrandQuotient_unitsOfCoeff_eq_finrank (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] [Rep.TateFinite01 (galUnitsOfCoeff R k L)] :
    Rep.herbrandQuotient (galUnitsOfCoeff R k L) = (Module.finrank k L : ℚ) := by
  letI : Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L) :=
    tateFinite01_integerUnitsOfCoeff R p
  letI : Rep.TateFinite01 (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)) :=
    tateFinite01_trivialIntOfCoeff R (L ≃ₐ[k] L)
  have hi : Rep.herbrandQuotient (galIntegerUnitsOfCoeff R k L) = 1 :=
    herbrandQuotient_integerUnitsOfCoeff_eq_one R p
  have hz : Rep.herbrandQuotient (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)) =
      (Fintype.card (L ≃ₐ[k] L) : ℚ) :=
    herbrandQuotient_trivialIntOfCoeff_eq_card R (L ≃ₐ[k] L)
  let T := valShortComplexOfCoeff R k L
  letI : Rep.TateFinite01 T.X₁ := by
    change Rep.TateFinite01 (galIntegerUnitsOfCoeff R k L)
    infer_instance
  letI : Rep.TateFinite01 T.X₂ := by
    change Rep.TateFinite01 (galUnitsOfCoeff R k L)
    infer_instance
  letI : Rep.TateFinite01 T.X₃ := by
    change Rep.TateFinite01 (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ))
    infer_instance
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact T
    (valShortComplexOfCoeff_shortExact R k L)
  change Rep.herbrandQuotient (galUnitsOfCoeff R k L) =
    Rep.herbrandQuotient (galIntegerUnitsOfCoeff R k L) *
      Rep.herbrandQuotient (Rep.trivial R (L ≃ₐ[k] L) (ULift.{u} ℤ)) at hmul
  rw [hmul, hi, hz, one_mul]
  norm_cast
  simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank k L

/-- **The first local norm-index equality for a base field in any universe.**  This is
`local_cyclic_norm_index_eq` without the `Type 0` restriction; the statement does not mention
coefficients, and the proof runs the Herbrand chain over `ULift ℤ`. -/
theorem local_cyclic_norm_index_eq_of_localField (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ∧
      Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) =
        Module.finrank k L := by
  let R : Type u := ULift.{u} ℤ
  letI : Rep.TateFinite01 (galUnitsOfCoeff R k L) := tateFinite01_galUnitsOfCoeff R p
  let Q := kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range
  let e0 := tate_zero_units_iso_normQuotientOfCoeff R (k := k) (L := L)
  letI : Finite ↑(tateCohomology (galUnitsOfCoeff R k L) 0) :=
    Rep.TateFinite01.finite_zero
  letI : Finite (Additive Q) := Finite.of_injective e0.inv
    ((ModuleCat.mono_iff_injective e0.inv).mp inferInstance)
  have hfinite : Finite Q := by
    change Finite (Additive Q)
    infer_instance
  have hzeroOne : IsZero (tateCohomology (galUnitsOfCoeff R k L) 1) :=
    tate_one_units_isZero_of_addEquiv _ (AddEquiv.refl (Additive Lˣ)) (fun _ _ => rfl)
  letI : Subsingleton ↑(tateCohomology (galUnitsOfCoeff R k L) 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  have hcardOne : Nat.card ↑(tateCohomology (galUnitsOfCoeff R k L) 1) = 1 := Nat.card_unique
  have hh := herbrandQuotient_unitsOfCoeff_eq_finrank R (k := k) (L := L) p
  have hcardQ : Nat.card ↑(tateCohomology (galUnitsOfCoeff R k L) 0) = Nat.card Q := by
    calc
      _ = Nat.card (Additive (kˣ ⧸
          (Units.map (Algebra.norm k : L →* k)).range)) :=
        Nat.card_congr e0.toLinearEquiv.toEquiv
      _ = Nat.card Q := by rfl
  have hcast : (Nat.card Q : ℚ) = (Module.finrank k L : ℚ) := by
    rw [← hcardQ]
    simp only [Rep.herbrandQuotient] at hh
    rw [hcardOne, Nat.cast_one, div_one] at hh
    exact hh
  refine ⟨hfinite, ?_⟩
  exact_mod_cast hcast

/-- The local norm quotient of a cyclic extension has cardinality at most the extension degree,
for a base field in any universe. -/
theorem local_cyclic_norm_index_le_of_localField (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ∧
      Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ≤
        Module.finrank k L := by
  have h := local_cyclic_norm_index_eq_of_localField (k := k) (L := L) p
  exact ⟨h.1, h.2.le⟩

/-- For a cyclic extension, the degree-two Tate cohomology of field units is finite, over an
integer coefficient ring. -/
theorem tate_two_unitsOfCoeff_finite_cyclic (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) := by
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  let e02 : tateCohomology (galUnitsOfCoeff R k L) 0 ≅
      tateCohomology (galUnitsOfCoeff R k L) 2 := by
    simpa using Rep.TateLowDegree.tatePeriodicity_int (galUnitsOfCoeff R k L) g hg 0
  let e0Q := tate_zero_units_iso_normQuotientOfCoeff R (k := k) (L := L)
  letI : Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) :=
    (local_cyclic_norm_index_le_of_localField (k := k) (L := L) p).1
  letI : Finite (Additive (kˣ ⧸
      (Units.map (Algebra.norm k : L →* k)).range)) := by
    change Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range)
    infer_instance
  letI : Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 0) :=
    Finite.of_injective e0Q.hom ((ModuleCat.mono_iff_injective e0Q.hom).mp inferInstance)
  exact Finite.of_injective e02.inv
    ((ModuleCat.mono_iff_injective e02.inv).mp inferInstance)

/-- For a cyclic extension, the degree-two Tate cohomology of field units has cardinality at most
the extension degree, over an integer coefficient ring. -/
theorem tate_two_unitsOfCoeff_card_le_cyclic (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≤ Module.finrank k L := by
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  let e02 : tateCohomology (galUnitsOfCoeff R k L) 0 ≅
      tateCohomology (galUnitsOfCoeff R k L) 2 := by
    simpa using Rep.TateLowDegree.tatePeriodicity_int (galUnitsOfCoeff R k L) g hg 0
  let e0Q := tate_zero_units_iso_normQuotientOfCoeff R (k := k) (L := L)
  calc
    Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) =
        Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 0) :=
      Nat.card_congr e02.symm.toLinearEquiv.toEquiv
    _ = Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) := by
      exact (Nat.card_congr e0Q.toLinearEquiv.toEquiv).trans (by rfl)
    _ ≤ Module.finrank k L :=
      (local_cyclic_norm_index_le_of_localField (k := k) (L := L) p).2

/-- The degree-two Tate cohomology of the restricted subgroup representation on units agrees with
that of the fixed-field Galois representation, over an integer coefficient ring. -/
noncomputable def tateTwo_subgroup_fixedField_isoOfCoeff
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2 ≅
      tateCohomology (galUnitsOfCoeff R (IntermediateField.fixedField H) L) 2 :=
  (TateCohomology.isoGroupCohomology
      (R := R) (G := H) 2).app (Rep.res H.subtype (galUnitsOfCoeff R k L)) ≪≫
    groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
      (LinearEquiv.refl R (Additive Lˣ)) (by intro g; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology
      (R := R) (G := L ≃ₐ[IntermediateField.fixedField H] L) 2).app
        (galUnitsOfCoeff R (IntermediateField.fixedField H) L)).symm

/-- The quotient-action degree-two Tate cohomology is identified with that of the fixed-field
extension, over an integer coefficient ring. -/
noncomputable def tateTwo_quotient_fixedField_isoOfCoeff
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal]
    [Fintype N] [Fintype ((L ≃ₐ[k] L) ⧸ N)] :
    tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2 ≅
      tateCohomology (galUnitsOfCoeff R k (IntermediateField.fixedField N)) 2 :=
  (tateCohomologyFunctor (R := R) (G := (L ≃ₐ[k] L) ⧸ N) 2).mapIso
      (galUnitsOfCoeff_quotientToInvariantsIso_fixedField N) ≪≫
    (TateCohomology.isoGroupCohomology 2).app
      (Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnitsOfCoeff R k (IntermediateField.fixedField N))) ≪≫
    groupCohomology.mapIso (IsGalois.normalAutEquivQuotient N)
      (LinearEquiv.refl R (Additive (IntermediateField.fixedField N)ˣ))
      (by intro g; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R k (IntermediateField.fixedField N))).symm

end CoeffLocalHerbrand

section CoeffPGroup

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

omit [IsIntegerCoeffRing R] in
/-- The cardinality of a finite group annihilates its degree-two Tate cohomology, over any
coefficient ring in the ambient universe. -/
theorem tateH2_card_nsmul_eq_zeroOfCoeff {G : Type u} [Group G] [Fintype G] (A : Rep R G)
    (x : ↥(tateCohomology A 2)) : Fintype.card G • x = 0 := by
  let H : Subgroup G := ⊥
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  letI : Subsingleton H := by infer_instance
  have hzeroOrd : IsZero (groupCohomology (Rep.res H.subtype A) 2) := by
    simpa using isZero_groupCohomology_succ_of_subsingleton
      (Rep.res H.subtype A) 1
  have hzeroTate : IsZero (tateCohomology (Rep.res H.subtype A) 2) :=
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res H.subtype A)).isZero_iff.mpr hzeroOrd
  have hres : tateResH2 A H x = 0 := by
    haveI : Subsingleton ↥(tateCohomology (Rep.res H.subtype A) 2) :=
      ModuleCat.subsingleton_of_isZero hzeroTate
    exact Subsingleton.elim _ _
  have hCorRes := tate_res_comp_coresH2_eq_index A H
  have hmul : tateCoresH2 A H (tateResH2 A H x) = H.index • x := by
    have hx := congrArg (fun f => f.hom x) hCorRes
    simpa [Category.assoc] using hx
  rw [hres, map_zero] at hmul
  simpa [H] using hmul.symm

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Simultaneous finiteness and cardinality bound for the degree-two Tate cohomology of units
when the Galois group is a finite p-group, over an integer coefficient ring. -/
private theorem tate_two_unitsOfCoeff_finite_and_card_le_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (L ≃ₐ[k] L)) :
    Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ∧
      Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≤ Module.finrank k L := by
  classical
  induction hcard : Nat.card (L ≃ₐ[k] L) using Nat.strong_induction_on
      generalizing k L with
  | h n ih =>
      by_cases htriv : Subsingleton (L ≃ₐ[k] L)
      · letI : Subsingleton (L ≃ₐ[k] L) := htriv
        letI : IsCyclic (L ≃ₐ[k] L) := by infer_instance
        exact ⟨tate_two_unitsOfCoeff_finite_cyclic R (k := k) (L := L) q,
          tate_two_unitsOfCoeff_card_le_cyclic R (k := k) (L := L) q⟩
      · letI : Nontrivial (L ≃ₐ[k] L) := not_subsingleton_iff_nontrivial.mp htriv
        obtain ⟨N, _hNcenter, hNnormal, hNcard⟩ :=
          exists_normal_central_subgroup_card_prime hp
        letI : N.Normal := hNnormal
        letI : Fintype N := Fintype.ofFinite N
        letI : Fintype ((L ≃ₐ[k] L) ⧸ N) := Fintype.ofFinite _
        let ePrime : N ≃* Multiplicative (ZMod p) :=
          mulEquivOfPrimeCardEq hNcard (by simp)
        letI : IsCyclic N := (MulEquiv.isCyclic ePrime).mpr inferInstance
        let K := IntermediateField.fixedField N
        letI : ValuativeRel K := fixedFieldValuativeRel N
        letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField N
        have hExt := fixedField_valuativeExtension N
        letI : ValuativeExtension K L := hExt.1
        letI : ValuativeExtension k K := hExt.2
        let algQK : Algebra ℚ_[q] K :=
          Algebra.ofModule smul_mul_assoc mul_smul_comm
        letI : Algebra ℚ_[q] K := algQK
        have coe_algQK (x : ℚ_[q]) :
            ((algebraMap ℚ_[q] K x : K) : L) = algebraMap ℚ_[q] L x := by
          rw [Algebra.algebraMap_eq_smul_one]
          change x • (1 : L) = algebraMap ℚ_[q] L x
          rw [Algebra.smul_def, mul_one]
        let towerQkK : IsScalarTower ℚ_[q] k K :=
          IsScalarTower.of_algebraMap_eq fun x => by
            apply Subtype.ext
            rw [coe_algQK]
            exact IsScalarTower.algebraMap_apply ℚ_[q] k L x
        letI : IsScalarTower ℚ_[q] k K := towerQkK
        letI : IsScalarTower ℚ_[q] K L := IsScalarTower.of_algebraMap_eq fun x => by
          exact (coe_algQK x).symm
        haveI hfdQK : FiniteDimensional ℚ_[q] K := FiniteDimensional.of_injective
          ((IntermediateField.fixedField N).val.toLinearMap.restrictScalars ℚ_[q])
          (IntermediateField.fixedField N).val.injective
        letI hvalQK : ValuativeExtension ℚ_[q] K := by
          let vK := (valuation L).comap
            (IntermediateField.fixedField N).val.toRingHom
          haveI : Valuation.Compatible vK := Valuation.Compatible.ofValuation vK
          constructor
          intro a b
          rw [Valuation.Compatible.vle_iff_le (v := vK),
            Valuation.Compatible.vle_iff_le (v := valuation ℚ_[q])]
          change valuation L ((algebraMap ℚ_[q] K a : K) : L) ≤
              valuation L ((algebraMap ℚ_[q] K b : K) : L) ↔ _
          rw [coe_algQK, coe_algQK]
          rw [← Valuation.Compatible.vle_iff_le (v := valuation L),
            ← Valuation.Compatible.vle_iff_le (v := valuation ℚ_[q])]
          exact ValuativeExtension.vle_iff_vle a b
        letI : IsCyclic (L ≃ₐ[K] L) :=
          (MulEquiv.isCyclic (IntermediateField.subgroupEquivAlgEquiv N)).mp inferInstance
        have hpK : IsPGroup p (K ≃ₐ[k] K) :=
          (hp.to_quotient N).of_equiv (IsGalois.normalAutEquivQuotient N)
        have hindexpos : 0 < N.index := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_pos
        have hquotlt : Nat.card ((L ≃ₐ[k] L) ⧸ N) < n := by
          rw [← Subgroup.index_eq_card, ← hcard, ← N.card_mul_index, hNcard]
          exact lt_mul_of_one_lt_left hindexpos (Fact.out : p.Prime).one_lt
        have hsmall : Nat.card (K ≃ₐ[k] K) < n := by
          calc
            Nat.card (K ≃ₐ[k] K) = Nat.card ((L ≃ₐ[k] L) ⧸ N) :=
              Nat.card_congr (IsGalois.normalAutEquivQuotient N).symm.toEquiv
            _ < n := hquotlt
        have hrec := @ih (Nat.card (K ≃ₐ[k] K)) hsmall k K
          (inferInstance : Field k) (inferInstance : ValuativeRel k)
          (inferInstance : TopologicalSpace k) inferInstance
          K.toField (inferInstance : ValuativeRel K)
          (inferInstance : TopologicalSpace K) inferInstance
          (inferInstance : Algebra k K) (inferInstance : FiniteDimensional k K)
          (inferInstance : IsGalois k K) (inferInstance : ValuativeExtension k K)
          (inferInstance : Algebra ℚ_[q] k) algQK towerQkK hfdQK hvalQK hpK rfl
        have hcycFinite := tate_two_unitsOfCoeff_finite_cyclic R (k := K) (L := L) q
        have hcycBound := tate_two_unitsOfCoeff_card_le_cyclic R (k := K) (L := L) q
        let eQ := tateTwo_quotient_fixedField_isoOfCoeff R (k := k) (L := L) N
        let eN := tateTwo_subgroup_fixedField_isoOfCoeff R (k := k) (L := L) N
        letI : Finite ↥(tateCohomology (galUnitsOfCoeff R k K) 2) := hrec.1
        letI : Finite
            ↥(tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2) :=
          Finite.of_injective eQ.hom
            ((ModuleCat.mono_iff_injective eQ.hom).mp inferInstance)
        letI : Finite ↥(tateCohomology (galUnitsOfCoeff R K L) 2) := hcycFinite
        letI : Finite
            ↥(tateCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 2) :=
          Finite.of_injective eN.hom
            ((ModuleCat.mono_iff_injective eN.hom).mp inferInstance)
        have hexact : Function.Exact
            (tateInfH2 (galUnitsOfCoeff R k L) N).hom.toAddHom
            (tateResH2 (galUnitsOfCoeff R k L) N).hom.toAddHom := by
          change Function.Exact (tateInfH2 (galUnitsOfCoeff R k L) N)
            (tateResH2 (galUnitsOfCoeff R k L) N)
          exact (tateH2InfRes_unitsOfCoeff R (k := k) (L := L) N).2
        have hmiddle := finite_middle_and_natCard_le_mul_of_exact
          (A := ↥(tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2))
          (B := ↥(tateCohomology (galUnitsOfCoeff R k L) 2))
          (C := ↥(tateCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 2))
          (tateInfH2 (galUnitsOfCoeff R k L) N).hom.toAddHom
          (tateResH2 (galUnitsOfCoeff R k L) N).hom.toAddHom
          hexact
        have hcardQ :
            Nat.card ↥(tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2) ≤
              Module.finrank k K := by
          rw [Nat.card_congr eQ.toLinearEquiv.toEquiv]
          exact hrec.2
        have hcardN :
            Nat.card ↥(tateCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 2) ≤
              Module.finrank K L := by
          rw [Nat.card_congr eN.toLinearEquiv.toEquiv]
          exact hcycBound
        refine ⟨hmiddle.1, hmiddle.2.trans ?_⟩
        calc
          Nat.card ↥(tateCohomology ((galUnitsOfCoeff R k L).quotientToInvariants N) 2) *
              Nat.card ↥(tateCohomology (Rep.res N.subtype (galUnitsOfCoeff R k L)) 2) ≤
              Module.finrank k K * Module.finrank K L := Nat.mul_le_mul hcardQ hcardN
          _ = Module.finrank k L := Module.finrank_mul_finrank k K L

/-- The p-group estimate transported to the restriction of field units along a p-subgroup, over
an integer coefficient ring. -/
private theorem tate_two_unitsOfCoeff_restrict_finite_and_card_le_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p H) :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) ∧
      Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) ≤
        Nat.card H := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  let algQK : Algebra ℚ_[q] K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  letI : Algebra ℚ_[q] K := algQK
  have coe_algQK (x : ℚ_[q]) :
      ((algebraMap ℚ_[q] K x : K) : L) = algebraMap ℚ_[q] L x := by
    rw [Algebra.algebraMap_eq_smul_one]
    change x • (1 : L) = algebraMap ℚ_[q] L x
    rw [Algebra.smul_def, mul_one]
  letI : IsScalarTower ℚ_[q] K L := IsScalarTower.of_algebraMap_eq fun x => by
    exact (coe_algQK x).symm
  have hpKL : IsPGroup p (L ≃ₐ[K] L) :=
    hp.of_equiv (IntermediateField.subgroupEquivAlgEquiv H)
  have hKL := tate_two_unitsOfCoeff_finite_and_card_le_pGroup R (k := K) (L := L) q hpKL
  let eH := tateTwo_subgroup_fixedField_isoOfCoeff R (k := k) (L := L) H
  letI : Finite ↥(tateCohomology (galUnitsOfCoeff R K L) 2) := hKL.1
  have hfinite : Finite ↥(tateCohomology (Rep.res H.subtype (galUnitsOfCoeff R k L)) 2) :=
    Finite.of_injective eH.hom
      ((ModuleCat.mono_iff_injective eH.hom).mp inferInstance)
  have hcard : Nat.card H = Module.finrank K L := by
    calc
      Nat.card H = Nat.card (L ≃ₐ[K] L) :=
        Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  refine ⟨hfinite, ?_⟩
  rw [Nat.card_congr eH.toLinearEquiv.toEquiv, hcard]
  exact hKL.2

/-- Simultaneous finiteness and cardinality bound for the degree-two Tate cohomology of field
units for an arbitrary finite p-adic Galois extension, over an integer coefficient ring. -/
private theorem tate_two_unitsOfCoeff_finite_and_card_le
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L] :
    Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ∧
      Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≤ Module.finrank k L := by
  let G := L ≃ₐ[k] L
  let n := Nat.card G
  have hnzero : n ≠ 0 := Nat.card_pos.ne'
  let primes := n.primeFactors
  let P (r : primes) : Sylow r.1 G :=
    letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    Classical.choice inferInstance
  letI fintypeP (r : primes) : Fintype (P r) := Fintype.ofFinite _
  let B (r : primes) :=
    ↥(tateCohomology (Rep.res (P r : Subgroup G).subtype (galUnitsOfCoeff R k L)) 2)
  have hPr (r : primes) :
      Finite (B r) ∧ Nat.card (B r) ≤ Nat.card (P r) := by
    letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    exact tate_two_unitsOfCoeff_restrict_finite_and_card_le_pGroup
      R (k := k) (L := L) q (P r : Subgroup G) (P r).isPGroup'
  letI instFiniteB (r : primes) : Finite (B r) := (hPr r).1
  let Phi : ↥(tateCohomology (galUnitsOfCoeff R k L) 2) → (∀ r : primes, B r) :=
    fun x r => tateResH2 (galUnitsOfCoeff R k L) (P r : Subgroup G) x
  have hPhi : Function.Injective Phi := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    have hnsmul : n • (x - y) = 0 := by
      simpa [n, G] using tateH2_card_nsmul_eq_zeroOfCoeff R (galUnitsOfCoeff R k L) (x - y)
    have hdvdn : addOrderOf (x - y) ∣ n :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul
    have hdne : addOrderOf (x - y) ≠ 1 := by
      intro hd
      exact hne (AddMonoid.addOrderOf_eq_one_iff.mp hd)
    obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd hdne
    have hrn : r ∣ n := hrdvd.trans hdvdn
    let sPrime : primes := ⟨r, hrprime.mem_primeFactors hrn hnzero⟩
    letI : Fact r.Prime := ⟨hrprime⟩
    have hres : tateResH2 (galUnitsOfCoeff R k L) (P sPrime : Subgroup G) (x - y) = 0 := by
      have hs := congrFun hxy sPrime
      change tateResH2 (galUnitsOfCoeff R k L) (P sPrime : Subgroup G) x =
        tateResH2 (galUnitsOfCoeff R k L) (P sPrime : Subgroup G) y at hs
      rw [map_sub, hs, sub_self]
    have hmul : tateCoresH2 (galUnitsOfCoeff R k L) (P sPrime : Subgroup G)
          (tateResH2 (galUnitsOfCoeff R k L) (P sPrime : Subgroup G) (x - y)) =
        (P sPrime : Subgroup G).index • (x - y) := by
      have hz := congrArg (fun f => f.hom (x - y))
        (tate_res_comp_coresH2_eq_index (galUnitsOfCoeff R k L) (P sPrime : Subgroup G))
      simpa [Category.assoc] using hz
    rw [hres, map_zero] at hmul
    have hdvdindex : addOrderOf (x - y) ∣ (P sPrime : Subgroup G).index :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul.symm
    exact (P sPrime).not_dvd_index (hrdvd.trans hdvdindex)
  have hfinite : Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) :=
    Finite.of_injective Phi hPhi
  letI : Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) := hfinite
  have hcardPhi : Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≤
      Nat.card (∀ r : primes, B r) := Nat.card_le_card_of_injective Phi hPhi
  rw [Nat.card_pi] at hcardPhi
  have hprod : (∏ r : primes, Nat.card (B r)) ≤
      ∏ r : primes, Nat.card (P r) := by
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r _ => (hPr r).2
  have hprodP : (∏ r : primes, Nat.card (P r)) = n := by
    calc
      (∏ r : primes, Nat.card (P r)) =
          ∏ r : primes, r.1 ^ n.factorization r.1 := by
        apply Finset.prod_congr rfl
        intro r _
        letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
        exact (P r).card_eq_multiplicity
      _ = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
        Finset.prod_attach n.primeFactors (fun r => r ^ n.factorization r)
      _ = n := (Nat.prod_primeFactors_pow_factorization hnzero).symm
  refine ⟨hfinite, hcardPhi.trans (hprod.trans ?_)⟩
  rw [hprodP]
  change Nat.card (L ≃ₐ[k] L) ≤ Module.finrank k L
  exact (IsGalois.card_aut_eq_finrank k L).le

/-- **The degree-two Tate cohomology of field units is finite for any finite p-adic Galois
extension, over an integer coefficient ring.** -/
theorem tate_two_unitsOfCoeff_finite
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Finite ↥(tateCohomology (galUnitsOfCoeff R k L) 2) :=
  (tate_two_unitsOfCoeff_finite_and_card_le R (k := k) (L := L) p).1

/-- **For any finite p-adic Galois extension, the degree-two Tate cohomology of field units has
cardinality at most the extension degree, over an integer coefficient ring.** -/
theorem tate_two_unitsOfCoeff_card_le
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Nat.card ↥(tateCohomology (galUnitsOfCoeff R k L) 2) ≤ Module.finrank k L :=
  (tate_two_unitsOfCoeff_finite_and_card_le R (k := k) (L := L) p).2

end CoeffPGroup

end

end LocalFieldBasics
