import Otriangle.LFB.Tate.ClassModule

/-!
# Herbrand quotients for finite-group representations

This file develops the finite low-degree part of the Herbrand quotient formalism.  The quotient
is rational-valued, finite coefficient modules have quotient one, exact six-cycles satisfy the
required cardinality identity, and finiteness propagates through short exact sequences.  It also
computes the quotient of the trivial integral representation of a finite cyclic group.

The coefficient-map naturality of the integral periodicity isomorphism is not defined here.
Short-exact multiplicativity is instead obtained from an explicit two-periodic coefficient
complex and its cyclic six-term homology sequence.

Everything below is stated for a group `G : Type u` and a coefficient ring `R : Type u`, so that
the whole development is available in any universe.  The bulk of the theory -- finiteness in low
Tate degrees, the quotient of a finite coefficient module, multiplicativity along short exact
sequences -- is coefficient-agnostic and only needs `[CommRing R]`.  The single genuinely
integral statement is the value of the quotient on the trivial coefficient module, which asks
for `[LocalFieldBasics.IsIntegerRing R]`: over `ℤ` it is the classical `Ĥ⁰(G, ℤ) ≅ ℤ/|G|`.
-/

open CategoryTheory Limits

universe u

namespace Rep

/-- A representation has finite low Tate degrees when its degree-zero and degree-one Tate
cohomology groups are finite. -/
class TateFinite01 {R G : Type u} [CommRing R] [Group G] [Fintype G] (A : Rep R G) : Prop where
  /-- Degree-zero Tate cohomology is finite. -/
  finite_zero : Finite ↥(tateCohomology A 0)
  /-- Degree-one Tate cohomology is finite. -/
  finite_one : Finite ↥(tateCohomology A 1)

/-- The Herbrand quotient `|Ĥ⁰(G,A)| / |Ĥ¹(G,A)|`, valued in `ℚ` to avoid
truncating natural-number division. -/
noncomputable def herbrandQuotient {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) [TateFinite01 A] : ℚ :=
  (Nat.card ↥(tateCohomology A 0) : ℚ) /
    (Nat.card ↥(tateCohomology A 1) : ℚ)

end Rep

namespace TateCohomology

open Rep

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The explicit left homology of a short complex of modules is finite when its middle object is
finite. -/
private theorem finiteModuleCatLeftHomologyData
    {R' : Type*} [Ring R'] (S : ShortComplex (ModuleCat R'))
    [Finite S.X₂] : Finite ↥S.moduleCatLeftHomologyData.H := by
  change Finite (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  letI : Finite (LinearMap.ker S.g.hom) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- Finite coefficient representations have finite Tate cohomology in degrees zero and one. -/
theorem finite01_of_finite (A : Rep R G) [Finite A] : TateFinite01 A := by
  constructor
  · letI : Finite ↥(Rep.TateLowDegree.shortComplexH0 A).moduleCatLeftHomologyData.H :=
      finiteModuleCatLeftHomologyData (Rep.TateLowDegree.shortComplexH0 A)
    exact Finite.of_injective
      (Rep.TateLowDegree.tateH0Iso A).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  · letI : Finite ↥((tateComplex A).X 1) := by
      change Finite ((Fin 1 → G) → A)
      infer_instance
    letI : Finite ↥((tateComplex A).sc' 0 1 2).X₂ := by
      change Finite ((Fin 1 → G) → A)
      infer_instance
    letI : Finite ↥((tateComplex A).sc' 0 1 2).moduleCatLeftHomologyData.H :=
      finiteModuleCatLeftHomologyData ((tateComplex A).sc' 0 1 2)
    let e : tateCohomology A 1 ≅ ((tateComplex A).sc' 0 1 2).homology :=
      ShortComplex.homologyMapIso
        ((tateComplex A).isoSc' 0 1 2 (by simp) (by simp))
    exact Finite.of_injective
      (e.hom ≫ ((tateComplex A).sc' 0 1 2).moduleCatHomologyIso.hom)
      ((ModuleCat.mono_iff_injective _).1 inferInstance)

/-- The range inside the cycle submodule is linearly equivalent to the ordinary range of the
first differential. -/
private noncomputable def rangeToCyclesEquivRange
    {R' : Type*} [Ring R'] (S : ShortComplex (ModuleCat R')) :
    LinearMap.range S.moduleCatToCycles ≃ₗ[R'] LinearMap.range S.f.hom where
  toFun x := ⟨x.1.1, by
    rcases x.2 with ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩⟩
  invFun x := by
    let y := Classical.choose x.2
    have hy := Classical.choose_spec x.2
    refine ⟨⟨x.1, ?_⟩, ⟨y, ?_⟩⟩
    · rw [← hy]
      exact S.moduleCat_zero_apply y
    · apply Subtype.ext
      exact hy
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_add' x y := by ext; rfl
  map_smul' r x := by ext; rfl

/-- The cardinality of the cycles is the product of the cardinalities of the boundaries and the
homology. -/
private theorem card_ker_eq_card_range_mul_card_homology
    {R' : Type*} [Ring R'] (S : ShortComplex (ModuleCat R')) :
    Nat.card (LinearMap.ker S.g.hom) =
      Nat.card (LinearMap.range S.f.hom) * Nat.card ↥S.homology := by
  calc
    Nat.card (LinearMap.ker S.g.hom) =
        Nat.card (LinearMap.range S.moduleCatToCycles) *
          Nat.card ↥S.moduleCatLeftHomologyData.H :=
      Submodule.card_eq_card_quotient_mul_card _
    _ = Nat.card (LinearMap.range S.f.hom) * Nat.card ↥S.homology := by
      congr 1
      · exact Nat.card_congr (rangeToCyclesEquivRange S).toEquiv
      · exact (Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv).symm

/-- The cardinality of a module is the product of the cardinalities of the kernel and range of a
linear map. -/
private theorem card_eq_card_ker_mul_card_range_linear
    {R' A B : Type*} [Ring R'] [AddCommGroup A] [AddCommGroup B]
    [Module R' A] [Module R' B] (f : A →ₗ[R'] B) :
    Nat.card A = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)]
  exact congrArg (Nat.card (LinearMap.ker f) * ·)
    (Nat.card_congr f.quotKerEquivRange.toEquiv)

/-- A finite coefficient module over a finite cyclic group has Herbrand quotient one. -/
theorem herbrandQuotient_eq_one_of_finite [IsCyclic G]
    (A : Rep R G) [Finite A] [TateFinite01 A] :
    herbrandQuotient A = 1 := by
  letI : CommGroup G := IsCyclic.commGroup
  letI : Module R A := A.hV2
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let e₀ : tateCohomology A 0 ≅ (Rep.FiniteCyclicGroup.normHomCompSub A g).homology :=
    Rep.TateLowDegree.tatePeriodicity_int A g hg 0 ≪≫
      Rep.TateLowDegree.tateIsoEven A g hg 2 even_two
  let e₁ : tateCohomology A 1 ≅ (Rep.FiniteCyclicGroup.subCompNormHom A g).homology :=
    Rep.TateLowDegree.tateIsoOdd A g hg 1 odd_one
  let N := A.norm.hom.toLinearMap
  let D := (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap
  have hAₙ := card_eq_card_ker_mul_card_range_linear N
  have hAₑ := card_eq_card_ker_mul_card_range_linear D
  have hEven := card_ker_eq_card_range_mul_card_homology
    (Rep.FiniteCyclicGroup.normHomCompSub A g)
  have hOdd := card_ker_eq_card_range_mul_card_homology
    (Rep.FiniteCyclicGroup.subCompNormHom A g)
  change Nat.card (LinearMap.ker D) =
    Nat.card (LinearMap.range N) *
      Nat.card ↥(Rep.FiniteCyclicGroup.normHomCompSub A g).homology at hEven
  change Nat.card (LinearMap.ker N) =
    Nat.card (LinearMap.range D) *
      Nat.card ↥(Rep.FiniteCyclicGroup.subCompNormHom A g).homology at hOdd
  have hprod :
      (Nat.card (LinearMap.range N) * Nat.card (LinearMap.range D)) *
          Nat.card ↥(Rep.FiniteCyclicGroup.normHomCompSub A g).homology =
        (Nat.card (LinearMap.range N) * Nat.card (LinearMap.range D)) *
          Nat.card ↥(Rep.FiniteCyclicGroup.subCompNormHom A g).homology := by
    calc
      _ = (Nat.card (LinearMap.range N) *
          Nat.card ↥(Rep.FiniteCyclicGroup.normHomCompSub A g).homology) *
          Nat.card (LinearMap.range D) := by ac_rfl
      _ = Nat.card (LinearMap.ker D) * Nat.card (LinearMap.range D) := by
        rw [← hEven]
      _ = Nat.card A := hAₑ.symm
      _ = Nat.card (LinearMap.ker N) * Nat.card (LinearMap.range N) := hAₙ
      _ = (Nat.card (LinearMap.range D) *
          Nat.card ↥(Rep.FiniteCyclicGroup.subCompNormHom A g).homology) *
          Nat.card (LinearMap.range N) := by
        rw [hOdd]
      _ = _ := by ac_rfl
  have hHomology :
      Nat.card ↥(Rep.FiniteCyclicGroup.normHomCompSub A g).homology =
        Nat.card ↥(Rep.FiniteCyclicGroup.subCompNormHom A g).homology := by
    exact Nat.mul_left_cancel (mul_pos Nat.card_pos Nat.card_pos) hprod
  have hCard : Nat.card ↥(tateCohomology A 0) = Nat.card ↥(tateCohomology A 1) := by
    rw [Nat.card_congr e₀.toLinearEquiv.toEquiv,
      Nat.card_congr e₁.toLinearEquiv.toEquiv]
    exact hHomology
  letI : Finite ↥(tateCohomology A 1) := TateFinite01.finite_one
  have hden : (Nat.card ↥(tateCohomology A 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simpa only [herbrandQuotient, hCard] using div_self hden

/-- In an exact pair with finite outer additive modules, the middle additive module is finite. -/
private theorem finite_middle_of_exact
    {R' A B C : Type*} [Ring R']
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R' A] [Module R' B] [Module R' C]
    [Finite A] [Finite C] (f : A →ₗ[R'] B) (g : B →ₗ[R'] C)
    (h : Function.Exact f g) : Finite B := by
  let I := Set.range g
  let s : I → B := fun c ↦ Classical.choose c.2
  have hs (c : I) : g (s c) = c.1 := Classical.choose_spec c.2
  let cover : A × I → B := fun p ↦ f p.1 + s p.2
  apply Finite.of_surjective cover
  intro b
  let c : I := ⟨g b, ⟨b, rfl⟩⟩
  have hk : g (b - s c) = 0 := by
    rw [map_sub, hs]
    change g b - g b = 0
    simp
  have hr : b - s c ∈ Set.range f := (h _).mp hk
  rcases hr with ⟨a, ha⟩
  refine ⟨⟨a, c⟩, ?_⟩
  dsimp only [cover]
  rw [ha]
  abel

/-- Exactness of a short complex of modules with finite outer objects implies finiteness of its
middle object. -/
private theorem finite_middle_of_moduleCat_exact
    {R' : Type*} [Ring R'] (T : ShortComplex (ModuleCat R')) (hT : T.Exact)
    [Finite T.X₁] [Finite T.X₃] : Finite T.X₂ :=
  finite_middle_of_exact T.f.hom T.g.hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT)

/-- Finiteness in Tate degrees zero and one propagates to the middle of a short exact sequence. -/
theorem finite01_middle_of_shortExact (S : ShortComplex (Rep R G))
    (hS : S.ShortExact) [TateFinite01 S.X₁] [TateFinite01 S.X₃] :
    TateFinite01 S.X₂ := by
  constructor
  · let hT :=
      (TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ 0
    refine @finite_middle_of_moduleCat_exact (R' := R) _ _ hT ?_ ?_
    · change Finite ↥(tateCohomology S.X₁ 0)
      exact TateFinite01.finite_zero
    · change Finite ↥(tateCohomology S.X₃ 0)
      exact TateFinite01.finite_zero
  · let hT :=
      (TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ 1
    refine @finite_middle_of_moduleCat_exact (R' := R) _ _ hT ?_ ?_
    · change Finite ↥(tateCohomology S.X₁ 1)
      exact TateFinite01.finite_one
    · change Finite ↥(tateCohomology S.X₃ 1)
      exact TateFinite01.finite_one

/-! ### The trivial coefficient module

The remaining statement of this file is genuinely integral: it computes `Ĥ⁰` of the trivial
coefficient module as `R/|G|R`, which has exactly `|G|` elements precisely because `R` is a copy
of the integers.  The three auxiliary declarations below are the general-coefficient analogues of
`Rep.TateLowDegree.trivialIntCyclesEquiv` and `trivialIntBoundaries_map`. -/

/-- For a trivial coefficient module the degree-zero Tate cocycles are everything, hence a copy
of the coefficient ring: the trivial action makes `d₀₁` vanish. -/
private noncomputable def trivialCyclesEquiv (R G : Type u) [CommRing R] [Group G] [Fintype G]
    (M : Type u) [AddCommGroup M] [Module R M] (eM : M ≃ₗ[R] R) :
    LinearMap.ker (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (Rep.trivial R G M)).g) ≃ₗ[R] R := by
  have hker : LinearMap.ker (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexH0 (Rep.trivial R G M)).g) = ⊤ := by
    rw [show (Rep.TateLowDegree.shortComplexH0 (Rep.trivial R G M)).g = 0 from
      groupCohomology.d₀₁_eq_zero _]
    exact LinearMap.ker_zero
  exact ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv).trans eM

/-- Under `trivialCyclesEquiv` the degree-zero Tate coboundaries of a trivial coefficient module
are exactly the multiples of the group order. -/
private theorem trivialBoundaries_map (R G : Type u) [CommRing R] [Group G] [Fintype G]
    (M : Type u) [AddCommGroup M] [Module R M] (eM : M ≃ₗ[R] R) :
    Submodule.map (trivialCyclesEquiv R G M eM).toLinearMap
        (LinearMap.range (Rep.TateLowDegree.shortComplexH0
          (Rep.trivial R G M)).moduleCatToCycles) =
      Ideal.span ({(Fintype.card G : R)} : Set R) := by
  ext z
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    rw [← hy, Ideal.mem_span_singleton]
    refine ⟨eM y, ?_⟩
    simp [trivialCyclesEquiv, ShortComplex.moduleCatToCycles, Rep.norm,
      Representation.norm, nsmul_eq_mul]
  · rw [Ideal.mem_span_singleton]
    rintro ⟨a, rfl⟩
    refine ⟨(Rep.TateLowDegree.shortComplexH0 (Rep.trivial R G M)).moduleCatToCycles (eM.symm a),
      ⟨eM.symm a, rfl⟩, ?_⟩
    simp [trivialCyclesEquiv, ShortComplex.moduleCatToCycles, Rep.norm,
      Representation.norm, nsmul_eq_mul, mul_comm]

/-- **`|Ĥ⁰(G, M)| = |G|` for a trivial coefficient module over an integer coefficient ring.**

The cocycles are all of `R`, the coboundaries are `|G|R`, and the chosen isomorphism `R ≃+* ℤ`
identifies the quotient with `ZMod |G|`. -/
private theorem card_tateH0_trivial [LocalFieldBasics.IsIntegerRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (eM : M ≃ₗ[R] R) :
    Nat.card ↥(tateCohomology (Rep.trivial R G M) 0) = Fintype.card G := by
  have e₂ : ↥(Rep.TateLowDegree.shortComplexH0
        (Rep.trivial R G M)).moduleCatLeftHomologyData.H ≃ₗ[R]
      R ⧸ Ideal.span ({(Fintype.card G : R)} : Set R) :=
    Submodule.Quotient.equiv _ _ (trivialCyclesEquiv R G M eM) (trivialBoundaries_map R G M eM)
  have e₃ : (R ⧸ Ideal.span ({(Fintype.card G : R)} : Set R)) ≃+*
      (ℤ ⧸ Ideal.span ({(Fintype.card G : ℤ)} : Set ℤ)) :=
    Ideal.quotientEquiv _ _ (LocalFieldBasics.intRingEquiv R) (by
      rw [Ideal.map_span, Set.image_singleton]
      simp)
  rw [Nat.card_congr (Rep.TateLowDegree.tateH0Iso (Rep.trivial R G M)).toLinearEquiv.toEquiv,
    Nat.card_congr e₂.toEquiv, Nat.card_congr e₃.toEquiv,
    Nat.card_congr (Int.quotientSpanNatEquivZMod (Fintype.card G)).toEquiv,
    Nat.card_zmod]

/-- **The Herbrand quotient of a trivial coefficient module over an integer coefficient ring is
the order of the group.**

`M` is any module carrying a linear equivalence with the coefficient ring, i.e. any copy of the
integers with trivial action.  The norm is multiplication by `|G|`, which is injective, so `Ĥ¹`
vanishes, while `Ĥ⁰` is `R/|G|R`. -/
theorem herbrandQuotient_trivial_eq_card [LocalFieldBasics.IsIntegerRing R] [IsCyclic G]
    (M : Type u) [AddCommGroup M] [Module R M] (eM : M ≃ₗ[R] R)
    [TateFinite01 (Rep.trivial R G M)] :
    herbrandQuotient (Rep.trivial R G M) = (Fintype.card G : ℚ) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A := Rep.trivial R G M
  have hnorm : Function.Injective A.norm.hom := by
    intro x y hxy
    have hxy' : (Fintype.card G : R) * eM x =
        (Fintype.card G : R) * eM y := by
      simpa [A, Rep.norm, Representation.norm, nsmul_eq_mul, mul_comm] using congrArg eM hxy
    have hφ := congrArg (LocalFieldBasics.intRingEquiv R) hxy'
    rw [map_mul, map_mul, map_natCast] at hφ
    exact eM.injective ((LocalFieldBasics.intRingEquiv R).injective
      (mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne') hφ))
  let T := Rep.FiniteCyclicGroup.subCompNormHom A g
  have hT : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx0 : x = 0 := hnorm (by simpa [T] using hx)
    refine ⟨0, ?_⟩
    simp [T, hx0]
  have hzeroHomology : IsZero T.homology := T.exact_iff_isZero_homology.mp hT
  have hzeroOne : IsZero (tateCohomology A 1) :=
    hzeroHomology.of_iso (Rep.TateLowDegree.tateIsoOdd A g hg 1 odd_one)
  have hcard₀ : Nat.card ↥(tateCohomology A 0) = Fintype.card G :=
    card_tateH0_trivial M eM
  haveI : Subsingleton ↥(tateCohomology A 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  simp [herbrandQuotient, A, hcard₀]

/-- The Herbrand quotient of the trivial integral representation of a finite cyclic group is the
order of the group. -/
theorem herbrandQuotient_trivialInt_eq_card [LocalFieldBasics.IsIntegerRing R] [IsCyclic G]
    [TateFinite01 (Rep.trivial R G (ULift.{u} R))] :
    herbrandQuotient (Rep.trivial R G (ULift.{u} R)) =
      (Fintype.card G : ℚ) :=
  herbrandQuotient_trivial_eq_card (ULift.{u} R) ULift.moduleEquiv

end TateCohomology

namespace Nat

/-- The cardinality of an additive group is the product of the cardinalities of the kernel and
range of an additive homomorphism. -/
private theorem card_eq_card_ker_mul_card_range
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Nat.card A = Nat.card (LinearMap.ker f.toIntLinearMap) *
      Nat.card (LinearMap.range f.toIntLinearMap) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f.toIntLinearMap)]
  exact congrArg (Nat.card (LinearMap.ker f.toIntLinearMap) * ·)
    (Nat.card_congr f.toIntLinearMap.quotKerEquivRange.toEquiv)

/-- Exactness identifies the cardinality of the next kernel with that of the preceding range. -/
private theorem card_ker_eq_card_range_of_exact
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) :
    Nat.card (LinearMap.ker g.toIntLinearMap) =
      Nat.card (LinearMap.range f.toIntLinearMap) := by
  have heq : LinearMap.ker g.toIntLinearMap = LinearMap.range f.toIntLinearMap := by
    ext x
    change g x = 0 ↔ ∃ y, f y = x
    simpa only [Set.mem_range] using (h x)
  exact Nat.card_congr (LinearEquiv.ofEq _ _ heq).toEquiv

/-- For six finite additive groups in a cyclic exact sequence, the alternating products of their
cardinalities agree. -/
theorem card_exact_cycle_six
    {A₀ A₁ A₂ A₃ A₄ A₅ : Type*}
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [Finite A₀] [Finite A₁] [Finite A₂] [Finite A₃] [Finite A₄] [Finite A₅]
    (f₀₁ : A₀ →+ A₁) (f₁₂ : A₁ →+ A₂) (f₂₃ : A₂ →+ A₃)
    (f₃₄ : A₃ →+ A₄) (f₄₅ : A₄ →+ A₅) (f₅₀ : A₅ →+ A₀)
    (h₀ : Function.Exact f₅₀ f₀₁) (h₁ : Function.Exact f₀₁ f₁₂)
    (h₂ : Function.Exact f₁₂ f₂₃) (h₃ : Function.Exact f₂₃ f₃₄)
    (h₄ : Function.Exact f₃₄ f₄₅) (h₅ : Function.Exact f₄₅ f₅₀) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ =
      Nat.card A₁ * Nat.card A₃ * Nat.card A₅ := by
  rw [card_eq_card_ker_mul_card_range f₀₁,
    card_eq_card_ker_mul_card_range f₁₂,
    card_eq_card_ker_mul_card_range f₂₃,
    card_eq_card_ker_mul_card_range f₃₄,
    card_eq_card_ker_mul_card_range f₄₅,
    card_eq_card_ker_mul_card_range f₅₀,
    card_ker_eq_card_range_of_exact f₅₀ f₀₁ h₀,
    card_ker_eq_card_range_of_exact f₀₁ f₁₂ h₁,
    card_ker_eq_card_range_of_exact f₁₂ f₂₃ h₂,
    card_ker_eq_card_range_of_exact f₂₃ f₃₄ h₃,
    card_ker_eq_card_range_of_exact f₃₄ f₄₅ h₄,
    card_ker_eq_card_range_of_exact f₄₅ f₅₀ h₅]
  ac_rfl

end Nat

namespace Rep.TateLowDegree

section CyclicSixTerm

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

local instance (A : Rep R G) : Module R A := A.hV2

/-- The two-cycle shape used to package the norm and generator-minus-identity maps. -/
private def twoShape : ComplexShape Bool where
  Rel i j := j = !i
  next_eq := fun h h' ↦ h.trans h'.symm
  prev_eq := fun {i i' j} h h' ↦ by
    cases i <;> cases i' <;> simp_all

/-- The relation of the two-cycle shape is decidable. -/
private instance twoShapeDecidable (i j : Bool) : Decidable (twoShape.Rel i j) := by
  dsimp [twoShape]
  infer_instance

/-- The two-periodic coefficient complex with alternating norm and
generator-minus-identity differentials. -/
private noncomputable def cyclicTateComplex (A : Rep R G) (g : G) :
    HomologicalComplex (ModuleCat R) twoShape :=
  letI : Module R A := A.hV2
  { X := fun _ ↦ ModuleCat.of R A
    d := fun i j ↦ if _ : twoShape.Rel i j then
      if i = false then (Rep.norm A).toModuleCatHom
        else (Rep.applyAsHom A g - 𝟙 A).toModuleCatHom
      else 0
    shape := fun i j hij ↦ by rw [dif_neg hij]
    d_comp_d' := fun i j k hij hjk ↦ by
      have hND := (Rep.FiniteCyclicGroup.normHomCompSub A g).zero
      have hDN := (Rep.FiniteCyclicGroup.subCompNormHom A g).zero
      cases i <;> cases j <;> cases k <;> simp_all [twoShape] }

/-- Coefficient morphisms act degreewise on the two-periodic coefficient complex. -/
private noncomputable def cyclicTateFunctor (g : G) :
    CategoryTheory.Functor (Rep R G) (HomologicalComplex (ModuleCat R) twoShape) where
  obj A := cyclicTateComplex A g
  map {A B} f :=
    { f := fun _ ↦ f.toModuleCatHom
      comm' := by
        intro i j hij
        have hnorm : f.toModuleCatHom ≫ (Rep.norm B).toModuleCatHom =
            (Rep.norm A).toModuleCatHom ≫ f.toModuleCatHom := by
          calc
            _ = (f ≫ Rep.norm B).toModuleCatHom := rfl
            _ = (Rep.norm A ≫ f).toModuleCatHom := by rw [Rep.norm_comm]
            _ = _ := rfl
        have hsub : f.toModuleCatHom ≫
              (Rep.applyAsHom B g - 𝟙 B).toModuleCatHom =
            (Rep.applyAsHom A g - 𝟙 A).toModuleCatHom ≫ f.toModuleCatHom := by
          have hsubRep : f ≫ (Rep.applyAsHom B g - 𝟙 B) =
              (Rep.applyAsHom A g - 𝟙 A) ≫ f := by
            simp [Rep.applyAsHom_comm]
          calc
            _ = (f ≫ (Rep.applyAsHom B g - 𝟙 B)).toModuleCatHom := rfl
            _ = ((Rep.applyAsHom A g - 𝟙 A) ≫ f).toModuleCatHom := by rw [hsubRep]
            _ = _ := rfl
        cases i <;> cases j <;> simp_all [twoShape, cyclicTateComplex] }
  map_id _ := by ext i x; rfl
  map_comp _ _ := by ext i x; rfl

/-- The two-periodic coefficient functor preserves zero morphisms. -/
private instance cyclicTateFunctorPreservesZero (g : G) :
    (cyclicTateFunctor (R := R) g).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext i
    rfl

/-- A short exact coefficient sequence remains short exact after applying the two-periodic
coefficient functor. -/
private theorem cyclicTateFunctor_shortExact (S : ShortComplex (Rep R G))
    (hS : S.ShortExact) (g : G) : (S.map (cyclicTateFunctor g)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  change (S.map (forget₂ (Rep R G) (ModuleCat R))).ShortExact
  exact hS.map_of_exact (forget₂ (Rep R G) (ModuleCat R))

/-- Homology in the `true` position of the two-cycle is the standard degree-zero cyclic
cohomology quotient. -/
private noncomputable def cyclicH0Iso (A : Rep R G) (g : G) :
    (cyclicTateComplex A g).homology true ≅
      (Rep.FiniteCyclicGroup.normHomCompSub A g).homology :=
  ShortComplex.homologyMapIso
    ((cyclicTateComplex A g).isoSc' false true false
        (twoShape.prev_eq' (by simp [twoShape]))
        (twoShape.next_eq' (by simp [twoShape])) ≪≫
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [cyclicTateComplex, twoShape])
        (by simp [cyclicTateComplex, twoShape]))

/-- Homology in the `false` position of the two-cycle is the standard degree-one cyclic
cohomology quotient. -/
private noncomputable def cyclicH1Iso (A : Rep R G) (g : G) :
    (cyclicTateComplex A g).homology false ≅
      (Rep.FiniteCyclicGroup.subCompNormHom A g).homology :=
  ShortComplex.homologyMapIso
    ((cyclicTateComplex A g).isoSc' true false true
        (twoShape.prev_eq' (by simp [twoShape]))
        (twoShape.next_eq' (by simp [twoShape])) ≪≫
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [cyclicTateComplex, twoShape])
        (by simp [cyclicTateComplex, twoShape]))

/-- Tate degree zero is objectwise isomorphic to the `true` homology of the two-cycle. -/
private noncomputable def tateZeroCyclicIso (A : Rep R G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    tateCohomology A 0 ≅ (cyclicTateComplex A g).homology true :=
  tatePeriodicity_int A g hg 0 ≪≫ tateIsoEven A g hg 2 even_two ≪≫
    (cyclicH0Iso A g).symm

/-- Tate degree one is objectwise isomorphic to the `false` homology of the two-cycle. -/
private noncomputable def tateOneCyclicIso (A : Rep R G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    tateCohomology A 1 ≅ (cyclicTateComplex A g).homology false :=
  tateIsoOdd A g hg 1 odd_one ≪≫ (cyclicH1Iso A g).symm

end CyclicSixTerm

end Rep.TateLowDegree

namespace TateCohomology

open Rep Rep.TateLowDegree

section CyclicSixTerm

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

local instance (A : Rep R G) : Module R A := A.hV2

/-- Finiteness of Tate degree zero transfers to the `true` homology of the two-cycle. -/
private theorem finiteCyclicZero (A : Rep R G) [TateFinite01 A]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    Finite ↑((cyclicTateComplex A g).homology true) := by
  letI : Finite ↑(tateCohomology A 0) := TateFinite01.finite_zero
  exact Finite.of_injective (tateZeroCyclicIso A g hg).symm.toLinearEquiv
    (tateZeroCyclicIso A g hg).symm.toLinearEquiv.injective

/-- Finiteness of Tate degree one transfers to the `false` homology of the two-cycle. -/
private theorem finiteCyclicOne (A : Rep R G) [TateFinite01 A]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    Finite ↑((cyclicTateComplex A g).homology false) := by
  letI : Finite ↑(tateCohomology A 1) := TateFinite01.finite_one
  exact Finite.of_injective (tateOneCyclicIso A g hg).symm.toLinearEquiv
    (tateOneCyclicIso A g hg).symm.toLinearEquiv.injective

end CyclicSixTerm

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The Herbrand quotient is multiplicative on short exact sequences of finite low-degree Tate
cohomology modules for a finite cyclic group. -/
theorem herbrandQuotient_mul_shortExact [IsCyclic G]
    (S : ShortComplex (Rep R G)) (hS : S.ShortExact)
    [TateFinite01 S.X₁] [TateFinite01 S.X₂] [TateFinite01 S.X₃] :
    herbrandQuotient S.X₂ = herbrandQuotient S.X₁ * herbrandQuotient S.X₃ := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let T := S.map (cyclicTateFunctor g)
  have hT : T.ShortExact := cyclicTateFunctor_shortExact S hS g
  let f₀ := HomologicalComplex.homologyMap T.f true
  let g₀ := HomologicalComplex.homologyMap T.g true
  let δ₀ := hT.δ true false (by simp [twoShape])
  let f₁ := HomologicalComplex.homologyMap T.f false
  let g₁ := HomologicalComplex.homologyMap T.g false
  let δ₁ := hT.δ false true (by simp [twoShape])
  have h₀ : Function.Exact δ₁.hom.toAddHom f₀.hom.toAddHom := by
    simpa [f₀, δ₁] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₁ false true (by simp [twoShape])))
  have h₁ : Function.Exact f₀.hom.toAddHom g₀.hom.toAddHom := by
    simpa [f₀, g₀] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₂ true))
  have h₂ : Function.Exact g₀.hom.toAddHom δ₀.hom.toAddHom := by
    simpa [g₀, δ₀] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₃ true false (by simp [twoShape])))
  have h₃ : Function.Exact δ₀.hom.toAddHom f₁.hom.toAddHom := by
    simpa [δ₀, f₁] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₁ true false (by simp [twoShape])))
  have h₄ : Function.Exact f₁.hom.toAddHom g₁.hom.toAddHom := by
    simpa [f₁, g₁] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₂ false))
  have h₅ : Function.Exact g₁.hom.toAddHom δ₁.hom.toAddHom := by
    simpa [g₁, δ₁] using
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hT.homology_exact₃ false true (by simp [twoShape])))
  letI : Finite ↑(T.X₁.homology true) := finiteCyclicZero S.X₁ g hg
  letI : Finite ↑(T.X₂.homology true) := finiteCyclicZero S.X₂ g hg
  letI : Finite ↑(T.X₃.homology true) := finiteCyclicZero S.X₃ g hg
  letI : Finite ↑(T.X₁.homology false) := finiteCyclicOne S.X₁ g hg
  letI : Finite ↑(T.X₂.homology false) := finiteCyclicOne S.X₂ g hg
  letI : Finite ↑(T.X₃.homology false) := finiteCyclicOne S.X₃ g hg
  have hcard := Nat.card_exact_cycle_six
    (A₀ := ↑(T.X₁.homology true)) (A₁ := ↑(T.X₂.homology true))
    (A₂ := ↑(T.X₃.homology true)) (A₃ := ↑(T.X₁.homology false))
    (A₄ := ↑(T.X₂.homology false)) (A₅ := ↑(T.X₃.homology false))
    f₀.hom.toAddHom g₀.hom.toAddHom δ₀.hom.toAddHom f₁.hom.toAddHom
    g₁.hom.toAddHom δ₁.hom.toAddHom h₀ h₁ h₂ h₃ h₄ h₅
  change Nat.card ↑((cyclicTateComplex S.X₁ g).homology true) *
      Nat.card ↑((cyclicTateComplex S.X₃ g).homology true) *
      Nat.card ↑((cyclicTateComplex S.X₂ g).homology false) =
    Nat.card ↑((cyclicTateComplex S.X₂ g).homology true) *
      Nat.card ↑((cyclicTateComplex S.X₁ g).homology false) *
      Nat.card ↑((cyclicTateComplex S.X₃ g).homology false) at hcard
  rw [← Nat.card_congr (tateZeroCyclicIso S.X₁ g hg).toLinearEquiv.toEquiv,
    ← Nat.card_congr (tateZeroCyclicIso S.X₃ g hg).toLinearEquiv.toEquiv,
    ← Nat.card_congr (tateOneCyclicIso S.X₂ g hg).toLinearEquiv.toEquiv,
    ← Nat.card_congr (tateZeroCyclicIso S.X₂ g hg).toLinearEquiv.toEquiv,
    ← Nat.card_congr (tateOneCyclicIso S.X₁ g hg).toLinearEquiv.toEquiv,
    ← Nat.card_congr (tateOneCyclicIso S.X₃ g hg).toLinearEquiv.toEquiv] at hcard
  have hcard' :
      Nat.card ↑(tateCohomology S.X₂ 0) * Nat.card ↑(tateCohomology S.X₁ 1) *
          Nat.card ↑(tateCohomology S.X₃ 1) =
        Nat.card ↑(tateCohomology S.X₂ 1) * Nat.card ↑(tateCohomology S.X₁ 0) *
          Nat.card ↑(tateCohomology S.X₃ 0) := by
    calc
      _ = Nat.card ↑(tateCohomology S.X₁ 0) *
          Nat.card ↑(tateCohomology S.X₃ 0) *
            Nat.card ↑(tateCohomology S.X₂ 1) := hcard.symm
      _ = _ := by ac_rfl
  letI : Finite ↑(tateCohomology S.X₁ 1) := TateFinite01.finite_one
  letI : Finite ↑(tateCohomology S.X₂ 1) := TateFinite01.finite_one
  letI : Finite ↑(tateCohomology S.X₃ 1) := TateFinite01.finite_one
  have hden₁ : (Nat.card ↑(tateCohomology S.X₁ 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hden₂ : (Nat.card ↑(tateCohomology S.X₂ 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hden₃ : (Nat.card ↑(tateCohomology S.X₃ 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [herbrandQuotient]
  field_simp [hden₁, hden₂, hden₃]
  exact_mod_cast hcard'

end TateCohomology
