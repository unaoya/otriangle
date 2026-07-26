import Otriangle.LFB.Tate.TateLowDegree
import Otriangle.LFB.Tate.ClassModule

/-!
# The finite integral Bockstein

This file constructs the short exact sequence of trivial representations
`0 \to ℤ \xrightarrow{n} ℤ \to ZMod n \to 0` and its degree-one-to-degree-two
connecting class.  For finite groups, the integral degree-one group vanishes, so the connecting
map is injective and preserves the additive order of every class.

The construction is independent of local-field input.  Its main consumer is the explicit
Frobenius-normalized unramified fundamental class.

Mathlib's `Rep` and `groupCohomology` keep the coefficient ring and the acting group in one
universe, so a group `G : Type u` cannot use `ℤ` and `ZMod n` literally as coefficients.  The
whole file is therefore phrased over an *integer coefficient ring* `R` (`IsIntegerRing`, from
`Tate.ClassModule`) together with a *`ZMod n` coefficient group* `S`, a module over `R` carrying
a chosen additive isomorphism with `ZMod n` (the class `IsZModGroup` introduced below).  The two
intended pairs are `(ℤ, ZMod n)` at `u = 0` — which recovers every former statement verbatim —
and `(ULift.{u} ℤ, ULift.{u} (ZMod n))` for a group in an arbitrary universe.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

universe u v

section ZModCoefficientGroup

/-- An additive group equipped with a chosen additive isomorphism with `ZMod n`.

Mathlib's `Rep` is single-universe: coefficients of a representation of `G : Type u` must live in
`Type u`, so `ZMod n : Type 0` is unusable as such for `u > 0`.  This class records exactly the
data making a group in `Type u` "the integers modulo `n`".  The two intended instances are
`ZMod n` itself (for `u = 0`) and `ULift.{u} (ZMod n)`. -/
class IsZModGroup (n : ℕ) (S : Type u) [AddCommGroup S] where
  /-- The chosen additive isomorphism with `ZMod n`. -/
  toZModAddEquiv : S ≃+ ZMod n

instance instIsZModGroupZMod (n : ℕ) : IsZModGroup n (ZMod n) := ⟨AddEquiv.refl _⟩

instance instIsZModGroupULift (n : ℕ) : IsZModGroup.{u} n (ULift.{u} (ZMod n)) :=
  ⟨AddEquiv.ulift⟩

/-- The chosen additive isomorphism of a `ZMod n` coefficient group with `ZMod n`. -/
abbrev zmodAddEquiv (n : ℕ) (S : Type u) [AddCommGroup S] [IsZModGroup n S] : S ≃+ ZMod n :=
  IsZModGroup.toZModAddEquiv

@[simp]
theorem zmodAddEquiv_zmod (n : ℕ) : zmodAddEquiv n (ZMod n) = AddEquiv.refl (ZMod n) := rfl

end ZModCoefficientGroup

section IntegerLinear

variable {R : Type u} [CommRing R] [IsIntegerRing R]

/-- Over an integer coefficient ring the scalar action is the integral one, so every additive
map between modules is automatically linear. -/
def intRingLinearMap {M : Type v} {N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →+ N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro r x
    simp only [RingHom.id_apply]
    rw [smul_eq_intRingEquiv_zsmul (R := R) r x,
      smul_eq_intRingEquiv_zsmul (R := R) r (f x), map_zsmul]

@[simp]
theorem intRingLinearMap_apply {M : Type v} {N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →+ N) (x : M) :
    intRingLinearMap (R := R) f x = f x := rfl

/-- Over an integer coefficient ring `ℤ` itself is an integer coefficient ring, so the integral
linearisation of an additive map agrees with the general one. -/
theorem intRingLinearMap_int {M : Type v} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) : intRingLinearMap (R := ℤ) f = f.toIntLinearMap := rfl

end IntegerLinear

section FiniteBockstein

variable {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n : ℕ) [NeZero n]
  {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]

/-- Multiplication by `n` on the trivial integral representation.

Proved by combining:
- the scalar action on morphisms in `Rep`;
- the identity morphism of the trivial integral representation. -/
noncomputable def finiteBocksteinMul :
    Rep.trivial R G R ⟶ Rep.trivial R G R :=
  n • 𝟙 _

omit [IsIntegerRing R] [NeZero n] in
@[simp]
theorem finiteBocksteinMul_hom_apply (x : R) :
    (finiteBocksteinMul (R := R) G n).hom x = n • x := rfl

/-- Reduction modulo `n`, from an integer coefficient ring to a `ZMod n` coefficient group. -/
def zmodReduceAddHom : R →+ S :=
  AddMonoidHom.mk' (fun r => (zmodAddEquiv n S).symm ((intRingEquiv R r : ℤ) : ZMod n)) (by
    intro a b
    simp)

omit [NeZero n] [Module R S] in
@[simp]
theorem zmodReduceAddHom_apply (r : R) :
    zmodReduceAddHom (R := R) (S := S) n r
      = (zmodAddEquiv n S).symm ((intRingEquiv R r : ℤ) : ZMod n) := rfl

/-- Reduction modulo `n` as a morphism of trivial representations.

Proved by combining:
- the reduction additive map, linearised over the integer coefficient ring;
- triviality of the source and target group actions. -/
noncomputable def finiteBocksteinMod :
    Rep.trivial R G R ⟶ Rep.trivial R G S := by
  refine Rep.ofHom ⟨intRingLinearMap (R := R) (zmodReduceAddHom (R := R) (S := S) n), ?_⟩
  intro g
  rfl

omit [NeZero n] in
@[simp]
theorem finiteBocksteinMod_hom_apply (x : R) :
    (finiteBocksteinMod (R := R) (S := S) G n).hom x
      = (zmodAddEquiv n S).symm ((intRingEquiv R x : ℤ) : ZMod n) := rfl

omit [NeZero n] [Module R S] in
/-- Reduction annihilates multiples of `n`. -/
private theorem zmodReduceAddHom_nsmul (z : R) :
    zmodReduceAddHom (R := R) (S := S) n (n • z) = 0 := by
  rw [zmodReduceAddHom_apply, map_nsmul, nsmul_eq_mul]
  have : (((n : ℤ) * intRingEquiv R z : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  rw [this, map_zero]

/-- The short complex `ℤ --n--> ℤ --> ZMod n` in trivial `G`-representations.

Proved by combining:
- `finiteBocksteinMul` and `finiteBocksteinMod`;
- the characteristic-`n` identity in `ZMod n`. -/
noncomputable def finiteBocksteinShortComplex : ShortComplex (Rep R G) :=
  ShortComplex.mk (finiteBocksteinMul (R := R) G n)
    (finiteBocksteinMod (R := R) (S := S) G n) (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro z
      change zmodReduceAddHom (R := R) (S := S) n (n • z) = 0
      exact zmodReduceAddHom_nsmul (R := R) (S := S) n z)

/-- The finite Bockstein short complex is short exact.

Proved by combining:
- injectivity of multiplication by the nonzero integer `n`;
- surjectivity of reduction `ℤ → ZMod n`;
- the divisibility criterion `ZMod.intCast_zmod_eq_zero_iff_dvd`. -/
theorem finiteBocksteinShortExact :
    (finiteBocksteinShortComplex (R := R) (S := S) G n).ShortExact := by
  have hn : ((n : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let f := finiteBocksteinMul (R := R) G n
  let g := finiteBocksteinMod (R := R) (S := S) G n
  have hf : Function.Injective f.hom := by
    intro x y hxy
    have hxy' : (n : ℕ) • x = (n : ℕ) • y := hxy
    have hcast : ((n : ℕ) : ℤ) * intRingEquiv R x = ((n : ℕ) : ℤ) * intRingEquiv R y := by
      have := congrArg (fun r : R => intRingEquiv R r) hxy'
      simpa [map_nsmul, nsmul_eq_mul] using this
    exact (intRingEquiv R).injective (mul_left_cancel₀ hn hcast)
  have hg : Function.Surjective g.hom := by
    intro s
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (zmodAddEquiv n S s)
    refine ⟨(intRingEquiv R).symm z, ?_⟩
    change (zmodAddEquiv n S).symm ((intRingEquiv R ((intRingEquiv R).symm z) : ℤ) : ZMod n) = s
    rw [RingEquiv.apply_symm_apply, hz, AddEquiv.symm_apply_apply]
  letI : Mono f := (Rep.mono_iff_injective f).2 hf
  letI : Epi g := (Rep.epi_iff_surjective g).2 hg
  change (ShortComplex.mk f g _).ShortExact
  refine
    { exact := rep_shortComplex_exact (ShortComplex.mk f g _) ?_
      mono_f := inferInstance
      epi_g := inferInstance }
  intro z hz
  have hz' : ((intRingEquiv R z : ℤ) : ZMod n) = 0 := by
    have hz₀ : (zmodAddEquiv n S).symm ((intRingEquiv R z : ℤ) : ZMod n) = 0 := hz
    have := congrArg (fun s : S => zmodAddEquiv n S s) hz₀
    simpa using this
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz'
  refine ⟨(intRingEquiv R).symm a, ?_⟩
  change (n : ℕ) • ((intRingEquiv R).symm a) = z
  apply (intRingEquiv R).injective
  rw [map_nsmul, RingEquiv.apply_symm_apply, nsmul_eq_mul]
  exact ha.symm

/-- The integral degree-two Bockstein of a `ZMod n`-valued one-cocycle.

Proved by combining:
- `finiteBocksteinShortExact`;
- the degree-one quotient map `groupCohomology.H1π`;
- the connecting morphism in the group-cohomology long exact sequence. -/
noncomputable def finiteBocksteinClass
    (c : groupCohomology.cocycles₁ (Rep.trivial R G S)) :
    ↥(groupCohomology.H2 (Rep.trivial R G R)) :=
  groupCohomology.δ (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl
    (groupCohomology.H1π _ c)

/-- A lifted one-cochain identifies the finite Bockstein with its explicit degree-two cocycle.

The hypothesis `hy` lifts the given `ZMod n` cocycle to an integral one-cochain.  The hypothesis
`hx` divides its coboundary by multiplication by `n`; exactness then makes `x` a two-cocycle.

Proved by combining:
- the explicit connecting-map formula `groupCohomology.δ₁_apply`;
- `finiteBocksteinShortExact`;
- `groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂`. -/
theorem finiteBocksteinClass_eq_H2π_of_lift
    (c : groupCohomology.cocycles₁ (Rep.trivial R G S))
    (y : G → R) (hy : (finiteBocksteinMod (R := R) (S := S) G n).hom ∘ y = c)
    (x : G × G → R)
    (hx : (finiteBocksteinMul (R := R) G n).hom ∘ x =
      groupCohomology.d₁₂ (Rep.trivial R G R) y) :
    finiteBocksteinClass (R := R) (S := S) G n c =
      groupCohomology.H2π (Rep.trivial R G R)
        ⟨x, groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂
          (finiteBocksteinShortExact (R := R) (S := S) G n) hx⟩ := by
  exact groupCohomology.δ₁_apply
    (finiteBocksteinShortExact (R := R) (S := S) G n) c y hy x hx

end FiniteBockstein

/-- A homomorphism to `ZMod n` which takes some element to `1` has additive order `n`.

Proved by combining:
- evaluation of an equality of homomorphisms at the chosen element;
- `addOrderOf_dvd_iff_nsmul_eq_zero`;
- `ZMod.addOrderOf_one`. -/
theorem addOrderOf_addHom_toZMod_of_apply_eq_one
    {G : Type u} [Group G] {n : ℕ}
    (f : Additive G →+ ZMod n) (g : Additive G) (hg : f g = 1) :
    addOrderOf f = n := by
  calc
    addOrderOf f = addOrderOf (1 : ZMod n) := by
      apply (addOrderOf_eq_addOrderOf_iff).2
      intro m
      constructor
      · intro hm
        have happ := congrArg (fun q : Additive G →+ ZMod n => q g) hm
        simpa [hg] using happ
      · intro hm
        have hordDvd : addOrderOf (1 : ZMod n) ∣ m :=
          (addOrderOf_dvd_iff_nsmul_eq_zero).2 hm
        have hdvd : n ∣ m := by
          simpa only [ZMod.addOrderOf_one] using hordDvd
        obtain ⟨d, rfl⟩ := hdvd
        apply AddMonoidHom.ext
        intro x
        rw [AddMonoidHom.nsmul_apply]
        simp only [AddMonoidHom.zero_apply]
        rw [← Nat.cast_smul_eq_nsmul (ZMod n)]
        change ((n * d : ℕ) : ZMod n) * f x = 0
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
        exact zero_mul _
    _ = n := ZMod.addOrderOf_one n

/-- A homomorphism to a `ZMod n` coefficient group hitting the chosen generator has order `n`.

Proved by combining:
- transport along the chosen additive isomorphism with `ZMod n`;
- `addOrderOf_addHom_toZMod_of_apply_eq_one`. -/
theorem addOrderOf_addHom_toZModGroup_of_apply_eq_one
    {G : Type u} [Group G] {n : ℕ} {S : Type u} [AddCommGroup S] [IsZModGroup n S]
    (f : Additive G →+ S) (g : Additive G) (hg : zmodAddEquiv n S (f g) = 1) :
    addOrderOf f = n := by
  have hcomp : addOrderOf ((zmodAddEquiv n S).toAddMonoidHom.comp f) = n :=
    addOrderOf_addHom_toZMod_of_apply_eq_one _ g hg
  refine Eq.trans ?_ hcomp
  exact (((zmodAddEquiv n S).addMonoidHomCongrRight (M := Additive G)).addOrderOf_eq f).symm

/-- Every additive homomorphism from a finite group to `ℤ` is zero.

Proved by combining:
- `pow_card_eq_one` in the finite source group;
- preservation of repeated addition by an additive homomorphism;
- torsion-freeness of `ℤ`. -/
theorem additiveHomToInt_eq_zero_of_fintype
    {R : Type u} [CommRing R] [IsIntegerRing R]
    {G : Type u} [Group G] [Fintype G] (f : Additive G →+ R) : f = 0 := by
  apply AddMonoidHom.ext
  intro g
  have hg : Fintype.card G • g = 0 := by
    change g.toMul ^ Fintype.card G = 1
    exact pow_card_eq_one
  have hf := f.map_nsmul (Fintype.card G) g
  rw [hg, map_zero] at hf
  have hcard : 0 < Fintype.card G := Fintype.card_pos
  change f g = 0
  apply (intRingEquiv R).injective
  rw [map_zero]
  have hz : (Fintype.card G) • intRingEquiv R (f g) = 0 := by
    rw [← map_nsmul, ← hf, map_zero]
  rw [nsmul_eq_mul] at hz
  rcases mul_eq_zero.1 hz with h3 | h3
  · exact absurd (Nat.cast_eq_zero.1 h3) hcard.ne'
  · exact h3

/-- Degree-one cohomology of a finite group with trivial integral coefficients is zero.

Proved by combining:
- `additiveHomToInt_eq_zero_of_fintype`;
- `groupCohomology.H1IsoOfIsTrivial`;
- the `ModuleCat` characterization of zero objects by subsingletons. -/
theorem isZero_groupCohomology_one_trivialInt
    {R : Type u} [CommRing R] [IsIntegerRing R]
    {G : Type u} [Group G] [Fintype G] :
    IsZero (groupCohomology (Rep.trivial R G R) 1) := by
  have hsub : Subsingleton (Additive G →+ R) :=
    ⟨fun f g => by
      rw [additiveHomToInt_eq_zero_of_fintype f,
        additiveHomToInt_eq_zero_of_fintype g]⟩
  have hzero : IsZero (ModuleCat.of R (Additive G →+ R)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hsub
  exact hzero.of_iso
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial R G R))

/-- For a finite group, the integral Bockstein preserves the additive order of a degree-one class.

Proved by combining:
- `isZero_groupCohomology_one_trivialInt`;
- injectivity of the connecting morphism after a vanishing term in the long exact sequence;
- preservation of additive order by injective homomorphisms. -/
theorem finiteBocksteinClass_addOrderOf
    {R : Type u} [CommRing R] [IsIntegerRing R]
    {G : Type u} [Group G] [Fintype G] (n : ℕ) [NeZero n]
    {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    (c : groupCohomology.cocycles₁ (Rep.trivial R G S)) :
    addOrderOf (finiteBocksteinClass (R := R) (S := S) G n c) =
      addOrderOf (groupCohomology.H1π _ c) := by
  let δ := groupCohomology.δ (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl
  have hzero : IsZero
      (groupCohomology (finiteBocksteinShortComplex (R := R) (S := S) G n).X₂ 1) := by
    change IsZero (groupCohomology (Rep.trivial R G R) 1)
    exact isZero_groupCohomology_one_trivialInt
  letI : Mono δ := groupCohomology.mono_δ_of_isZero
    (finiteBocksteinShortExact (R := R) (S := S) G n) 1 hzero
  have hinj : Function.Injective δ :=
    (ModuleCat.mono_iff_injective δ).1 inferInstance
  exact addOrderOf_injective δ.hom.toAddMonoidHom hinj _

end LocalFieldBasics
