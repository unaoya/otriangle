import Otriangle.LFB.Tate.TateLowDegree

/-!
# The finite integral Bockstein

This file constructs the short exact sequence of trivial representations
`0 \to ℤ \xrightarrow{n} ℤ \to ZMod n \to 0` and its degree-one-to-degree-two
connecting class.  For finite groups, the integral degree-one group vanishes, so the connecting
map is injective and preserves the additive order of every class.

The construction is independent of local-field input.  Its main consumer is the explicit
Frobenius-normalized unramified fundamental class.

This file stays over `ℤ` at `Type 0`: its content is genuinely arithmetic (`ℤ` and `ZMod n`
coefficients), and `Rep ℤ G` forces `G : Type 0`.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

section FiniteBockstein

variable (G : Type) [Group G] (n : ℕ) [NeZero n]

/-- Multiplication by `n` on the trivial integral representation.

Proved by combining:
- the scalar action on morphisms in `Rep`;
- the identity morphism of the trivial integral representation. -/
noncomputable def finiteBocksteinMul :
    Rep.trivial ℤ G ℤ ⟶ Rep.trivial ℤ G ℤ :=
  n • 𝟙 _

/-- Reduction modulo `n` as a morphism of trivial representations.

Proved by combining:
- `Int.castAddHom`, viewed as an integral linear map;
- triviality of the source and target group actions. -/
noncomputable def finiteBocksteinMod :
    Rep.trivial ℤ G ℤ ⟶ Rep.trivial ℤ G (ZMod n) := by
  refine Rep.ofHom ⟨(Int.castAddHom (ZMod n)).toIntLinearMap, ?_⟩
  intro g
  rfl

/-- The short complex `ℤ --n--> ℤ --> ZMod n` in trivial `G`-representations.

Proved by combining:
- `finiteBocksteinMul` and `finiteBocksteinMod`;
- the characteristic-`n` identity in `ZMod n`. -/
noncomputable def finiteBocksteinShortComplex : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (finiteBocksteinMul G n) (finiteBocksteinMod G n) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    simp [finiteBocksteinMul, finiteBocksteinMod]
    change n • (z : ZMod n) = 0
    exact ZModModule.char_nsmul_eq_zero n (z : ZMod n))

/-- The finite Bockstein short complex is short exact.

Proved by combining:
- injectivity of multiplication by the nonzero integer `n`;
- surjectivity of reduction `ℤ → ZMod n`;
- the divisibility criterion `ZMod.intCast_zmod_eq_zero_iff_dvd`. -/
theorem finiteBocksteinShortExact :
    (finiteBocksteinShortComplex G n).ShortExact := by
  let f := finiteBocksteinMul G n
  let g := finiteBocksteinMod G n
  have hf : Function.Injective f.hom := by
    intro x y hxy
    change (n : ℤ) * x = (n : ℤ) * y at hxy
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (NeZero.ne n)) hxy
  have hg : Function.Surjective g.hom := by
    exact ZMod.intCast_surjective
  letI : Mono f := (Rep.mono_iff_injective f).2 hf
  letI : Epi g := (Rep.epi_iff_surjective g).2 hg
  change (ShortComplex.mk f g _).ShortExact
  refine
    { exact := rep_shortComplex_exact (ShortComplex.mk f g _) ?_
      mono_f := inferInstance
      epi_g := inferInstance }
  intro z hz
  change ℤ at z
  change (z : ZMod n) = 0 at hz
  have hdvd : (n : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp hz
  obtain ⟨a, rfl⟩ := hdvd
  refine ⟨a, ?_⟩
  change (n : ℤ) * a = (n : ℤ) * a
  rfl

/-- The integral degree-two Bockstein of a `ZMod n`-valued one-cocycle.

Proved by combining:
- `finiteBocksteinShortExact`;
- the degree-one quotient map `groupCohomology.H1π`;
- the connecting morphism in the group-cohomology long exact sequence. -/
noncomputable def finiteBocksteinClass
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) :
    ↥(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) :=
  groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl
    (groupCohomology.H1π _ c)

/-- A lifted one-cochain identifies the finite Bockstein with its explicit degree-two cocycle.

The hypothesis `hy` lifts the given `ZMod n` cocycle to an integral one-cochain.  The hypothesis
`hx` divides its coboundary by multiplication by `n`; exactness then makes `x` a two-cocycle.

Proved by combining:
- the explicit connecting-map formula `groupCohomology.δ₁_apply`;
- `finiteBocksteinShortExact`;
- `groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂`. -/
theorem finiteBocksteinClass_eq_H2π_of_lift
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n)))
    (y : G → ℤ) (hy : (finiteBocksteinMod G n).hom ∘ y = c)
    (x : G × G → ℤ)
    (hx : (finiteBocksteinMul G n).hom ∘ x =
      groupCohomology.d₁₂ (Rep.trivial ℤ G ℤ) y) :
    finiteBocksteinClass G n c =
      groupCohomology.H2π (Rep.trivial ℤ G ℤ)
        ⟨x, groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂
          (finiteBocksteinShortExact G n) hx⟩ := by
  exact groupCohomology.δ₁_apply
    (finiteBocksteinShortExact G n) c y hy x hx

end FiniteBockstein

/-- A homomorphism to `ZMod n` which takes some element to `1` has additive order `n`.

Proved by combining:
- evaluation of an equality of homomorphisms at the chosen element;
- `addOrderOf_dvd_iff_nsmul_eq_zero`;
- `ZMod.addOrderOf_one`. -/
theorem addOrderOf_addHom_toZMod_of_apply_eq_one
    {G : Type} [Group G] {n : ℕ}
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

/-- Every additive homomorphism from a finite group to `ℤ` is zero.

Proved by combining:
- `pow_card_eq_one` in the finite source group;
- preservation of repeated addition by an additive homomorphism;
- torsion-freeness of `ℤ`. -/
theorem additiveHomToInt_eq_zero_of_fintype
    {G : Type} [Group G] [Fintype G] (f : Additive G →+ ℤ) : f = 0 := by
  apply AddMonoidHom.ext
  intro g
  have hg : Fintype.card G • g = 0 := by
    change g.toMul ^ Fintype.card G = 1
    exact pow_card_eq_one
  have hf := f.map_nsmul (Fintype.card G) g
  rw [hg, map_zero] at hf
  simp only [nsmul_eq_mul] at hf
  have hcard : 0 < Fintype.card G := Fintype.card_pos
  change f g = 0
  nlinarith

/-- Degree-one cohomology of a finite group with trivial integral coefficients is zero.

Proved by combining:
- `additiveHomToInt_eq_zero_of_fintype`;
- `groupCohomology.H1IsoOfIsTrivial`;
- the `ModuleCat` characterization of zero objects by subsingletons. -/
theorem isZero_groupCohomology_one_trivialInt
    {G : Type} [Group G] [Fintype G] :
    IsZero (groupCohomology (Rep.trivial ℤ G ℤ) 1) := by
  have hsub : Subsingleton (Additive G →+ ℤ) :=
    ⟨fun f g => by
      rw [additiveHomToInt_eq_zero_of_fintype f,
        additiveHomToInt_eq_zero_of_fintype g]⟩
  have hzero : IsZero (ModuleCat.of ℤ (Additive G →+ ℤ)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact hsub
  exact hzero.of_iso
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial ℤ G ℤ))

/-- For a finite group, the integral Bockstein preserves the additive order of a degree-one class.

Proved by combining:
- `isZero_groupCohomology_one_trivialInt`;
- injectivity of the connecting morphism after a vanishing term in the long exact sequence;
- preservation of additive order by injective homomorphisms. -/
theorem finiteBocksteinClass_addOrderOf
    {G : Type} [Group G] [Fintype G] (n : ℕ) [NeZero n]
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) :
    addOrderOf (finiteBocksteinClass G n c) =
      addOrderOf (groupCohomology.H1π _ c) := by
  let δ := groupCohomology.δ (finiteBocksteinShortExact G n) 1 2 rfl
  have hzero : IsZero
      (groupCohomology (finiteBocksteinShortComplex G n).X₂ 1) := by
    change IsZero (groupCohomology (Rep.trivial ℤ G ℤ) 1)
    exact isZero_groupCohomology_one_trivialInt
  letI : Mono δ := groupCohomology.mono_δ_of_isZero
    (finiteBocksteinShortExact G n) 1 hzero
  have hinj : Function.Injective δ :=
    (ModuleCat.mono_iff_injective δ).1 inferInstance
  exact addOrderOf_injective δ.hom.toAddMonoidHom hinj _

end LocalFieldBasics
