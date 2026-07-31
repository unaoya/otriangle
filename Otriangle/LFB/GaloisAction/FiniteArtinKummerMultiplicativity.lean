import Otriangle.LFB.GaloisAction.KummerLayerMultiplication
import Otriangle.LFB.GaloisAction.FiniteArtinKummer

/-!
# Multiplicativity of finite Artin--Kummer characters

This module combines finite-layer Artin functoriality with multiplication of
chosen Kummer roots.

## Main results

- `finiteLayerArtinHom_apply_of_le`: finite-layer Artin automorphisms commute
  with inclusion into a larger finite abelian layer.
- `finiteArtinKummerCharacter_mul_apply_of_not_pow`: the finite Artin--Kummer
  character is multiplicative in non-prime-power radicands.
-/

noncomputable section

namespace LocalFieldBasics

/-- A finite-layer Artin automorphism acts compatibly with the inclusion of a
finite abelian intermediate field into a larger one.

Proved by combining:
- `finiteLayerArtinHom_compatible` for equality after normal restriction;
- `AlgEquiv.restrictNormal_commutes` for evaluation on an included element. -/
theorem finiteLayerArtinHom_apply_of_le
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
    (h : E ≤ M) (x : kˣ) (r : E.1) :
    finiteLayerArtinHom (k := k) p M x ((Subsemiring.inclusion h) r) =
      (Subsemiring.inclusion h) (finiteLayerArtinHom (k := k) p E x r) := by
  letI : Algebra E.1 M.1 := RingHom.toAlgebra (Subsemiring.inclusion h)
  letI : IsScalarTower k E.1 M.1 :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have hcompat := finiteLayerArtinHom_compatible (k := k) p h x
  have hrestrict :
      (finiteLayerArtinHom (k := k) p M x).restrictNormal E.1 =
        finiteLayerArtinHom (k := k) p E x := by
    exact hcompat
  rw [← hrestrict]
  exact (AlgEquiv.restrictNormal_commutes
    (finiteLayerArtinHom (k := k) p M x) E.1 r).symm

/-- For radicands `a`, `b`, and `a * b` that are not prime powers, evaluation
of the finite Artin--Kummer character at `a * b` is the product of the two
individual character values.

Proved by combining:
- `finiteAbelian_sup` to compare all three Kummer layers in one finite abelian
  intermediate field;
- `finiteLayerArtinHom_apply_of_le` for Artin compatibility along each
  inclusion;
- `kummerRootRatio_apply_root` and `kummerRootRatio_apply_rootMul` for the three
  Galois action formulas;
- cancellation by the nonzero product Kummer root. -/
theorem finiteArtinKummerCharacter_mul_apply_of_not_pow
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (hb : ∀ y : k, y ^ ℓ ≠ (b : k))
    (hab : ∀ y : k, y ^ ℓ ≠ ((a * b : kˣ) : k)) :
    finiteArtinKummerCharacter p hℓ hζ (a * b) hab x =
      finiteArtinKummerCharacter p hℓ hζ a ha x *
        finiteArtinKummerCharacter p hℓ hζ b hb x := by
  apply Subtype.ext
  apply Units.ext
  let Ea := kummerLayer k hℓ hζ a ha
  let Eb := kummerLayer k hℓ hζ b hb
  let Eab := kummerLayer k hℓ hζ (a * b) hab
  let P := (finiteAbelian_sup Ea Eb).1
  let N := (finiteAbelian_sup P Eab).1
  have haN : Ea ≤ N :=
    (finiteAbelian_sup Ea Eb).2.1 |>.trans
      (finiteAbelian_sup P Eab).2.1
  have hbN : Eb ≤ N :=
    (finiteAbelian_sup Ea Eb).2.2.1 |>.trans
      (finiteAbelian_sup P Eab).2.1
  have habN : Eab ≤ N :=
    (finiteAbelian_sup P Eab).2.2.1
  let rho : Eab.1 := kummerLayerRootMul k hℓ hζ a b ha hb hab
  have hrho : rho ≠ 0 := by
    have hrho_pow : rho ^ ℓ =
        algebraMap k Eab.1 (((a * b : kˣ) : k)) := by
      simpa [rho, Eab] using
        kummerLayerRootMul_pow k hℓ hζ a b ha hb hab
    have hmap : algebraMap k Eab.1 (((a * b : kˣ) : k)) ≠ 0 := by
      simp
    intro hz
    apply hmap
    rw [← hrho_pow, hz, zero_pow hℓ.ne_zero]
  let rhoN : N.1 := (Subsemiring.inclusion habN) rho
  have hrhoN : rhoN ≠ 0 := by
    intro hz
    apply hrho
    apply (Subsemiring.inclusion habN).injective
    change (Subsemiring.inclusion habN) rho = 0 at hz
    simpa only [map_zero] using hz
  let alpha : Ea.1 := kummerLayerRoot k hℓ hζ a ha
  let beta : Eb.1 := kummerLayerRoot k hℓ hζ b hb
  let sigmaA := finiteLayerArtinHom (k := k) p Ea x
  let sigmaB := finiteLayerArtinHom (k := k) p Eb x
  let sigmaAB := finiteLayerArtinHom (k := k) p Eab x
  let sigmaN := finiteLayerArtinHom (k := k) p N x
  let chiA := finiteArtinKummerCharacter p hℓ hζ a ha x
  let chiB := finiteArtinKummerCharacter p hℓ hζ b hb x
  let chiAB := finiteArtinKummerCharacter p hℓ hζ (a * b) hab x
  have hrhoN_eq : rhoN =
      (Subsemiring.inclusion haN) alpha *
        (Subsemiring.inclusion hbN) beta := by
    apply Subtype.ext
    rfl
  have hactA : sigmaA alpha = chiA • alpha := by
    simpa [sigmaA, alpha, chiA, Ea, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_root k hℓ hζ a ha
        (finiteLayerArtinHom (k := k) p Ea x)
  have hactB : sigmaB beta = chiB • beta := by
    simpa [sigmaB, beta, chiB, Eb, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_root k hℓ hζ b hb
        (finiteLayerArtinHom (k := k) p Eb x)
  have hactAB : sigmaAB rho = chiAB • rho := by
    simpa [sigmaAB, rho, chiAB, Eab, finiteArtinKummerCharacter] using
      kummerRootRatio_apply_rootMul k hℓ hζ a b ha hb hab
        (finiteLayerArtinHom (k := k) p Eab x)
  have hcompatA :
      sigmaN ((Subsemiring.inclusion haN) alpha) =
        (Subsemiring.inclusion haN) (sigmaA alpha) := by
    simpa [sigmaN, sigmaA] using
      finiteLayerArtinHom_apply_of_le p haN x alpha
  have hcompatB :
      sigmaN ((Subsemiring.inclusion hbN) beta) =
        (Subsemiring.inclusion hbN) (sigmaB beta) := by
    simpa [sigmaN, sigmaB] using
      finiteLayerArtinHom_apply_of_le p hbN x beta
  have hcompatAB :
      sigmaN ((Subsemiring.inclusion habN) rho) =
        (Subsemiring.inclusion habN) (sigmaAB rho) := by
    simpa [sigmaN, sigmaAB] using
      finiteLayerArtinHom_apply_of_le p habN x rho
  have hleft :
      algebraMap k N.1 (((chiAB : rootsOfUnity ℓ k) : kˣ) : k) * rhoN =
        sigmaN rhoN := by
    calc
      algebraMap k N.1 (((chiAB : rootsOfUnity ℓ k) : kˣ) : k) * rhoN =
          (Subsemiring.inclusion habN) (chiAB • rho) := by
            apply Subtype.ext
            simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
            rfl
      _ = (Subsemiring.inclusion habN) (sigmaAB rho) := by
        rw [hactAB]
      _ = sigmaN ((Subsemiring.inclusion habN) rho) := hcompatAB.symm
      _ = sigmaN rhoN := by rfl
  have hbaseA (c : k) :
      (Subsemiring.inclusion haN) (algebraMap k Ea.1 c) =
        algebraMap k N.1 c := by
    apply Subtype.ext
    rfl
  have hbaseB (c : k) :
      (Subsemiring.inclusion hbN) (algebraMap k Eb.1 c) =
        algebraMap k N.1 c := by
    apply Subtype.ext
    rfl
  have hchi_mul :
      ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) =
        (((chiA : rootsOfUnity ℓ k) : kˣ) : k) *
          (((chiB : rootsOfUnity ℓ k) : kˣ) : k) := by
    rfl
  have hright :
      algebraMap k N.1 ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) * rhoN =
        sigmaN rhoN := by
    calc
      algebraMap k N.1 ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) * rhoN =
          (Subsemiring.inclusion haN) (chiA • alpha) *
            (Subsemiring.inclusion hbN) (chiB • beta) := by
              rw [hrhoN_eq]
              simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def,
                map_mul, hbaseA, hbaseB]
              rw [hchi_mul, map_mul]
              ring
      _ = (Subsemiring.inclusion haN) (sigmaA alpha) *
          (Subsemiring.inclusion hbN) (sigmaB beta) := by
        rw [hactA, hactB]
      _ = sigmaN ((Subsemiring.inclusion haN) alpha) *
          sigmaN ((Subsemiring.inclusion hbN) beta) := by
        rw [hcompatA, hcompatB]
      _ = sigmaN ((Subsemiring.inclusion haN) alpha *
          (Subsemiring.inclusion hbN) beta) := by
        rw [map_mul]
      _ = sigmaN rhoN := by
        rw [hrhoN_eq]
  refine (algebraMap k N.1).injective ?_
  apply mul_right_cancel₀ hrhoN
  exact hleft.trans hright.symm

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- A finite-layer Artin automorphism acts compatibly with the inclusion of a
finite abelian intermediate field into a larger one.

Proved by combining:
- `finiteLayerArtinHomOfCoeff_compatible R` for equality after normal restriction;
- `AlgEquiv.restrictNormal_commutes` for evaluation on an included element. -/
theorem finiteLayerArtinHomOfCoeff_apply_of_le
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {E M : FiniteAbelianIntermediateField k (AlgebraicClosure k)}
    (h : E ≤ M) (x : kˣ) (r : E.1) :
    finiteLayerArtinHomOfCoeff R (k := k) p M x ((Subsemiring.inclusion h) r) =
      (Subsemiring.inclusion h) (finiteLayerArtinHomOfCoeff R (k := k) p E x r) := by
  letI : Algebra E.1 M.1 := RingHom.toAlgebra (Subsemiring.inclusion h)
  letI : IsScalarTower k E.1 M.1 :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have hcompat := finiteLayerArtinHomOfCoeff_compatible R (k := k) p h x
  have hrestrict :
      (finiteLayerArtinHomOfCoeff R (k := k) p M x).restrictNormal E.1 =
        finiteLayerArtinHomOfCoeff R (k := k) p E x := by
    exact hcompat
  rw [← hrestrict]
  exact (AlgEquiv.restrictNormal_commutes
    (finiteLayerArtinHomOfCoeff R (k := k) p M x) E.1 r).symm

/-- For radicands `a`, `b`, and `a * b` that are not prime powers, evaluation
of the finite Artin--Kummer character at `a * b` is the product of the two
individual character values.

Proved by combining:
- `finiteAbelian_sup` to compare all three Kummer layers in one finite abelian
  intermediate field;
- `finiteLayerArtinHomOfCoeff_apply_of_le R` for Artin compatibility along each
  inclusion;
- `kummerRootRatio_apply_root` and `kummerRootRatio_apply_rootMul` for the three
  Galois action formulas;
- cancellation by the nonzero product Kummer root. -/
theorem finiteArtinKummerCharacterOfCoeff_mul_apply_of_not_pow
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b x : kˣ)
    (ha : ∀ y : k, y ^ ℓ ≠ (a : k))
    (hb : ∀ y : k, y ^ ℓ ≠ (b : k))
    (hab : ∀ y : k, y ^ ℓ ≠ ((a * b : kˣ) : k)) :
    finiteArtinKummerCharacterOfCoeff R p hℓ hζ (a * b) hab x =
      finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x *
        finiteArtinKummerCharacterOfCoeff R p hℓ hζ b hb x := by
  apply Subtype.ext
  apply Units.ext
  let Ea := kummerLayer k hℓ hζ a ha
  let Eb := kummerLayer k hℓ hζ b hb
  let Eab := kummerLayer k hℓ hζ (a * b) hab
  let P := (finiteAbelian_sup Ea Eb).1
  let N := (finiteAbelian_sup P Eab).1
  have haN : Ea ≤ N :=
    (finiteAbelian_sup Ea Eb).2.1 |>.trans
      (finiteAbelian_sup P Eab).2.1
  have hbN : Eb ≤ N :=
    (finiteAbelian_sup Ea Eb).2.2.1 |>.trans
      (finiteAbelian_sup P Eab).2.1
  have habN : Eab ≤ N :=
    (finiteAbelian_sup P Eab).2.2.1
  let rho : Eab.1 := kummerLayerRootMul k hℓ hζ a b ha hb hab
  have hrho : rho ≠ 0 := by
    have hrho_pow : rho ^ ℓ =
        algebraMap k Eab.1 (((a * b : kˣ) : k)) := by
      simpa [rho, Eab] using
        kummerLayerRootMul_pow k hℓ hζ a b ha hb hab
    have hmap : algebraMap k Eab.1 (((a * b : kˣ) : k)) ≠ 0 := by
      simp
    intro hz
    apply hmap
    rw [← hrho_pow, hz, zero_pow hℓ.ne_zero]
  let rhoN : N.1 := (Subsemiring.inclusion habN) rho
  have hrhoN : rhoN ≠ 0 := by
    intro hz
    apply hrho
    apply (Subsemiring.inclusion habN).injective
    change (Subsemiring.inclusion habN) rho = 0 at hz
    simpa only [map_zero] using hz
  let alpha : Ea.1 := kummerLayerRoot k hℓ hζ a ha
  let beta : Eb.1 := kummerLayerRoot k hℓ hζ b hb
  let sigmaA := finiteLayerArtinHomOfCoeff R (k := k) p Ea x
  let sigmaB := finiteLayerArtinHomOfCoeff R (k := k) p Eb x
  let sigmaAB := finiteLayerArtinHomOfCoeff R (k := k) p Eab x
  let sigmaN := finiteLayerArtinHomOfCoeff R (k := k) p N x
  let chiA := finiteArtinKummerCharacterOfCoeff R p hℓ hζ a ha x
  let chiB := finiteArtinKummerCharacterOfCoeff R p hℓ hζ b hb x
  let chiAB := finiteArtinKummerCharacterOfCoeff R p hℓ hζ (a * b) hab x
  have hrhoN_eq : rhoN =
      (Subsemiring.inclusion haN) alpha *
        (Subsemiring.inclusion hbN) beta := by
    apply Subtype.ext
    rfl
  have hactA : sigmaA alpha = chiA • alpha := by
    simpa [sigmaA, alpha, chiA, Ea, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_root k hℓ hζ a ha
        (finiteLayerArtinHomOfCoeff R (k := k) p Ea x)
  have hactB : sigmaB beta = chiB • beta := by
    simpa [sigmaB, beta, chiB, Eb, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_root k hℓ hζ b hb
        (finiteLayerArtinHomOfCoeff R (k := k) p Eb x)
  have hactAB : sigmaAB rho = chiAB • rho := by
    simpa [sigmaAB, rho, chiAB, Eab, finiteArtinKummerCharacterOfCoeff] using
      kummerRootRatio_apply_rootMul k hℓ hζ a b ha hb hab
        (finiteLayerArtinHomOfCoeff R (k := k) p Eab x)
  have hcompatA :
      sigmaN ((Subsemiring.inclusion haN) alpha) =
        (Subsemiring.inclusion haN) (sigmaA alpha) := by
    simpa [sigmaN, sigmaA] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p haN x alpha
  have hcompatB :
      sigmaN ((Subsemiring.inclusion hbN) beta) =
        (Subsemiring.inclusion hbN) (sigmaB beta) := by
    simpa [sigmaN, sigmaB] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p hbN x beta
  have hcompatAB :
      sigmaN ((Subsemiring.inclusion habN) rho) =
        (Subsemiring.inclusion habN) (sigmaAB rho) := by
    simpa [sigmaN, sigmaAB] using
      finiteLayerArtinHomOfCoeff_apply_of_le R p habN x rho
  have hleft :
      algebraMap k N.1 (((chiAB : rootsOfUnity ℓ k) : kˣ) : k) * rhoN =
        sigmaN rhoN := by
    calc
      algebraMap k N.1 (((chiAB : rootsOfUnity ℓ k) : kˣ) : k) * rhoN =
          (Subsemiring.inclusion habN) (chiAB • rho) := by
            apply Subtype.ext
            simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def]
            rfl
      _ = (Subsemiring.inclusion habN) (sigmaAB rho) := by
        rw [hactAB]
      _ = sigmaN ((Subsemiring.inclusion habN) rho) := hcompatAB.symm
      _ = sigmaN rhoN := by rfl
  have hbaseA (c : k) :
      (Subsemiring.inclusion haN) (algebraMap k Ea.1 c) =
        algebraMap k N.1 c := by
    apply Subtype.ext
    rfl
  have hbaseB (c : k) :
      (Subsemiring.inclusion hbN) (algebraMap k Eb.1 c) =
        algebraMap k N.1 c := by
    apply Subtype.ext
    rfl
  have hchi_mul :
      ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) =
        (((chiA : rootsOfUnity ℓ k) : kˣ) : k) *
          (((chiB : rootsOfUnity ℓ k) : kˣ) : k) := by
    rfl
  have hright :
      algebraMap k N.1 ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) * rhoN =
        sigmaN rhoN := by
    calc
      algebraMap k N.1 ((((chiA * chiB : rootsOfUnity ℓ k) : kˣ) : k)) * rhoN =
          (Subsemiring.inclusion haN) (chiA • alpha) *
            (Subsemiring.inclusion hbN) (chiB • beta) := by
              rw [hrhoN_eq]
              simp only [Subgroup.smul_def, Units.smul_def, Algebra.smul_def,
                map_mul, hbaseA, hbaseB]
              rw [hchi_mul, map_mul]
              ring
      _ = (Subsemiring.inclusion haN) (sigmaA alpha) *
          (Subsemiring.inclusion hbN) (sigmaB beta) := by
        rw [hactA, hactB]
      _ = sigmaN ((Subsemiring.inclusion haN) alpha) *
          sigmaN ((Subsemiring.inclusion hbN) beta) := by
        rw [hcompatA, hcompatB]
      _ = sigmaN ((Subsemiring.inclusion haN) alpha *
          (Subsemiring.inclusion hbN) beta) := by
        rw [map_mul]
      _ = sigmaN rhoN := by
        rw [hrhoN_eq]
  refine (algebraMap k N.1).injective ?_
  apply mul_right_cancel₀ hrhoN
  exact hleft.trans hright.symm


end OfCoeff

end LocalFieldBasics
