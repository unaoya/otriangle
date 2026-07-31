import Otriangle.LFB.GaloisAction.FiniteArtinKummerFullMultiplicativity

/-!
# Finite Artin--Kummer pairing on the power quotient

This file descends the total finite Artin--Kummer pairing to the quotient of the
multiplicative group by its subgroup of `ℓ`-th powers.

## Main results

* `finiteArtinKummerQuotientPairing`: the descended pairing on the power quotient.
* `finiteArtinKummerQuotientPairing_mk_mk`: evaluation on canonical representatives.
-/

noncomputable section

namespace LocalFieldBasics

/-- The total finite Artin--Kummer pairing descends because it is invariant under
left and right multiplication by `ℓ`-th powers.

Constructed by combining:
* the KH-M2 total finite Artin--Kummer pairing;
* the KH-T0 power evaluator;
* two applications of `QuotientGroup.lift`;
* the exponent property of the group of roots of unity.
-/
noncomputable def finiteArtinKummerQuotientPairing
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    (kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
      ((kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
        rootsOfUnity ℓ k) := by
  let H : Subgroup kˣ := (powMonoidHom ℓ : kˣ →* kˣ).range
  let B := totalFiniteArtinKummerPairing p hℓ hζ
  have hleft : H ≤ B.ker := by
    rintro u ⟨c, hc⟩
    change totalFiniteArtinKummerCharacter p hℓ hζ u = 1
    have hcField : (c : k) ^ ℓ = (u : k) := by
      exact congrArg (fun z : kˣ ↦ (z : k)) hc
    exact totalFiniteArtinKummerCharacter_eq_one_of_pow
      p hℓ hζ u (c : k) hcField
  let left : (kˣ ⧸ H) →* (kˣ →* rootsOfUnity ℓ k) :=
    QuotientGroup.lift H B hleft
  have hright (q : kˣ ⧸ H) : H ≤ (left q).ker := by
    rintro u ⟨c, hc⟩
    change left q u = 1
    rw [← hc]
    change left q (c ^ ℓ) = 1
    rw [map_pow]
    apply Subtype.ext
    exact (mem_rootsOfUnity ℓ ((left q c : rootsOfUnity ℓ k) : kˣ)).mp
      (left q c).property
  refine
    { toFun := fun q => QuotientGroup.lift H (left q) (hright q)
      map_one' := ?_
      map_mul' := ?_ }
  · apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | _ y => simp [left]
  · intro q r
    apply MonoidHom.ext
    intro s
    induction s using QuotientGroup.induction_on with
    | _ y => simp [left]

/-- Evaluating the quotient pairing on canonical representatives recovers the KH-M2
total finite Artin--Kummer pairing.

Proved by combining:
* the first `QuotientGroup.lift_mk` reduction;
* the second `QuotientGroup.lift_mk` reduction.
-/
theorem finiteArtinKummerQuotientPairing_mk_mk
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ) :
    finiteArtinKummerQuotientPairing p hℓ hζ
        ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) a)
        ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) b) =
      totalFiniteArtinKummerPairing p hℓ hζ a b := by
  simp [finiteArtinKummerQuotientPairing]

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- The total finite Artin--Kummer pairing descends because it is invariant under
left and right multiplication by `ℓ`-th powers.

Constructed by combining:
* the KH-M2 total finite Artin--Kummer pairing;
* the KH-T0 power evaluator;
* two applications of `QuotientGroup.lift`;
* the exponent property of the group of roots of unity.
-/
noncomputable def finiteArtinKummerQuotientPairingOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    (kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
      ((kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
        rootsOfUnity ℓ k) := by
  let H : Subgroup kˣ := (powMonoidHom ℓ : kˣ →* kˣ).range
  let B := totalFiniteArtinKummerPairingOfCoeff R p hℓ hζ
  have hleft : H ≤ B.ker := by
    rintro u ⟨c, hc⟩
    change totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ u = 1
    have hcField : (c : k) ^ ℓ = (u : k) := by
      exact congrArg (fun z : kˣ ↦ (z : k)) hc
    exact totalFiniteArtinKummerCharacterOfCoeff_eq_one_of_pow R
      p hℓ hζ u (c : k) hcField
  let left : (kˣ ⧸ H) →* (kˣ →* rootsOfUnity ℓ k) :=
    QuotientGroup.lift H B hleft
  have hright (q : kˣ ⧸ H) : H ≤ (left q).ker := by
    rintro u ⟨c, hc⟩
    change left q u = 1
    rw [← hc]
    change left q (c ^ ℓ) = 1
    rw [map_pow]
    apply Subtype.ext
    exact (mem_rootsOfUnity ℓ ((left q c : rootsOfUnity ℓ k) : kˣ)).mp
      (left q c).property
  refine
    { toFun := fun q => QuotientGroup.lift H (left q) (hright q)
      map_one' := ?_
      map_mul' := ?_ }
  · apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | _ y => simp [left]
  · intro q r
    apply MonoidHom.ext
    intro s
    induction s using QuotientGroup.induction_on with
    | _ y => simp [left]

/-- Evaluating the quotient pairing on canonical representatives recovers the KH-M2
total finite Artin--Kummer pairing.

Proved by combining:
* the first `QuotientGroup.lift_mk` reduction;
* the second `QuotientGroup.lift_mk` reduction.
-/
theorem finiteArtinKummerQuotientPairingOfCoeff_mk_mk
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ)
    (a b : kˣ) :
    finiteArtinKummerQuotientPairingOfCoeff R p hℓ hζ
        ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) a)
        ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) b) =
      totalFiniteArtinKummerPairingOfCoeff R p hℓ hζ a b := by
  simp [finiteArtinKummerQuotientPairingOfCoeff]


end OfCoeff

end LocalFieldBasics
