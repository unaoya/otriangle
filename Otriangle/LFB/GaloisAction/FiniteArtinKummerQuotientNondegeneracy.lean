import Otriangle.LFB.GaloisAction.FiniteArtinKummerQuotientPairing
import Otriangle.LFB.Auxiliary.FinitePairingDuality
import Otriangle.LFB.Extension.PowerQuotient

/-!
# Nondegeneracy of the finite Artin--Kummer quotient pairing

This module proves both injectivity in the first variable and nondegeneracy in the
second variable for the finite Artin--Kummer pairing on the power quotient.

## Main results

* `finiteArtinKummerQuotientPairing_injective`
* `finiteArtinKummerQuotientPairing_right_nondegenerate`
-/

noncomputable section

namespace LocalFieldBasics

/-- The finite Artin--Kummer quotient pairing is injective in its first variable.

Proved by combining:
* finite Artin--Kummer character surjectivity;
* canonical evaluation of the quotient pairing;
* nontriviality of a primitive root;
* triviality in the quotient of a power representative. -/
theorem finiteArtinKummerQuotientPairing_injective
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    Function.Injective (finiteArtinKummerQuotientPairing p hℓ hζ) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | _ a =>
    by_cases ha : ∀ y : k, y ^ ℓ ≠ (a : k)
    · letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      let ξ : rootsOfUnity ℓ k := hζ.toRootsOfUnity
      obtain ⟨x, hx⟩ :=
        finiteArtinKummerCharacter_surjective p hℓ hζ a ha ξ
      have hpair := congrArg
        (fun χ :
          (kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
            rootsOfUnity ℓ k =>
          χ ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) x)) hq
      change
          finiteArtinKummerQuotientPairing p hℓ hζ
              ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) a)
              ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) x) = 1 at hpair
      rw [finiteArtinKummerQuotientPairing_mk_mk] at hpair
      have hpair' : totalFiniteArtinKummerCharacter p hℓ hζ a x = 1 := hpair
      rw [totalFiniteArtinKummerCharacter_eq_of_not_pow p hℓ hζ a ha, hx] at hpair'
      exfalso
      apply hζ.ne_one hℓ.one_lt
      simpa [ξ] using
        congrArg (fun z : rootsOfUnity ℓ k => ((z : kˣ) : k)) hpair'
    · have unitPowWitness : ∃ c : kˣ, c ^ ℓ = a := by
        have hyExists : ∃ y : k, y ^ ℓ = (a : k) := by
          simpa only [not_forall, not_ne_iff] using ha
        rcases hyExists with ⟨y, hy⟩
        have hy_ne : y ≠ 0 := by
          intro hy0
          have ha0 : (a : k) = 0 := by
            rw [← hy, hy0, zero_pow hℓ.ne_zero]
          exact Units.ne_zero a ha0
        let c : kˣ := Units.mk0 y hy_ne
        refine ⟨c, ?_⟩
        apply Units.ext
        simpa [c] using hy
      rcases unitPowWitness with ⟨c, hc⟩
      exact (QuotientGroup.eq_one_iff a).2 ⟨c, hc⟩

/-- The finite Artin--Kummer quotient pairing is nondegenerate in its second
variable: if pairing against every first-variable class is one, then the class is one.

Proved by combining:
* finiteness of the power quotient;
* divisibility of its exponent by the power;
* postcomposition with the inclusion of roots of unity into units;
* `right_nondegenerate_of_injective_self_pairing`. -/
theorem finiteArtinKummerQuotientPairing_right_nondegenerate
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    ∀ b : kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range,
      (∀ a : kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range,
        finiteArtinKummerQuotientPairing p hℓ hζ a b = 1) →
      b = 1 := by
  let H : Subgroup kˣ := (powMonoidHom ℓ : kˣ →* kˣ).range
  let G := kˣ ⧸ H
  letI : Finite G := finite_powerQuotient_padic p ℓ hℓ.ne_zero
  have hexponent : Monoid.exponent G ∣ ℓ := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro q
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change ((QuotientGroup.mk' H) x) ^ ℓ = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (x ^ ℓ)).2 ⟨x, rfl⟩
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  letI : HasEnoughRootsOfUnity k ℓ :=
    { prim := ⟨ζ, hζ⟩
      cyc := inferInstance }
  letI : HasEnoughRootsOfUnity k (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd k hexponent
  let β : G →* (G →* rootsOfUnity ℓ k) :=
    finiteArtinKummerQuotientPairing p hℓ hζ
  let ι : rootsOfUnity ℓ k →* kˣ := (rootsOfUnity ℓ k).subtype
  let post : (G →* rootsOfUnity ℓ k) →* (G →* kˣ) :=
    { toFun := fun χ => ι.comp χ
      map_one' := by
        apply MonoidHom.ext
        intro q
        rfl
      map_mul' := by
        intro χ ψ
        apply MonoidHom.ext
        intro q
        rfl }
  have hpost : Function.Injective post := by
    intro χ ψ hχψ
    apply MonoidHom.ext
    intro q
    apply Subtype.ext
    exact DFunLike.congr_fun hχψ q
  let βU : G →* (G →* kˣ) := post.comp β
  have hβ : Function.Injective β :=
    finiteArtinKummerQuotientPairing_injective p hℓ hζ
  have hβU : Function.Injective βU := hpost.comp hβ
  have hright :=
    right_nondegenerate_of_injective_self_pairing G k βU hβU
  intro b hb
  apply hright b
  intro a
  change ι (β a b) = 1
  rw [hb a]
  rfl

/-! ## Over an arbitrary integer coefficient ring

The declarations above pin the base field to `Type 0` through the finite Artin
homomorphisms.  The companions below run the same constructions and arguments over an
arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

/-- The finite Artin--Kummer quotient pairing is injective in its first variable.

Proved by combining:
* finite Artin--Kummer character surjectivity;
* canonical evaluation of the quotient pairing;
* nontriviality of a primitive root;
* triviality in the quotient of a power representative. -/
theorem finiteArtinKummerQuotientPairingOfCoeff_injective
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    Function.Injective (finiteArtinKummerQuotientPairingOfCoeff R p hℓ hζ) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | _ a =>
    by_cases ha : ∀ y : k, y ^ ℓ ≠ (a : k)
    · letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      let ξ : rootsOfUnity ℓ k := hζ.toRootsOfUnity
      obtain ⟨x, hx⟩ :=
        finiteArtinKummerCharacterOfCoeff_surjective R p hℓ hζ a ha ξ
      have hpair := congrArg
        (fun χ :
          (kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range) →*
            rootsOfUnity ℓ k =>
          χ ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) x)) hq
      change
          finiteArtinKummerQuotientPairingOfCoeff R p hℓ hζ
              ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) a)
              ((QuotientGroup.mk' (powMonoidHom ℓ : kˣ →* kˣ).range) x) = 1 at hpair
      rw [finiteArtinKummerQuotientPairingOfCoeff_mk_mk] at hpair
      have hpair' : totalFiniteArtinKummerCharacterOfCoeff R p hℓ hζ a x = 1 := hpair
      rw [totalFiniteArtinKummerCharacterOfCoeff_eq_of_not_pow R p hℓ hζ a ha, hx] at hpair'
      exfalso
      apply hζ.ne_one hℓ.one_lt
      simpa [ξ] using
        congrArg (fun z : rootsOfUnity ℓ k => ((z : kˣ) : k)) hpair'
    · have unitPowWitness : ∃ c : kˣ, c ^ ℓ = a := by
        have hyExists : ∃ y : k, y ^ ℓ = (a : k) := by
          simpa only [not_forall, not_ne_iff] using ha
        rcases hyExists with ⟨y, hy⟩
        have hy_ne : y ≠ 0 := by
          intro hy0
          have ha0 : (a : k) = 0 := by
            rw [← hy, hy0, zero_pow hℓ.ne_zero]
          exact Units.ne_zero a ha0
        let c : kˣ := Units.mk0 y hy_ne
        refine ⟨c, ?_⟩
        apply Units.ext
        simpa [c] using hy
      rcases unitPowWitness with ⟨c, hc⟩
      exact (QuotientGroup.eq_one_iff a).2 ⟨c, hc⟩

/-- The finite Artin--Kummer quotient pairing is nondegenerate in its second
variable: if pairing against every first-variable class is one, then the class is one.

Proved by combining:
* finiteness of the power quotient;
* divisibility of its exponent by the power;
* postcomposition with the inclusion of roots of unity into units;
* `right_nondegenerate_of_injective_self_pairing`. -/
theorem finiteArtinKummerQuotientPairingOfCoeff_right_nondegenerate
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ ℓ) :
    ∀ b : kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range,
      (∀ a : kˣ ⧸ (powMonoidHom ℓ : kˣ →* kˣ).range,
        finiteArtinKummerQuotientPairingOfCoeff R p hℓ hζ a b = 1) →
      b = 1 := by
  let H : Subgroup kˣ := (powMonoidHom ℓ : kˣ →* kˣ).range
  let G := kˣ ⧸ H
  letI : Finite G := finite_powerQuotient_padic p ℓ hℓ.ne_zero
  have hexponent : Monoid.exponent G ∣ ℓ := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro q
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change ((QuotientGroup.mk' H) x) ^ ℓ = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (x ^ ℓ)).2 ⟨x, rfl⟩
  letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  letI : HasEnoughRootsOfUnity k ℓ :=
    { prim := ⟨ζ, hζ⟩
      cyc := inferInstance }
  letI : HasEnoughRootsOfUnity k (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd k hexponent
  let β : G →* (G →* rootsOfUnity ℓ k) :=
    finiteArtinKummerQuotientPairingOfCoeff R p hℓ hζ
  let ι : rootsOfUnity ℓ k →* kˣ := (rootsOfUnity ℓ k).subtype
  let post : (G →* rootsOfUnity ℓ k) →* (G →* kˣ) :=
    { toFun := fun χ => ι.comp χ
      map_one' := by
        apply MonoidHom.ext
        intro q
        rfl
      map_mul' := by
        intro χ ψ
        apply MonoidHom.ext
        intro q
        rfl }
  have hpost : Function.Injective post := by
    intro χ ψ hχψ
    apply MonoidHom.ext
    intro q
    apply Subtype.ext
    exact DFunLike.congr_fun hχψ q
  let βU : G →* (G →* kˣ) := post.comp β
  have hβ : Function.Injective β :=
    finiteArtinKummerQuotientPairingOfCoeff_injective R p hℓ hζ
  have hβU : Function.Injective βU := hpost.comp hβ
  have hright :=
    right_nondegenerate_of_injective_self_pairing G k βU hβU
  intro b hb
  apply hright b
  intro a
  change ι (β a b) = 1
  rw [hb a]
  rfl


end OfCoeff

end LocalFieldBasics
