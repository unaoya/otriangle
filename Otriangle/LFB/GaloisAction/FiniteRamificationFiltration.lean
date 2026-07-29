import Otriangle.LFB.GaloisAction.FiniteTameCharacter
import Otriangle.LFB.GaloisAction.FixedFieldLocal
import Otriangle.LFB.LocalField.HigherUnits
import Mathlib.RingTheory.Filtration

/-!
# Lower ramification groups of a finite local Galois extension

This file constructs the lower ramification filtration inside inertia from uniformizer ratios.  For
positive indices its successive quotients embed into the additive group of the residue field.  A
fixed-field argument proves that the filtration separates inertia, hence terminates for a finite
Galois extension.  Descending through the graded embeddings shows that wild inertia is a p-group
in residue characteristic p.

The proof is independent of local reciprocity and uses no Lubin--Tate theory.
-/

open ValuativeRel IsLocalRing
open scoped ValuativeRel Pointwise BigOperators

noncomputable section

namespace LocalFieldBasics

universe u

variable {K N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [ValuativeExtension K N]

/-- Galois automorphisms preserve every higher unit subgroup. -/
private theorem smulHigherUnit (σ : N ≃ₐ[K] N) (u : 𝒪[N]ˣ) {i : ℕ}
    (hu : u ∈ higherUnitGroup N i) : σ • u ∈ higherUnitGroup N i := by
  let f := MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ
  have hpow : Ideal.map f ((IsLocalRing.maximalIdeal 𝒪[N]) ^ i) =
      (IsLocalRing.maximalIdeal 𝒪[N]) ^ i := by
    rw [Ideal.map_pow]
    change (Ideal.map
      (MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ)
        (IsLocalRing.maximalIdeal 𝒪[N])) ^ i = _
    rw [← Ideal.pointwise_smul_def, algEquiv_smul_maximalIdeal]
  change (↑(σ • u) : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ i
  change (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ i at hu
  have hmem : f ((u : 𝒪[N]) - 1) ∈
      Ideal.map f ((IsLocalRing.maximalIdeal 𝒪[N]) ^ i) :=
    Ideal.mem_map_of_mem f hu
  rw [hpow] at hmem
  have heq : (↑(σ • u) : 𝒪[N]) - 1 = σ • ((u : 𝒪[N]) - 1) := by
    rw [Units.coe_smul]
    have ha (x : 𝒪[N]) : f x = σ • x := by
      apply Subtype.ext
      rfl
    calc
      σ • (u : 𝒪[N]) - 1 = f (u : 𝒪[N]) - 1 := by rw [ha]
      _ = f (u : 𝒪[N]) - f 1 := by rw [map_one]
      _ = f ((u : 𝒪[N]) - 1) := (map_sub f (u : 𝒪[N]) 1).symm
      _ = σ • ((u : 𝒪[N]) - 1) := ha _
  rw [heq]
  change f ((u : 𝒪[N]) - 1) ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ i
  exact hmem

/-- The lower ramification subgroup at level `i`, defined by the uniformizer ratio lying in `U^i`. -/
noncomputable def finiteRamificationGroup
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ) :
    Subgroup (finiteInertia (K := K) (N := N)) where
  carrier := {σ | ratioUnit π hπ σ.1 ∈ higherUnitGroup N i}
  one_mem' := by
    change ratioUnit (K := K) π hπ 1 ∈ higherUnitGroup N i
    rw [ratioUnit_one (K := K)]
    exact Subgroup.one_mem _
  mul_mem' := by
    intro σ τ hσ hτ
    change ratioUnit π hπ (σ.1 * τ.1) ∈ higherUnitGroup N i
    rw [ratioUnit_mul]
    exact Subgroup.mul_mem _ hσ (smulHigherUnit σ.1 _ hτ)
  inv_mem' := by
    intro σ hσ
    change ratioUnit π hπ σ.1⁻¹ ∈ higherUnitGroup N i
    have hinvsmul : (σ.1⁻¹ • ratioUnit π hπ σ.1)⁻¹ ∈
        higherUnitGroup N i :=
      Subgroup.inv_mem _ (smulHigherUnit σ.1⁻¹ _ hσ)
    have hmul := ratioUnit_mul π hπ σ.1⁻¹ σ.1
    have hmul' : 1 = ratioUnit π hπ σ.1⁻¹ *
        (σ.1⁻¹ • ratioUnit π hπ σ.1) := by
      simpa [ratioUnit_one (K := K)] using hmul
    have heq : ratioUnit π hπ σ.1⁻¹ =
        (σ.1⁻¹ • ratioUnit π hπ σ.1)⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul'.symm
    rwa [heq]

/-- The lower ramification groups decrease as the index increases. -/
theorem finiteRamificationGroup_antitone
    (π : 𝒪[N]) (hπ : Irreducible π) {i j : ℕ} (hij : i ≤ j) :
    finiteRamificationGroup (K := K) π hπ j ≤
      finiteRamificationGroup (K := K) π hπ i := by
  intro σ hσ
  exact Ideal.pow_le_pow_right hij hσ

/-- A unit is in the first higher unit subgroup exactly when its residue is one. -/
private theorem mem_higherUnitGroup_one_iff (u : 𝒪[N]ˣ) :
    u ∈ higherUnitGroup N 1 ↔ residueUnitsHom u = 1 := by
  constructor
  · intro hu
    change (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ 1 at hu
    apply Units.ext
    change IsLocalRing.residue 𝒪[N] (u : 𝒪[N]) = 1
    have hz : IsLocalRing.residue 𝒪[N] ((u : 𝒪[N]) - 1) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (by
        simpa only [pow_one] using hu)
    simpa only [map_sub, map_one, sub_eq_zero] using hz
  · intro hu
    have hu' := congrArg Units.val hu
    change IsLocalRing.residue 𝒪[N] (u : 𝒪[N]) = 1 at hu'
    change (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ 1
    rw [pow_one]
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    simpa only [map_sub, map_one, sub_eq_zero] using hu'

/-- For the chosen uniformizer, the first ramification subgroup is wild inertia. -/
theorem finiteRamificationGroup_one_eq_wild :
    finiteRamificationGroup
        (K := K) (chosenUniformizer (N := N))
        (chosenUniformizer_irreducible (N := N)) 1 =
      finiteWildInertia (K := K) (N := N) := by
  ext σ
  change ratioUnit (chosenUniformizer (N := N))
      (chosenUniformizer_irreducible (N := N)) σ.1 ∈ higherUnitGroup N 1 ↔
    finiteTameCharacter σ = 1
  rw [mem_higherUnitGroup_one_iff]
  rfl

/-- A power of the maximal ideal is generated by the corresponding power of any uniformizer. -/
private theorem maximalIdeal_pow_eq_span_uniformizer_pow
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ) :
    (IsLocalRing.maximalIdeal 𝒪[N]) ^ i = Ideal.span {π ^ i} := by
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]

/-- The coefficient of `π ^ i` in the difference `u - 1` for an `i`-th higher unit. -/
private noncomputable def ramificationUnitCoeff
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) : 𝒪[N] :=
  Classical.choose <| Ideal.mem_span_singleton.mp <| by
    change (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ i at hu
    rwa [maximalIdeal_pow_eq_span_uniformizer_pow π hπ i] at hu

/-- The coefficient of a higher unit reconstructs its difference from one. -/
private theorem ramificationUnitCoeff_spec
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) :
    (u : 𝒪[N]) - 1 = π ^ i * ramificationUnitCoeff π hπ i u hu :=
  Classical.choose_spec <| Ideal.mem_span_singleton.mp <| by
    change (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ i at hu
    rwa [maximalIdeal_pow_eq_span_uniformizer_pow π hπ i] at hu

/-- The coefficient in the uniformizer-power expansion is unique. -/
private theorem ramificationUnitCoeff_unique
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) (a : 𝒪[N])
    (ha : (u : 𝒪[N]) - 1 = π ^ i * a) :
    a = ramificationUnitCoeff π hπ i u hu := by
  exact mul_left_cancel₀ (pow_ne_zero i hπ.ne_zero)
    (ha.symm.trans (ramificationUnitCoeff_spec π hπ i u hu))

/-- The coefficient of a product of higher units satisfies the expected truncated product formula. -/
private theorem ramificationUnitCoeff_mul
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (u v : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i)
    (hv : v ∈ higherUnitGroup N i) :
    ramificationUnitCoeff π hπ i (u * v) (Subgroup.mul_mem _ hu hv) =
      ramificationUnitCoeff π hπ i u hu +
        ramificationUnitCoeff π hπ i v hv +
          π ^ i * (ramificationUnitCoeff π hπ i u hu *
            ramificationUnitCoeff π hπ i v hv) := by
  symm
  apply ramificationUnitCoeff_unique
  have huEq := ramificationUnitCoeff_spec π hπ i u hu
  have hvEq := ramificationUnitCoeff_spec π hπ i v hv
  rw [Units.val_mul]
  calc
    (u : 𝒪[N]) * (v : 𝒪[N]) - 1 =
        ((u : 𝒪[N]) - 1) + ((v : 𝒪[N]) - 1) +
          ((u : 𝒪[N]) - 1) * ((v : 𝒪[N]) - 1) := by ring
    _ = _ := by rw [huEq, hvEq]; ring

/-- Every positive power of a uniformizer lies in the maximal ideal. -/
private theorem uniformizer_pow_mem_maximalIdeal
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i) :
    π ^ i ∈ IsLocalRing.maximalIdeal 𝒪[N] := by
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  exact dvd_pow_self π (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hi))

/-- Reduction of the leading coefficient of a higher unit, viewed multiplicatively. -/
private noncomputable def ramificationGradedMap
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (_hi : 1 ≤ i)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) : Multiplicative 𝓀[N] :=
  Multiplicative.ofAdd
    (IsLocalRing.residue 𝒪[N] (ramificationUnitCoeff π hπ i u hu))

/-- The leading-coefficient map sends multiplication of higher units to residue-field addition. -/
private theorem ramificationGradedMap_mul
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i)
    (u v : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i)
    (hv : v ∈ higherUnitGroup N i) :
    ramificationGradedMap π hπ hi (u * v) (Subgroup.mul_mem _ hu hv) =
      ramificationGradedMap π hπ hi u hu *
        ramificationGradedMap π hπ hi v hv := by
  change IsLocalRing.residue 𝒪[N]
      (ramificationUnitCoeff π hπ i (u * v) (Subgroup.mul_mem _ hu hv)) =
    IsLocalRing.residue 𝒪[N] (ramificationUnitCoeff π hπ i u hu) +
      IsLocalRing.residue 𝒪[N] (ramificationUnitCoeff π hπ i v hv)
  rw [ramificationUnitCoeff_mul, map_add, map_add, map_mul, map_mul]
  have hzero : IsLocalRing.residue 𝒪[N] (π ^ i) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr
      (uniformizer_pow_mem_maximalIdeal π hπ hi)
  rw [hzero, zero_mul, add_zero]

/-- The leading coefficient vanishes exactly at the next higher unit subgroup. -/
private theorem ramificationGradedMap_eq_one_iff
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) :
    ramificationGradedMap π hπ hi u hu = 1 ↔
      u ∈ higherUnitGroup N (i + 1) := by
  change IsLocalRing.residue 𝒪[N]
      (ramificationUnitCoeff π hπ i u hu) = 0 ↔
    (u : 𝒪[N]) - 1 ∈ (IsLocalRing.maximalIdeal 𝒪[N]) ^ (i + 1)
  constructor
  · intro hzero
    have hmem : ramificationUnitCoeff π hπ i u hu ∈
        IsLocalRing.maximalIdeal 𝒪[N] :=
      (IsLocalRing.residue_eq_zero_iff _).mp hzero
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    have heq : (u : 𝒪[N]) - 1 = π ^ (i + 1) * b := calc
      (u : 𝒪[N]) - 1 =
          π ^ i * ramificationUnitCoeff π hπ i u hu :=
        ramificationUnitCoeff_spec π hπ i u hu
      _ = π ^ i * (π * b) := by rw [hb]
      _ = π ^ (i + 1) * b := by rw [pow_succ]; ring
    rw [maximalIdeal_pow_eq_span_uniformizer_pow π hπ (i + 1),
      Ideal.mem_span_singleton]
    exact ⟨b, heq⟩
  · intro hnext
    rw [maximalIdeal_pow_eq_span_uniformizer_pow π hπ (i + 1),
      Ideal.mem_span_singleton] at hnext
    obtain ⟨b, hb⟩ := hnext
    have heq : ramificationUnitCoeff π hπ i u hu = π * b := by
      apply mul_left_cancel₀ (pow_ne_zero i hπ.ne_zero)
      rw [← ramificationUnitCoeff_spec]
      calc
        (u : 𝒪[N]) - 1 = π ^ (i + 1) * b := hb
        _ = π ^ i * (π * b) := by rw [pow_succ]; ring
    rw [heq, map_mul]
    have hπzero : IsLocalRing.residue 𝒪[N] π = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (by
        simp [hπ.maximalIdeal_eq])
    rw [hπzero, zero_mul]

/-- The difference from one commutes with the Galois action on integral units. -/
private theorem smul_unit_sub_one
    (σ : N ≃ₐ[K] N) (u : 𝒪[N]ˣ) :
    (↑(σ • u) : 𝒪[N]) - 1 = σ • ((u : 𝒪[N]) - 1) := by
  let f := MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ
  rw [Units.coe_smul]
  have ha (x : 𝒪[N]) : f x = σ • x := by
    apply Subtype.ext
    rfl
  calc
    σ • (u : 𝒪[N]) - 1 = f (u : 𝒪[N]) - 1 := by rw [ha]
    _ = f (u : 𝒪[N]) - f 1 := by rw [map_one]
    _ = f ((u : 𝒪[N]) - 1) := (map_sub f (u : 𝒪[N]) 1).symm
    _ = σ • ((u : 𝒪[N]) - 1) := ha _

/-- The leading coefficient after Galois action is twisted by the uniformizer ratio. -/
private theorem ramificationUnitCoeff_smul
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (σ : N ≃ₐ[K] N) (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) :
    ramificationUnitCoeff π hπ i (σ • u) (smulHigherUnit σ u hu) =
      ratioUnit π hπ σ ^ i *
        (σ • ramificationUnitCoeff π hπ i u hu) := by
  symm
  apply ramificationUnitCoeff_unique
  let f := MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ
  have ha (x : 𝒪[N]) : f x = σ • x := by
    apply Subtype.ext
    rfl
  calc
    (↑(σ • u) : 𝒪[N]) - 1 = σ • ((u : 𝒪[N]) - 1) :=
      smul_unit_sub_one σ u
    _ = σ • (π ^ i * ramificationUnitCoeff π hπ i u hu) := by
      rw [ramificationUnitCoeff_spec]
    _ = (σ • π) ^ i *
        (σ • ramificationUnitCoeff π hπ i u hu) := by
      rw [← ha, ← ha, ← ha]
      rw [map_mul, map_pow]
    _ = (π * (ratioUnit π hπ σ : 𝒪[N])) ^ i *
        (σ • ramificationUnitCoeff π hπ i u hu) := by
      rw [ratioUnit_spec]
    _ = π ^ i *
        ((ratioUnit π hπ σ : 𝒪[N]) ^ i *
          (σ • ramificationUnitCoeff π hπ i u hu)) := by
      rw [mul_pow]
      ring

/-- At ramification level `i`, the leading-coefficient map is invariant under that ramification group. -/
private theorem ramificationGradedMap_smul
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i)
    (σ : finiteRamificationGroup (K := K) π hπ i)
    (u : 𝒪[N]ˣ) (hu : u ∈ higherUnitGroup N i) :
    ramificationGradedMap π hπ hi (σ.1.1 • u)
        (smulHigherUnit σ.1.1 u hu) =
      ramificationGradedMap π hπ hi u hu := by
  change IsLocalRing.residue 𝒪[N]
      (ramificationUnitCoeff π hπ i (σ.1.1 • u)
        (smulHigherUnit σ.1.1 u hu)) =
    IsLocalRing.residue 𝒪[N] (ramificationUnitCoeff π hπ i u hu)
  rw [ramificationUnitCoeff_smul, map_mul, map_pow]
  have hmem1 : ratioUnit π hπ σ.1.1 ∈ higherUnitGroup N 1 :=
    finiteRamificationGroup_antitone π hπ hi σ.2
  have hratioUnits := (mem_higherUnitGroup_one_iff
    (ratioUnit π hπ σ.1.1)).mp hmem1
  have hratio := congrArg Units.val hratioUnits
  change IsLocalRing.residue 𝒪[N] (ratioUnit π hπ σ.1.1 : 𝒪[N]) = 1 at hratio
  rw [hratio, one_pow, one_mul, inertia_fixes_residue σ.1]

/-- The leading-coefficient homomorphism from the `i`-th higher unit subgroup. -/
private noncomputable def higherUnitGradedHom
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i) :
    higherUnitGroup N i →* Multiplicative 𝓀[N] where
  toFun u := ramificationGradedMap π hπ hi u.1 u.2
  map_one' := by
    change ramificationGradedMap π hπ hi (1 : 𝒪[N]ˣ) _ = 1
    apply (ramificationGradedMap_eq_one_iff π hπ hi _ _).mpr
    exact Subgroup.one_mem _
  map_mul' u v := ramificationGradedMap_mul π hπ hi u.1 v.1 u.2 v.2

/-- The action of a Galois automorphism on an element of a higher unit subgroup. -/
private noncomputable def smulHigherUnitElement
    (σ : N ≃ₐ[K] N) {i : ℕ} (u : higherUnitGroup N i) :
    higherUnitGroup N i :=
  ⟨σ • u.1, smulHigherUnit σ u.1 u.2⟩

/-- The higher-unit graded homomorphism is invariant under the matching ramification group. -/
private theorem higherUnitGradedHom_smul
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i)
    (σ : finiteRamificationGroup (K := K) π hπ i)
    (u : higherUnitGroup N i) :
    higherUnitGradedHom π hπ hi (smulHigherUnitElement σ.1.1 u) =
      higherUnitGradedHom π hπ hi u :=
  ramificationGradedMap_smul π hπ hi σ u.1 u.2

/-- The uniformizer ratio of a ramification-group element as a higher unit. -/
private noncomputable def ramificationRatioHigherUnit
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (σ : finiteRamificationGroup (K := K) π hπ i) :
    higherUnitGroup N i :=
  ⟨ratioUnit π hπ σ.1.1, σ.2⟩

/-- The uniformizer ratio higher unit of the identity is one. -/
private theorem ramificationRatioHigherUnit_one
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ) :
    ramificationRatioHigherUnit (K := K) π hπ i 1 = 1 := by
  apply Subtype.ext
  exact ratioUnit_one (K := K) π hπ

/-- Uniformizer ratios satisfy the crossed-cocycle product formula inside higher units. -/
private theorem ramificationRatioHigherUnit_mul
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ)
    (σ τ : finiteRamificationGroup (K := K) π hπ i) :
    ramificationRatioHigherUnit π hπ i (σ * τ) =
      ramificationRatioHigherUnit π hπ i σ *
        smulHigherUnitElement σ.1.1 (ramificationRatioHigherUnit π hπ i τ) := by
  apply Subtype.ext
  exact ratioUnit_mul π hπ σ.1.1 τ.1.1

/-- The homomorphism from a positive ramification group to the additive residue group. -/
noncomputable def finiteRamificationGradedHom
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i) :
    finiteRamificationGroup (K := K) π hπ i →* Multiplicative 𝓀[N] where
  toFun σ := higherUnitGradedHom π hπ hi
    (ramificationRatioHigherUnit π hπ i σ)
  map_one' := by
    rw [ramificationRatioHigherUnit_one]
    exact map_one _
  map_mul' σ τ := by
    rw [ramificationRatioHigherUnit_mul, map_mul,
      higherUnitGradedHom_smul]

/-- The next ramification group regarded as a subgroup of the current one. -/
def finiteRamificationNextSubgroup
    (π : 𝒪[N]) (hπ : Irreducible π) (i : ℕ) :
    Subgroup (finiteRamificationGroup (K := K) π hπ i) :=
  (finiteRamificationGroup (K := K) π hπ (i + 1)).subgroupOf
    (finiteRamificationGroup (K := K) π hπ i)

/-- The kernel of the graded homomorphism is exactly the next ramification subgroup. -/
theorem finiteRamificationGradedHom_ker
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i) :
    (finiteRamificationGradedHom (K := K) π hπ hi).ker =
      finiteRamificationNextSubgroup (K := K) π hπ i := by
  ext σ
  change higherUnitGradedHom π hπ hi
      (ramificationRatioHigherUnit π hπ i σ) = 1 ↔
    ratioUnit π hπ σ.1.1 ∈ higherUnitGroup N (i + 1)
  exact ramificationGradedMap_eq_one_iff π hπ hi _ _

/-- An inertia automorphism fixing a uniformizer is the identity. -/
private theorem finiteInertia_eq_one_of_smul_uniformizer_eq
    (σ : finiteInertia (K := K) (N := N))
    (π : 𝒪[N]) (hπ : Irreducible π)
    (hfix : σ.1 • π = π) : σ = 1 := by
  let H : Subgroup (N ≃ₐ[K] N) :=
    MulAction.stabilizer (N ≃ₐ[K] N) (π : N)
  let E := IntermediateField.fixedField H
  letI : ValuativeRel E := fixedFieldValuativeRel H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension E N := hExt.1
  letI : ValuativeExtension K E := hExt.2
  haveI : IsNonarchimedeanLocalField E :=
    fixedField_isNonarchimedeanLocalField H
  let πEField : E := ⟨(π : N), by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (MulAction.mem_stabilizer_iff.mp hg)⟩
  have hπEint : πEField ∈ 𝒪[E] := by
    apply (Valuation.mem_integer_iff _ _).mpr
    have hrelE : πEField ≤ᵥ (1 : E) := by
      apply (ValuativeExtension.vle_iff_vle
        (A := E) (B := N) πEField 1).mp
      rw [Valuation.Compatible.vle_iff_le (v := valuation N)]
      change valuation N (π : N) ≤ valuation N 1
      simpa only [map_one] using
        (Valuation.mem_integer_iff _ _).mp π.2
    have hvalE :=
      (Valuation.Compatible.vle_iff_le
        (v := valuation E) πEField 1).mp hrelE
    simpa only [map_one] using hvalE
  let πE : 𝒪[E] := ⟨πEField, hπEint⟩
  have hπE0 : (πEField : E) ≠ 0 := by
    intro hzero
    have hNzero : (π : N) = 0 := by
      change (πEField : N) = 0
      exact congrArg Subtype.val hzero
    exact hπ.ne_zero (Subtype.ext hNzero)
  let uE : Eˣ := Units.mk0 (πEField : E) hπE0
  have hmap : Units.map (algebraMap E N).toMonoidHom uE =
      Units.mk0 (π : N) (by exact_mod_cast hπ.ne_zero) := by
    apply Units.ext
    rfl
  have hord := ordHom_map_eq_ramificationIdx (K := E) (E := N) uE
  rw [hmap, ordHom_irreducible hπ] at hord
  have hdivZ :
      (Ideal.ramificationIdx' (IsLocalRing.maximalIdeal 𝒪[E])
        (IsLocalRing.maximalIdeal 𝒪[N]) : ℤ) ∣ (1 : ℤ) := by
    refine ⟨-Multiplicative.toAdd (ordHom E uE), ?_⟩
    calc
      (1 : ℤ) = -(-1) := by norm_num
      _ = -((Ideal.ramificationIdx' (IsLocalRing.maximalIdeal 𝒪[E])
          (IsLocalRing.maximalIdeal 𝒪[N]) : ℤ) *
            Multiplicative.toAdd (ordHom E uE)) := congrArg Neg.neg hord
      _ = (Ideal.ramificationIdx' (IsLocalRing.maximalIdeal 𝒪[E])
          (IsLocalRing.maximalIdeal 𝒪[N]) : ℤ) *
            -Multiplicative.toAdd (ordHom E uE) := by ring
  have hram : Ideal.ramificationIdx' (IsLocalRing.maximalIdeal 𝒪[E])
      (IsLocalRing.maximalIdeal 𝒪[N]) = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact Int.ofNat_dvd.mp (by simpa using hdivZ)
  have hf : Ideal.inertiaDeg' (IsLocalRing.maximalIdeal 𝒪[E])
      (IsLocalRing.maximalIdeal 𝒪[N]) = Module.finrank 𝓀[E] 𝓀[N] := by
    rw [Ideal.inertiaDeg'_algebraMap]
    apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
    ext x
    rfl
  have hunram : IsUnramifiedLocalExt E N := by
    change Module.finrank 𝓀[E] 𝓀[N] = Module.finrank E N
    have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext E N
    rw [hram, hf, one_mul] at hfund
    exact hfund.symm
  have hgH : σ.1 ∈ H := by
    rw [MulAction.mem_stabilizer_iff]
    exact congrArg Subtype.val hfix
  let g : H := ⟨σ.1, hgH⟩
  let τ : N ≃ₐ[E] N := IntermediateField.subgroupEquivAlgEquiv H g
  have hτres : residueGalHom E N τ = 1 := by
    apply DFunLike.ext _ _
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsLocalRing.residue 𝒪[N] (σ.1 • x) =
      IsLocalRing.residue 𝒪[N] x
    exact inertia_fixes_residue σ x
  have hτone : τ = 1 :=
    residueGalHom_injective_of_unramified hunram (by simpa using hτres)
  have hgH_one : g = 1 :=
    (IntermediateField.subgroupEquivAlgEquiv H).injective (by
      simpa [τ] using hτone)
  apply Subtype.ext
  simpa [hgH, g] using congrArg Subtype.val hgH_one

/-- A nonzero integral element is excluded from some power of the maximal ideal. -/
private theorem exists_not_mem_maximalIdeal_pow {x : 𝒪[N]} (hx : x ≠ 0) :
    ∃ n : ℕ, x ∉ (IsLocalRing.maximalIdeal 𝒪[N]) ^ n := by
  by_contra hnone
  simp only [not_exists, not_not] at hnone
  have hall : x ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal 𝒪[N]) ^ n := by
    exact Ideal.mem_iInf.mpr hnone
  have hiInf := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal 𝒪[N])
      (IsLocalRing.maximalIdeal.isMaximal 𝒪[N]).ne_top
  rw [hiInf] at hall
  exact hx (by simpa using hall)

/-- Every nonidentity inertia element is excluded from some ramification group. -/
private theorem finiteRamificationGroup_separates
    (π : 𝒪[N]) (hπ : Irreducible π)
    (σ : finiteInertia (K := K) (N := N)) (hσ : σ ≠ 1) :
    ∃ n : ℕ, σ ∉ finiteRamificationGroup π hπ n := by
  have hratio : ratioUnit π hπ σ.1 ≠ 1 := by
    intro hratio
    apply hσ
    apply finiteInertia_eq_one_of_smul_uniformizer_eq σ π hπ
    rw [← ratioUnit_spec π hπ σ.1, hratio]
    simp
  have hsub : (ratioUnit π hπ σ.1 : 𝒪[N]) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by
      intro hval
      exact hratio (Units.ext hval))
  obtain ⟨n, hn⟩ := exists_not_mem_maximalIdeal_pow hsub
  refine ⟨n, ?_⟩
  intro hmem
  exact hn hmem

/-- The finite lower ramification filtration eventually reaches the trivial subgroup. -/
theorem finiteRamificationGroup_terminates
    (π : 𝒪[N]) (hπ : Irreducible π) :
    ∃ n : ℕ, finiteRamificationGroup (K := K) π hπ n = ⊥ := by
  letI : Fintype (finiteInertia (K := K) (N := N)) := Fintype.ofFinite _
  have hsep : ∀ σ : finiteInertia (K := K) (N := N),
      ∃ n : ℕ, σ ≠ 1 → σ ∉ finiteRamificationGroup π hπ n := by
    intro σ
    by_cases hσ : σ = 1
    · exact ⟨0, fun hne => (hne hσ).elim⟩
    · obtain ⟨n, hn⟩ := finiteRamificationGroup_separates π hπ σ hσ
      exact ⟨n, fun _ => hn⟩
  choose idx hidx using hsep
  let B := ∑ σ : finiteInertia (K := K) (N := N), idx σ
  refine ⟨B, (Subgroup.eq_bot_iff_forall _).mpr ?_⟩
  intro σ hσ
  by_contra hne
  have hle : idx σ ≤ B := by
    dsimp [B]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ σ)
  exact (hidx σ hne)
    (finiteRamificationGroup_antitone π hπ hle hσ)

/-- A group is a p-group when the kernel and range of a homomorphism are p-groups. -/
private theorem isPGroup_of_ker_range
    {G A : Type*} [Group G] [Group A] (p : ℕ) (f : G →* A)
    (hker : IsPGroup p f.ker) (hrange : IsPGroup p f.range) :
    IsPGroup p G := by
  intro g
  obtain ⟨k, hk⟩ := hrange ⟨f g, ⟨g, rfl⟩⟩
  have hgker : g ^ p ^ k ∈ f.ker := by
    change f (g ^ p ^ k) = 1
    rw [map_pow]
    exact congrArg Subtype.val hk
  obtain ⟨l, hl⟩ := hker ⟨g ^ p ^ k, hgker⟩
  refine ⟨k + l, ?_⟩
  have hl' : (g ^ p ^ k) ^ p ^ l = 1 := congrArg Subtype.val hl
  rw [← pow_mul, ← pow_add] at hl'
  exact hl'

/-- The multiplicative avatar of an additive group in characteristic `p` is a p-group. -/
private theorem multiplicative_isPGroup_of_charP
    (p : ℕ) [CharP 𝓀[N] p] : IsPGroup p (Multiplicative 𝓀[N]) := by
  intro x
  refine ⟨1, ?_⟩
  simp only [pow_one]
  apply_fun Multiplicative.toAdd
  change p • Multiplicative.toAdd x = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- The p-group property descends by one positive ramification level. -/
private theorem finiteRamificationGroup_isPGroup_of_succ
    (p : ℕ) [CharP 𝓀[N] p]
    (π : 𝒪[N]) (hπ : Irreducible π) {i : ℕ} (hi : 1 ≤ i)
    (hnext : IsPGroup p
      (finiteRamificationGroup (K := K) π hπ (i + 1))) :
    IsPGroup p (finiteRamificationGroup (K := K) π hπ i) := by
  let f := finiteRamificationGradedHom (K := K) π hπ hi
  apply isPGroup_of_ker_range p f
  · rw [finiteRamificationGradedHom_ker]
    exact hnext.of_equiv
      (Subgroup.subgroupOfEquivOfLe
        (finiteRamificationGroup_antitone π hπ (Nat.le_succ i))).symm
  · exact (multiplicative_isPGroup_of_charP (N := N) p).to_subgroup f.range

/-- The p-group property descends from any later positive ramification level. -/
private theorem finiteRamificationGroup_isPGroup_of_later
    (p : ℕ) [CharP 𝓀[N] p]
    (π : 𝒪[N]) (hπ : Irreducible π) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n)
    (hlater : IsPGroup p
      (finiteRamificationGroup (K := K) π hπ n)) :
    IsPGroup p (finiteRamificationGroup (K := K) π hπ i) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases heq : i = n + 1
      · subst i
        exact hlater
      · have hin' : i ≤ n := by omega
        have hn : 1 ≤ n := hi.trans hin'
        have hnP : IsPGroup p
            (finiteRamificationGroup (K := K) π hπ n) :=
          finiteRamificationGroup_isPGroup_of_succ p π hπ hn hlater
        exact ih hin' hnP

/-- A positive ramification group is a p-group if a later level is trivial. -/
private theorem finiteRamificationGroup_isPGroup_of_later_bot
    (p : ℕ) [CharP 𝓀[N] p]
    (π : 𝒪[N]) (hπ : Irreducible π) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n)
    (hbot : finiteRamificationGroup (K := K) π hπ n = ⊥) :
    IsPGroup p (finiteRamificationGroup (K := K) π hπ i) := by
  apply finiteRamificationGroup_isPGroup_of_later p π hπ hi hin
  rw [hbot]
  exact IsPGroup.of_bot

/-- Wild inertia is a p-group in the characteristic of the residue field. -/
theorem finiteWildInertia_isPGroup
    (p : ℕ) [CharP 𝓀[N] p] :
    IsPGroup p (finiteWildInertia (K := K) (N := N)) := by
  let π := chosenUniformizer (N := N)
  let hπ := chosenUniformizer_irreducible (N := N)
  obtain ⟨n, hn⟩ := finiteRamificationGroup_terminates (K := K) π hπ
  have hnsucc : finiteRamificationGroup (K := K) π hπ (n + 1) = ⊥ := by
    apply le_antisymm
    · rw [← hn]
      exact finiteRamificationGroup_antitone π hπ (Nat.le_succ n)
    · exact bot_le
  have hP : IsPGroup p
      (finiteRamificationGroup (K := K) π hπ 1) :=
    finiteRamificationGroup_isPGroup_of_later_bot p π hπ
      (i := 1) (n := n + 1) (by simp) (by omega) hnsucc
  rwa [finiteRamificationGroup_one_eq_wild] at hP

end LocalFieldBasics
