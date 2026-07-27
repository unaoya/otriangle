import Otriangle.LFB.GaloisAction.FrobeniusTame
import Otriangle.LFB.GaloisAction.ResidueComponent
import Otriangle.LFB.LocalField.ResidueCharacteristic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Topology.Instances.ZMod

/-!
# Frobenius exponents on ambient roots of unity

This file constructs the root-of-unity part of the absolute residue Galois map without exposing
canonical unramified-layer carriers in any public statement.  Positive residue degrees index the
ambient groups `μ_(q^n-1)` inside `AlgebraicClosure k`; inertia triviality is obtained from the
landed reduction-injectivity theorem for prime-to-residue-characteristic roots.

## Main results

* `LocalFieldBasics.ambientRootsOfUnityCyclic`: the ambient root group is cyclic of order
  `q^n - 1`.
* `LocalFieldBasics.galoisActsOnRootsOfUnity`: the absolute Galois action on that group.
* `LocalFieldBasics.ambientRootsOfUnity_order_coprime`: its order is prime to the P-adic residue
  characteristic.
* `LocalFieldBasics.inertia_fixes_ambientRootsOfUnity`: landed P-adic inertia fixes the group
  pointwise.
-/

open ValuativeRel CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Positive degrees indexing the ambient root-of-unity exponent system. -/
@[ext]
structure ResidueDegree where
  /-- The positive natural degree. -/
  val : ℕ
  /-- The degree is nonzero. -/
  ne_zero : val ≠ 0

/-- Residue degrees are ordered by divisibility, matching the inverse-system transitions. -/
instance : PartialOrder ResidueDegree where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := by
    ext
    exact Nat.dvd_antisymm hab hba

variable {k : Type*} [Field k] [ValuativeRel k]
  [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- The natural number `q^n - 1` is nonzero in the local field. -/
private theorem residueRootOrder_neZero_cast (n : ResidueDegree) :
    NeZero ((Nat.card 𝓀[k] ^ n.val - 1 : ℕ) : k) := by
  constructor
  intro hm
  have hq : 1 < Nat.card 𝓀[k] :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hle : 1 ≤ Nat.card 𝓀[k] ^ n.val :=
    (one_lt_pow₀ hq n.ne_zero).le
  have hq0 : (Nat.card 𝓀[k] : 𝓀[k]) = 0 := by
    letI : Fintype 𝓀[k] := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero 𝓀[k]
  have hmres : ((Nat.card 𝓀[k] ^ n.val - 1 : ℕ) : 𝓀[k]) ≠ 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, hq0, zero_pow n.ne_zero, zero_sub]
    simp
  apply hmres
  have hmO : ((Nat.card 𝓀[k] ^ n.val - 1 : ℕ) : 𝒪[k]) = 0 := by
    apply Subtype.ext
    simpa using hm
  rw [← map_natCast (IsLocalRing.residue 𝒪[k])
    (Nat.card 𝓀[k] ^ n.val - 1), hmO, map_zero]

/-- The ambient group of `(q^n-1)`-st roots of unity is cyclic and has order `q^n-1`. -/
theorem ambientRootsOfUnityCyclic (n : ResidueDegree) :
    IsCyclic
        (rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) ∧
      Nat.card
          (rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) =
        Nat.card 𝓀[k] ^ n.val - 1 := by
  have hq : 1 < Nat.card 𝓀[k] :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hm : Nat.card 𝓀[k] ^ n.val - 1 ≠ 0 := by
    have hp : 1 < Nat.card 𝓀[k] ^ n.val := one_lt_pow₀ hq n.ne_zero
    omega
  letI : NeZero (Nat.card 𝓀[k] ^ n.val - 1) := ⟨hm⟩
  letI : NeZero ((Nat.card 𝓀[k] ^ n.val - 1 : ℕ) : k) :=
    residueRootOrder_neZero_cast n
  letI : HasEnoughRootsOfUnity (AlgebraicClosure k)
      (Nat.card 𝓀[k] ^ n.val - 1) := inferInstance
  constructor
  · infer_instance
  · exact HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _

/-- Restriction of one ambient algebra automorphism to the root-of-unity subgroup. -/
private noncomputable def rootsOfUnityAut (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    MulAut (rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) where
  toFun ζ := ⟨Units.map σ.toRingEquiv.toMonoidHom ζ, by
    change (Units.map σ.toRingEquiv.toMonoidHom ζ) ^
      (Nat.card 𝓀[k] ^ n.val - 1) = 1
    rw [← map_pow, ζ.property, map_one]⟩
  invFun ζ := ⟨Units.map σ.symm.toRingEquiv.toMonoidHom ζ, by
    change (Units.map σ.symm.toRingEquiv.toMonoidHom ζ) ^
      (Nat.card 𝓀[k] ^ n.val - 1) = 1
    rw [← map_pow, ζ.property, map_one]⟩
  left_inv ζ := by
    apply Subtype.ext
    ext
    exact σ.symm_apply_apply ζ.val.val
  right_inv ζ := by
    apply Subtype.ext
    ext
    exact σ.apply_symm_apply ζ.val.val
  map_mul' ζ ξ := by
    apply Subtype.ext
    exact map_mul (Units.map σ.toRingEquiv.toMonoidHom)
      (ζ : (AlgebraicClosure k)ˣ) (ξ : (AlgebraicClosure k)ˣ)

/-- Absolute Galois action on the fixed ambient group `μ_(q^n-1)`. -/
noncomputable def galoisActsOnRootsOfUnity (n : ResidueDegree) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      MulAut (rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) where
  toFun := rootsOfUnityAut n
  map_one' := by
    ext ζ
    rfl
  map_mul' σ τ := by
    ext ζ
    rfl

/-- The restricted root action is the literal action of the ambient automorphism on units. -/
theorem galoisActsOnRootsOfUnity_apply (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) :
    ((galoisActsOnRootsOfUnity (k := k) n σ ζ :
        rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) :
          (AlgebraicClosure k)ˣ) =
      Units.map σ.toRingEquiv.toMonoidHom (ζ : (AlgebraicClosure k)ˣ) := by
  rfl

/-- The order `q^n-1` is prime to the residue-field cardinality `q`. -/
private theorem residueRootOrder_coprime_card (n : ResidueDegree) :
    Nat.Coprime (Nat.card 𝓀[k] ^ n.val - 1) (Nat.card 𝓀[k]) := by
  have hq : 1 < Nat.card 𝓀[k] :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hle : 1 ≤ Nat.card 𝓀[k] ^ n.val :=
    (one_lt_pow₀ hq n.ne_zero).le
  have hsuble : Nat.card 𝓀[k] ^ n.val - 1 ≤
      Nat.card 𝓀[k] ^ n.val := Nat.sub_le _ _
  have hd : Nat.card 𝓀[k] ^ n.val -
      (Nat.card 𝓀[k] ^ n.val - 1) = 1 := by omega
  have hfull : Nat.Coprime (Nat.card 𝓀[k] ^ n.val - 1)
      (Nat.card 𝓀[k] ^ n.val) := by
    have hsym : Nat.Coprime (Nat.card 𝓀[k] ^ n.val)
        (Nat.card 𝓀[k] ^ n.val - 1) := by
      rw [← Nat.coprime_sub_self_left hsuble, hd]
      exact Nat.coprime_one_left _
    exact hsym.symm
  exact hfull.of_dvd dvd_rfl (dvd_pow_self _ n.ne_zero)

/-- In a finite P-adic extension, the order `q^n-1` is prime to `p`. -/
theorem ambientRootsOfUnity_order_coprime
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ResidueDegree) :
    Nat.Coprime p (Nat.card 𝓀[k] ^ n.val - 1) := by
  letI : CharP 𝓀[k] p := residueCharP p
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  obtain ⟨e, -, he⟩ := FiniteField.card (K := 𝓀[k]) p
  have hpq : p ∣ Nat.card 𝓀[k] := by
    rw [Nat.card_eq_fintype_card, he]
    exact dvd_pow_self p e.ne_zero
  exact ((residueRootOrder_coprime_card (k := k) n).of_dvd dvd_rfl hpq).symm

/-- Landed P-adic inertia fixes every ambient `(q^n-1)`-st root of unity. -/
theorem inertia_fixes_ambientRootsOfUnity
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : σ ∈ (LocalFieldBasics.toGal p k).range)
    (ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) :
    galoisActsOnRootsOfUnity (k := k) n σ ζ = ζ := by
  obtain ⟨x, rfl⟩ := hσ
  apply Subtype.ext
  apply Units.ext
  apply inertia_fixes_rootOfUnity p k x (residueRootOrder_coprime_card (k := k) n)
  have hζ := congrArg
    (fun u : (AlgebraicClosure k)ˣ ↦ (u : AlgebraicClosure k)) ζ.property
  simpa using hζ

/-! ## Finite residue-field Frobenius coordinates -/

/-- Arithmetic Frobenius generates the Galois group of a finite-field extension. -/
private theorem finiteField_frobenius_mem_zpowers
    {κ E : Type*} [Field κ] [Fintype κ] [Field E] [Finite E] [Algebra κ E]
    (σ : E ≃ₐ[κ] E) :
    σ ∈ Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic κ E) := by
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ E).2 σ
  refine ⟨(i.1 : ℤ), ?_⟩
  change FiniteField.frobeniusAlgEquivOfAlgebraic κ E ^ (i.1 : ℤ) = σ
  rw [zpow_natCast]
  exact hi

section FiniteResidueExponent

variable {κ E : Type*} [Field κ] [Fintype κ] [Field E] [Finite E]
  [Algebra κ E] [FiniteDimensional κ E] [IsGalois κ E]

/-- Arithmetic Frobenius identifies a finite residue Galois group with the additive cyclic group
of order `[E : κ]`, written multiplicatively. -/
noncomputable def finiteResidueGalZMod :
    (E ≃ₐ[κ] E) ≃* Multiplicative (ZMod (Module.finrank κ E)) :=
  (zmodMulEquivOfGenerator
    (fun σ => finiteField_frobenius_mem_zpowers σ)
    (IsGalois.card_aut_eq_finrank κ E)).symm

/-- The finite-field coordinate equivalence sends arithmetic Frobenius to exponent one. -/
theorem finiteResidueGalZMod_frobenius :
    finiteResidueGalZMod (κ := κ) (E := E)
        (FiniteField.frobeniusAlgEquivOfAlgebraic κ E) =
      Multiplicative.ofAdd (1 : ZMod (Module.finrank κ E)) := by
  exact zmodMulEquivOfGenerator_symm_apply_generator
    (fun σ : E ≃ₐ[κ] E => finiteField_frobenius_mem_zpowers σ)
    (IsGalois.card_aut_eq_finrank κ E)

end FiniteResidueExponent

/-- Restriction carries arithmetic Frobenius on a finite overfield to arithmetic Frobenius on the
intermediate finite field. -/
private theorem restrictNormal_frobeniusAlgEquivOfAlgebraic
    {κ E M : Type*} [Field κ] [Fintype κ]
    [Field E] [Algebra κ E] [IsGalois κ E]
    [Field M] [Algebra κ M] [Algebra E M] [IsScalarTower κ E M]
    [IsGalois κ M] :
    (AlgEquiv.restrictNormalHom E)
        (FiniteField.frobeniusAlgEquivOfAlgebraic κ M) =
      FiniteField.frobeniusAlgEquivOfAlgebraic κ E := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E M).injective
  calc
    algebraMap E M
        (((AlgEquiv.restrictNormalHom E)
          (FiniteField.frobeniusAlgEquivOfAlgebraic κ M)) x) =
        FiniteField.frobeniusAlgEquivOfAlgebraic κ M (algebraMap E M x) :=
      AlgEquiv.restrictNormal_commutes
        (FiniteField.frobeniusAlgEquivOfAlgebraic κ M) E x
    _ = (algebraMap E M x) ^ Fintype.card κ := rfl
    _ = algebraMap E M (x ^ Fintype.card κ) := (map_pow _ x _).symm
    _ = algebraMap E M (FiniteField.frobeniusAlgEquivOfAlgebraic κ E x) := rfl

section FiniteResidueExponent

variable {κ E : Type*} [Field κ] [Fintype κ] [Field E] [Finite E]
  [Algebra κ E] [FiniteDimensional κ E] [IsGalois κ E]

variable {M : Type*} [Field M] [Finite M]
  [Algebra κ M] [Algebra E M] [IsScalarTower κ E M]
  [FiniteDimensional κ M]
  [IsGalois κ M]

/-- Frobenius exponent coordinates commute with normal restriction in a finite-field tower. -/
theorem finiteResidueGalZMod_restrict
    (hdiv : Module.finrank κ E ∣ Module.finrank κ M)
    (σ : M ≃ₐ[κ] M) :
    ZMod.castHom hdiv (ZMod (Module.finrank κ E))
        (Multiplicative.toAdd (finiteResidueGalZMod (κ := κ) (E := M) σ)) =
      Multiplicative.toAdd
        (finiteResidueGalZMod (κ := κ) (E := E)
          ((AlgEquiv.restrictNormalHom E) σ)) := by
  obtain ⟨i, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ M).2 σ
  dsimp only
  rw [map_pow (AlgEquiv.restrictNormalHom E),
    restrictNormal_frobeniusAlgEquivOfAlgebraic]
  rw [show finiteResidueGalZMod (κ := κ) (E := M)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic κ M) ^ i.1) =
        (finiteResidueGalZMod (κ := κ) (E := M)
          (FiniteField.frobeniusAlgEquivOfAlgebraic κ M)) ^ i.1 by
      exact map_pow _ _ _,
    show finiteResidueGalZMod (κ := κ) (E := E)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic κ E) ^ i.1) =
        (finiteResidueGalZMod (κ := κ) (E := E)
          (FiniteField.frobeniusAlgEquivOfAlgebraic κ E)) ^ i.1 by
      exact map_pow _ _ _,
    finiteResidueGalZMod_frobenius (κ := κ) (E := M),
    finiteResidueGalZMod_frobenius (κ := κ) (E := E)]
  simp

end FiniteResidueExponent

/-! ## Continuous Frobenius exponents on ambient roots -/

/-- The internal canonical-layer index corresponding to an ambient residue degree. -/
private def residueCanonicalDegree (n : ResidueDegree) : CanonicalUnramifiedDegree :=
  ⟨n.val, n.ne_zero⟩

/-- The finite residue-field construction, transported to the prescribed positive degree. -/
private noncomputable def residueExponentHom (n : ResidueDegree) :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (Multiplicative (ZMod n.val)) := by
  let d := residueCanonicalDegree n
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  have hdeg : Module.finrank 𝓀[k] 𝓀[U] = n.val :=
    (canonicalUnramifiedLayer_package (k := k) d).unramified.trans
      (canonicalUnramifiedLayer_package (k := k) d).finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let transport : Multiplicative (ZMod (Module.finrank 𝓀[k] 𝓀[U])) ≃*
      Multiplicative (ZMod n.val) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hdeg).toAddEquiv
  let post : (U ≃ₐ[k] U) →* Multiplicative (ZMod n.val) :=
    transport.toMonoidHom.comp
      ((finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])).toMonoidHom.comp
        (residueGalHom k U))
  exact
    { toMonoidHom := post.comp (AlgEquiv.restrictNormalHom U)
      continuous_toFun := (continuous_of_discreteTopology : Continuous post).comp
        (InfiniteGalois.restrictNormalHom_continuous
          (k := k) (K := AlgebraicClosure k)
          (canonicalUnramifiedLayer (k := k) d.val)) }

/-- A finite-field automorphism is the Frobenius power selected by its cyclic coordinate. -/
private theorem finiteResidueGalZMod_action
    {κ E : Type*} [Field κ] [Fintype κ] [Field E] [Finite E]
    [Algebra κ E] [FiniteDimensional κ E] [IsGalois κ E]
    (τ : E ≃ₐ[κ] E) (x : E) :
    τ x = x ^ (Nat.card κ ^
      (Multiplicative.toAdd (finiteResidueGalZMod (κ := κ) (E := E) τ)).val) := by
  letI : NeZero (Module.finrank κ E) := ⟨Module.finrank_pos.ne'⟩
  let e : ZMod (Module.finrank κ E) :=
    Multiplicative.toAdd (finiteResidueGalZMod (κ := κ) (E := E) τ)
  change τ x = x ^ (Nat.card κ ^ e.val)
  have hτ : τ = (FiniteField.frobeniusAlgEquivOfAlgebraic κ E) ^ e.val := by
    apply (finiteResidueGalZMod (κ := κ) (E := E)).injective
    rw [map_pow, finiteResidueGalZMod_frobenius]
    change Multiplicative.ofAdd e = (Multiplicative.ofAdd (1 : ZMod _) ^ e.val)
    apply Multiplicative.toAdd.injective
    simp
  rw [hτ]
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [pow_iterate, Nat.card_eq_fintype_card]

/-- A positive root of unity in a nonarchimedean local field lies in its integer ring. -/
private theorem rootOfUnity_mem_integer
    {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {x : L} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : x ∈ 𝒪[L] := by
  rw [Valuation.mem_integer_iff]
  apply (pow_le_one_iff_of_nonneg bot_le hm.ne').mp
  rw [← map_pow, hx, map_one]

/-- Reduction is injective at one on roots whose order is nonzero in the residue field. -/
private theorem residueEqOne_of_pow_eq_one_of_sub_mem
    {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {m : ℕ} (hmres : (m : 𝓀[L]) ≠ 0) {z : ↥𝒪[L]} (hz : z ^ m = 1)
    (hred : z - 1 ∈ IsLocalRing.maximalIdeal ↥𝒪[L]) : z = 1 := by
  by_contra hne
  have hsum0 : (∑ i ∈ Finset.range m, z ^ i) = 0 := by
    have h := geom_sum_mul z m
    rw [hz, sub_self] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' (sub_ne_zero.mpr hne)
  apply hmres
  have hmk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥𝒪[L]) z = 1 := by
    rw [← map_one (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥𝒪[L])),
      Ideal.Quotient.eq]
    exact hred
  have h := congrArg
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥𝒪[L])) hsum0
  rw [map_sum, map_zero] at h
  simp only [map_pow, hmk, one_pow] at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal ↥𝒪[L]) (m : ↥𝒪[L]) = 0
  simpa only [map_natCast] using h

/-- Equal reductions identify two roots whose common order is nonzero in the residue field. -/
private theorem eq_of_pow_eq_one_of_residue_eq
    {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {m : ℕ} (hm0 : 0 < m) (hmres : (m : 𝓀[L]) ≠ 0)
    {x y : L} (hx : x ^ m = 1) (hy : y ^ m = 1)
    (hxmem : x ∈ 𝒪[L]) (hymem : y ∈ 𝒪[L])
    (hred : IsLocalRing.residue ↥𝒪[L] ⟨x, hxmem⟩ =
      IsLocalRing.residue ↥𝒪[L] ⟨y, hymem⟩) : x = y := by
  have hy0 : y ≠ 0 := by
    intro h
    exact one_ne_zero (by rw [← hy, h, zero_pow hm0.ne'])
  let xO : ↥𝒪[L] := ⟨x, hxmem⟩
  let yO : ↥𝒪[L] := ⟨y, hymem⟩
  have hym1 : yO * yO ^ (m - 1) = 1 := by
    apply Subtype.ext
    change y * y ^ (m - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hm0]
    exact hy
  let w : ↥𝒪[L] := xO * yO ^ (m - 1)
  have hwpow : w ^ m = 1 := by
    apply Subtype.ext
    change (x * y ^ (m - 1)) ^ m = 1
    rw [mul_pow, ← pow_mul, mul_comm (m - 1) m, pow_mul, hy, one_pow, mul_one, hx]
  have hxy : xO - yO ∈ IsLocalRing.maximalIdeal ↥𝒪[L] :=
    Ideal.Quotient.eq.mp hred
  have hwred : w - 1 ∈ IsLocalRing.maximalIdeal ↥𝒪[L] := by
    have heq : w - 1 = (xO - yO) * yO ^ (m - 1) := by
      rw [sub_mul, hym1]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hxy
  have hw1 : w = 1 := residueEqOne_of_pow_eq_one_of_sub_mem hmres hwpow hwred
  have hcancel : x * y ^ (m - 1) = y * y ^ (m - 1) := by
    have hl := congrArg Subtype.val hw1
    have hr := congrArg Subtype.val hym1
    exact hl.trans hr.symm
  exact mul_right_cancel₀ (pow_ne_zero _ hy0) hcancel

/-- The internally constructed exponent gives the ambient root action. -/
private theorem residueExponentHom_action_spec (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) :
    galoisActsOnRootsOfUnity (k := k) n σ ζ =
      ζ ^ (Nat.card 𝓀[k] ^
        (Multiplicative.toAdd (residueExponentHom (k := k) n σ)).val) := by
  let d := residueCanonicalDegree n
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let m := Nat.card 𝓀[k] ^ n.val - 1
  have hm0 : 0 < m := by
    dsimp [m]
    have hq : 1 < Nat.card 𝓀[k] :=
      Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hp : 1 < Nat.card 𝓀[k] ^ n.val := one_lt_pow₀ hq n.ne_zero
    omega
  have hzpow : (ζ.val.val : AlgebraicClosure k) ^ m = 1 := by
    simpa [m] using congrArg Units.val ζ.property
  have hzUmem : (ζ.val.val : AlgebraicClosure k) ∈
      canonicalUnramifiedLayer (k := k) d.val := by
    rw [canonicalUnramifiedLayer]
    exact IntermediateField.subset_adjoin k
      {z : AlgebraicClosure k | z ^ (Nat.card 𝓀[k] ^ d.val - 1) = 1} (by
      simpa [d, residueCanonicalDegree, m] using hzpow)
  let zU : U := ⟨ζ.val.val, hzUmem⟩
  let τU : U ≃ₐ[k] U := (AlgEquiv.restrictNormalHom U) σ
  have hdeg : Module.finrank 𝓀[k] 𝓀[U] = n.val :=
    (canonicalUnramifiedLayer_package (k := k) d).unramified.trans
      (canonicalUnramifiedLayer_package (k := k) d).finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let τres : 𝓀[U] ≃ₐ[𝓀[k]] 𝓀[U] := residueGalHom k U τU
  let e0 : ZMod (Module.finrank 𝓀[k] 𝓀[U]) :=
    Multiplicative.toAdd
      (finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U]) τres)
  let e : ZMod n.val :=
    Multiplicative.toAdd (residueExponentHom (k := k) n σ)
  have heval : e.val = e0.val := by
    change (ZMod.ringEquivCongr hdeg e0).val = e0.val
    exact ZMod.ringEquivCongr_val hdeg e0
  have hzmem : zU ∈ 𝒪[U] := rootOfUnity_mem_integer hm0 (by
    apply Subtype.ext
    exact hzpow)
  have htargetpow : (zU ^ (Nat.card 𝓀[k] ^ e.val)) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hz : zU ^ m = 1 := Subtype.ext hzpow
    rw [hz, one_pow]
  have htargetmem : zU ^ (Nat.card 𝓀[k] ^ e.val) ∈ 𝒪[U] :=
    rootOfUnity_mem_integer hm0 htargetpow
  have hq0 : (Nat.card 𝓀[k] : 𝓀[U]) = 0 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [map_natCast, map_zero] using
      congrArg (algebraMap 𝓀[k] 𝓀[U]) (FiniteField.cast_card_eq_zero 𝓀[k])
  have hmres : (m : 𝓀[U]) ≠ 0 := by
    change ((Nat.card 𝓀[k] ^ n.val - 1 : ℕ) : 𝓀[U]) ≠ 0
    have hle : 1 ≤ Nat.card 𝓀[k] ^ n.val :=
      (one_lt_pow₀ (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) n.ne_zero).le
    rw [Nat.cast_sub hle, Nat.cast_pow, hq0, zero_pow n.ne_zero, zero_sub]
    rw [Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
  have hτpow : (τU zU) ^ m = 1 := by
    rw [← map_pow τU, show zU ^ m = 1 from Subtype.ext hzpow, map_one]
  have hτmem : τU zU ∈ 𝒪[U] := rootOfUnity_mem_integer hm0 hτpow
  have hU : τU zU = zU ^ (Nat.card 𝓀[k] ^ e.val) := by
    refine eq_of_pow_eq_one_of_residue_eq hm0 hmres hτpow htargetpow
      hτmem htargetmem ?_
    let zO : ↥𝒪[U] := ⟨zU, hzmem⟩
    change τres (IsLocalRing.residue ↥𝒪[U] zO) =
      IsLocalRing.residue ↥𝒪[U] (zO ^ (Nat.card 𝓀[k] ^ e.val))
    rw [heval, map_pow]
    exact finiteResidueGalZMod_action τres (IsLocalRing.residue ↥𝒪[U] zO)
  apply Subtype.ext
  apply Units.ext
  change σ ζ.val.val = ζ.val.val ^ (Nat.card 𝓀[k] ^ e.val)
  exact (AlgEquiv.restrictNormal_commutes σ U zU).symm.trans
    (congrArg (algebraMap U (AlgebraicClosure k)) hU)

/-- The internally constructed exponent vanishes on the landed inertia image. -/
private theorem residueExponentHom_eq_zero_of_mem_inertia
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : σ ∈ (LocalFieldBasics.toGal p k).range) :
    Multiplicative.toAdd (residueExponentHom (k := k) n σ) = 0 := by
  obtain ⟨x, rfl⟩ := hσ
  let d := residueCanonicalDegree n
  let U := ↥(canonicalUnramifiedLayer (k := k) d.val)
  let τU : U ≃ₐ[k] U :=
    (AlgEquiv.restrictNormalHom U) (LocalFieldBasics.toGal p k x)
  have hq : 1 < Nat.card 𝓀[k] :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hm0 : 0 < Nat.card 𝓀[k] ^ n.val - 1 := by
    have hp : 1 < Nat.card 𝓀[k] ^ n.val := one_lt_pow₀ hq n.ne_zero
    omega
  have hm0d : 0 < Nat.card 𝓀[k] ^ d.val - 1 := by
    simpa [d, residueCanonicalDegree] using hm0
  have hfix : ∀ z : AlgebraicClosure k,
      z ∈ canonicalUnramifiedLayer (k := k) d.val →
        LocalFieldBasics.toGal p k x z = z := by
    intro z hzmem
    rw [canonicalUnramifiedLayer] at hzmem
    induction hzmem using IntermediateField.adjoin_induction with
    | mem y hy =>
      have hy0 : y ≠ 0 := by
        intro h
        exact one_ne_zero (by rw [← hy, h, zero_pow hm0d.ne'])
      let ζ : rootsOfUnity (Nat.card 𝓀[k] ^ d.val - 1) (AlgebraicClosure k) :=
        ⟨Units.mk0 y hy0, by
          apply Units.ext
          exact hy⟩
      have hζ := inertia_fixes_ambientRootsOfUnity p
        ⟨d.val, d.ne_zero⟩ (LocalFieldBasics.toGal p k x) ⟨x, rfl⟩ ζ
      exact congrArg (fun u ↦ u.val.val) hζ
    | algebraMap a =>
      exact (LocalFieldBasics.toGal p k x).commutes a
    | add a b _ _ ha hb =>
      rw [map_add, ha, hb]
    | inv a _ ha =>
      rw [map_inv₀, ha]
    | mul a b _ _ ha hb =>
      rw [map_mul, ha, hb]
  have hτU : τU = 1 := by
    ext z
    change (τU z).val = z.val
    exact (AlgEquiv.restrictNormal_commutes
      (LocalFieldBasics.toGal p k x) U z).trans (hfix z z.property)
  have hdeg : Module.finrank 𝓀[k] 𝓀[U] = n.val :=
    (canonicalUnramifiedLayer_package (k := k) d).unramified.trans
      (canonicalUnramifiedLayer_package (k := k) d).finrank_eq
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let transport : Multiplicative (ZMod (Module.finrank 𝓀[k] 𝓀[U])) ≃*
      Multiplicative (ZMod n.val) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr hdeg).toAddEquiv
  let post : (U ≃ₐ[k] U) →* Multiplicative (ZMod n.val) :=
    transport.toMonoidHom.comp
      ((finiteResidueGalZMod (κ := 𝓀[k]) (E := 𝓀[U])).toMonoidHom.comp
        (residueGalHom k U))
  have hhom : (residueExponentHom (k := k) n).toMonoidHom =
      post.comp (AlgEquiv.restrictNormalHom U) := by
    rfl
  apply Multiplicative.toAdd.injective
  change (residueExponentHom (k := k) n).toMonoidHom
    (LocalFieldBasics.toGal p k x) = 1
  rw [hhom, MonoidHom.comp_apply, show
    (AlgEquiv.restrictNormalHom U) (LocalFieldBasics.toGal p k x) = 1 from hτU,
    map_one]

/-- Certified ambient Frobenius-exponent data with explicit P-adic inertia normalization. -/
structure ResidueExponentData (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ResidueDegree) where
  /-- The continuous Frobenius exponent, with addition written multiplicatively. -/
  hom : ContinuousMonoidHom
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (Multiplicative (ZMod n.val))
  /-- The exponent describes the action on every ambient root in `μ_(q^n-1)`. -/
  action_spec : ∀ (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)),
    galoisActsOnRootsOfUnity (k := k) n σ ζ =
      ζ ^ (Nat.card 𝓀[k] ^ (Multiplicative.toAdd (hom σ)).val)
  /-- Every element of the landed P-adic inertia image has exponent zero. -/
  inertia_trivial : ∀ (p : ℕ) [Fact p.Prime]
      [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
      [ValuativeExtension ℚ_[p] k]
      (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
    σ ∈ (LocalFieldBasics.toGal p k).range →
      Multiplicative.toAdd (hom σ) = 0

/-- Construction of the certified Frobenius exponent data. -/
noncomputable def residueExponentData (n : ResidueDegree) :
    ResidueExponentData k n where
  hom := residueExponentHom n
  action_spec := residueExponentHom_action_spec n
  inertia_trivial := by
    intro p _ _ _ _ σ hσ
    exact residueExponentHom_eq_zero_of_mem_inertia p n σ hσ

/-- Continuous residue Frobenius exponent modulo a positive degree. -/
noncomputable def residueExponentMap (n : ResidueDegree) :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (Multiplicative (ZMod n.val)) :=
  (residueExponentData (k := k) n).hom

/-- The residue exponent gives the normalized power action on every ambient root. -/
theorem residueExponentMap_spec (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k)) :
    galoisActsOnRootsOfUnity (k := k) n σ ζ =
      ζ ^ (Nat.card 𝓀[k] ^
        (Multiplicative.toAdd (residueExponentMap (k := k) n σ)).val) :=
  (residueExponentData (k := k) n).action_spec σ ζ

/-- The residue exponent of an element in the landed P-adic inertia image is zero. -/
theorem residueExponentMap_eq_zero_of_mem_inertia
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : σ ∈ (LocalFieldBasics.toGal p k).range) :
    Multiplicative.toAdd (residueExponentMap (k := k) n σ) = 0 :=
  (residueExponentData (k := k) n).inertia_trivial p σ hσ

/-! ## Arithmetic compatibility of ambient power actions -/

/-- A base at least two is coprime to one less than any positive power of that base. -/
private theorem coprime_base_pow_sub_one (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) :
    Nat.Coprime q (q ^ m - 1) := by
  have hqm : 1 < q ^ m := one_lt_pow₀ (by omega) hm.ne'
  have hle : 1 ≤ q ^ m := hqm.le
  have hsuble : q ^ m - 1 ≤ q ^ m := Nat.sub_le _ _
  have hd : q ^ m - (q ^ m - 1) = 1 := by omega
  have hfull : Nat.Coprime (q ^ m - 1) (q ^ m) := by
    have hsym : Nat.Coprime (q ^ m) (q ^ m - 1) := by
      rw [← Nat.coprime_sub_self_left hsuble, hd]
      exact Nat.coprime_one_left _
    exact hsym.symm
  exact (hfull.of_dvd dvd_rfl (dvd_pow_self q hm.ne')).symm

/-- For `q ≥ 2` and `m > 0`, the class of `q` has exact order `m` among the units modulo
`q^m - 1`. -/
private theorem orderOf_base_mod_pow_sub_one (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) :
    orderOf (ZMod.unitOfCoprime q (coprime_base_pow_sub_one q m hq hm)) = m := by
  let Q := q ^ m - 1
  let u : (ZMod Q)ˣ :=
    ZMod.unitOfCoprime q (coprime_base_pow_sub_one q m hq hm)
  apply (orderOf_eq_iff hm).2
  constructor
  · apply Units.ext
    change (q : ZMod Q) ^ m = 1
    rw [← Nat.cast_pow]
    have hqm : q ^ m = Q + 1 := by
      dsimp [Q]
      have hp : 1 < q ^ m := one_lt_pow₀ (by omega) hm.ne'
      omega
    rw [hqm, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · intro j hjm hj0 huj
    have hqj2 : 2 ≤ q ^ j := by
      exact (one_lt_pow₀ (by omega) hj0.ne').succ_le
    have hstep : q ^ j + 2 ≤ q ^ (j + 1) := by
      rw [show q ^ (j + 1) = q ^ j * q by rw [pow_succ]]
      nlinarith
    have hj1m : j + 1 ≤ m := by omega
    have hqjQ : q ^ j < Q := by
      have hpow : q ^ (j + 1) ≤ q ^ m :=
        pow_le_pow_right₀ (by omega) hj1m
      dsimp [Q]
      omega
    have hQ1 : 1 < Q := lt_of_lt_of_le (by omega) hqjQ
    have hcast : (q ^ j : ZMod Q) = (1 : ZMod Q) := by
      have hv := congrArg Units.val huj
      simpa [u, ZMod.coe_unitOfCoprime, ← Nat.cast_pow] using hv
    have hcast' : ((q ^ j : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hcast
    have hmod := (ZMod.natCast_eq_natCast_iff' (q ^ j) 1 Q).mp hcast'
    rw [Nat.mod_eq_of_lt hqjQ, Nat.mod_eq_of_lt hQ1] at hmod
    omega

/-- Two Frobenius exponents modulo `n` are equal when their normalized powers agree on every
ambient `(q^n-1)`-st root of unity. -/
private theorem residueExponent_eq_of_ambient_power_actions
    (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ResidueDegree)
    (e f : ZMod n.val)
    (he : ∀ ζ : rootsOfUnity
        (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k),
      ζ ^ (Nat.card 𝓀[k] ^ e.val) =
        ζ ^ (Nat.card 𝓀[k] ^ f.val)) :
    e = f := by
  let q := Nat.card 𝓀[k]
  let Q := q ^ n.val - 1
  have hq : 2 ≤ q :=
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).succ_le
  have hn : 0 < n.val := Nat.pos_of_ne_zero n.ne_zero
  have hQ0 : Q ≠ 0 := by
    dsimp [Q]
    have hp : 1 < q ^ n.val := one_lt_pow₀ (by omega) n.ne_zero
    omega
  letI : NeZero n.val := ⟨n.ne_zero⟩
  letI : NeZero Q := ⟨hQ0⟩
  letI : IsCyclic (rootsOfUnity Q (AlgebraicClosure k)) :=
    (ambientRootsOfUnityCyclic (k := k) n).1
  obtain ⟨ζ, hζ⟩ :=
    (IsCyclic.exists_ofOrder_eq_natCard :
      ∃ ζ : rootsOfUnity Q (AlgebraicClosure k),
        orderOf ζ = Nat.card (rootsOfUnity Q (AlgebraicClosure k)))
  have horder : orderOf ζ = Q :=
    hζ.trans (ambientRootsOfUnityCyclic (k := k) n).2
  have hpows : ζ ^ (q ^ e.val) = ζ ^ (q ^ f.val) := he ζ
  have hmodQ : q ^ e.val ≡ q ^ f.val [MOD Q] := by
    rw [← horder]
    exact pow_eq_pow_iff_modEq.mp hpows
  let u : (ZMod Q)ˣ :=
    ZMod.unitOfCoprime q (coprime_base_pow_sub_one q n.val hq hn)
  have hupow : u ^ e.val = u ^ f.val := by
    apply Units.ext
    have hcasts : ((q ^ e.val : ℕ) : ZMod Q) =
        ((q ^ f.val : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff (q ^ e.val) (q ^ f.val) Q).2 hmodQ
    simpa [u, ZMod.coe_unitOfCoprime, ← Nat.cast_pow] using hcasts
  have hmodn : e.val ≡ f.val [MOD n.val] := by
    have hu := pow_eq_pow_iff_modEq.mp hupow
    rw [orderOf_base_mod_pow_sub_one q n.val hq hn] at hu
    exact hu
  rw [← ZMod.natCast_zmod_val e, ← ZMod.natCast_zmod_val f]
  exact (ZMod.natCast_eq_natCast_iff e.val f.val n.val).2 hmodn

/-- Replacing a Frobenius exponent by its standard reduction modulo a divisor leaves its power
action unchanged on the corresponding smaller ambient root group. -/
private theorem rootsOfUnity_pow_base_cast
    {K : Type*} [Field K]
    (q : ℕ) (hq : 2 ≤ q)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n)
    (e : ZMod n)
    (ζ : rootsOfUnity (q ^ m - 1) (AlgebraicClosure K)) :
    ζ ^ (q ^ (ZMod.castHom h (ZMod m) e).val) = ζ ^ (q ^ e.val) := by
  let Q := q ^ m - 1
  have hQ0 : Q ≠ 0 := by
    dsimp [Q]
    have hp : 1 < q ^ m := one_lt_pow₀ (by omega) hm.ne'
    omega
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero Q := ⟨hQ0⟩
  let ec : ZMod m := ZMod.castHom h (ZMod m) e
  have hecast : ec = (e.val : ZMod m) := by
    dsimp [ec]
    rw [← ZMod.natCast_zmod_val e]
    simp
  have hmodm : ec.val ≡ e.val [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff ec.val e.val m).mp
    rw [ZMod.natCast_zmod_val ec]
    exact hecast
  let u : (ZMod Q)ˣ :=
    ZMod.unitOfCoprime q (coprime_base_pow_sub_one q m hq hm)
  have hupow : u ^ ec.val = u ^ e.val := by
    apply pow_eq_pow_iff_modEq.mpr
    rw [orderOf_base_mod_pow_sub_one q m hq hm]
    exact hmodm
  have hcastQ : ((q ^ ec.val : ℕ) : ZMod Q) =
      ((q ^ e.val : ℕ) : ZMod Q) := by
    have hv := congrArg Units.val hupow
    simpa [u, ZMod.coe_unitOfCoprime, ← Nat.cast_pow] using hv
  have hmodQ : q ^ ec.val ≡ q ^ e.val [MOD Q] :=
    (ZMod.natCast_eq_natCast_iff (q ^ ec.val) (q ^ e.val) Q).mp hcastQ
  apply pow_eq_pow_iff_modEq.mpr
  change q ^ ec.val ≡ q ^ e.val [MOD orderOf ζ]
  have hzpow : ζ ^ Q = 1 := by
    apply Subtype.ext
    exact ζ.property
  apply Nat.ModEq.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hzpow)
  exact hmodQ

/-- Reduction along `m ∣ n` carries the degree-`n` ambient Frobenius exponent to the degree-`m`
exponent. -/
theorem residueExponentMap_compatible
    {m n : ResidueDegree} (h : m.val ∣ n.val)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ZMod.castHom h (ZMod m.val)
        (Multiplicative.toAdd (residueExponentMap (k := k) n σ)) =
      Multiplicative.toAdd (residueExponentMap (k := k) m σ) := by
  let q := Nat.card 𝓀[k]
  let en := Multiplicative.toAdd (residueExponentMap (k := k) n σ)
  let em := Multiplicative.toAdd (residueExponentMap (k := k) m σ)
  let ec : ZMod m.val := ZMod.castHom h (ZMod m.val) en
  have hq : 2 ≤ q :=
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).succ_le
  have hm : 0 < m.val := Nat.pos_of_ne_zero m.ne_zero
  have hn : 0 < n.val := Nat.pos_of_ne_zero n.ne_zero
  change ec = em
  apply residueExponent_eq_of_ambient_power_actions k m ec em
  intro ζ
  calc
    ζ ^ (q ^ ec.val) = ζ ^ (q ^ en.val) :=
      rootsOfUnity_pow_base_cast q hq hm hn h en ζ
    _ = ζ ^ (q ^ em.val) := by
      have horders : q ^ m.val - 1 ∣ q ^ n.val - 1 :=
        Nat.pow_sub_one_dvd_pow_sub_one q h
      let ζn : rootsOfUnity (q ^ n.val - 1) (AlgebraicClosure k) :=
        ⟨ζ, rootsOfUnity_le_of_dvd horders ζ.property⟩
      have hnspec := residueExponentMap_spec (k := k) n σ ζn
      have hmspec := residueExponentMap_spec (k := k) m σ ζ
      apply Subtype.ext
      have hnunits : Units.map σ.toRingEquiv.toMonoidHom
          (ζ : (AlgebraicClosure k)ˣ) =
          (ζ : (AlgebraicClosure k)ˣ) ^ (q ^ en.val) := by
        calc
          Units.map σ.toRingEquiv.toMonoidHom (ζ : (AlgebraicClosure k)ˣ) =
              ((galoisActsOnRootsOfUnity (k := k) n σ ζn :
                rootsOfUnity (q ^ n.val - 1) (AlgebraicClosure k)) :
                  (AlgebraicClosure k)ˣ) := by
            simpa [q, ζn] using
              (galoisActsOnRootsOfUnity_apply (k := k) n σ ζn).symm
          _ = (ζ : (AlgebraicClosure k)ˣ) ^ (q ^ en.val) := by
            simpa [q, en, ζn] using congrArg
              (fun z : rootsOfUnity (q ^ n.val - 1) (AlgebraicClosure k) =>
                (z : (AlgebraicClosure k)ˣ)) hnspec
      have hmunits : Units.map σ.toRingEquiv.toMonoidHom
          (ζ : (AlgebraicClosure k)ˣ) =
          (ζ : (AlgebraicClosure k)ˣ) ^ (q ^ em.val) := by
        calc
          Units.map σ.toRingEquiv.toMonoidHom (ζ : (AlgebraicClosure k)ˣ) =
              ((galoisActsOnRootsOfUnity (k := k) m σ ζ :
                rootsOfUnity (q ^ m.val - 1) (AlgebraicClosure k)) :
                  (AlgebraicClosure k)ˣ) := by
            simpa [q] using
              (galoisActsOnRootsOfUnity_apply (k := k) m σ ζ).symm
          _ = (ζ : (AlgebraicClosure k)ˣ) ^ (q ^ em.val) := by
            simpa [q, em] using congrArg
              (fun z : rootsOfUnity (q ^ m.val - 1) (AlgebraicClosure k) =>
                (z : (AlgebraicClosure k)ˣ)) hmspec
      exact hnunits.symm.trans hmunits

/-! ## The profinite residue-exponent diagram -/

/-- Multiplicative type-tags preserve finiteness of a positive additive cyclic group. -/
private noncomputable instance (n : ResidueDegree) :
    Finite (Multiplicative (ZMod n.val)) := by
  letI : NeZero n.val := ⟨n.ne_zero⟩
  exact Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective

/-- The standard projection between multiplicative copies of additive `ZMod`. -/
private def residueExponentTransition
    {m n : ResidueDegree} (h : m.val ∣ n.val) :
    Multiplicative (ZMod n.val) →* Multiplicative (ZMod m.val) :=
  (ZMod.castHom h (ZMod m.val)).toAddMonoidHom.toMultiplicative

/-- The finite-group diagram underlying the profinite residue-exponent diagram. -/
private noncomputable def residueExponentFiniteFunctor :
    ResidueDegreeᵒᵖ ⥤ FiniteGrp where
  obj n := FiniteGrp.of (Multiplicative (ZMod n.unop.val))
  map f := FiniteGrp.ofHom (residueExponentTransition f.unop.le)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Multiplicative.toAdd.injective
    simp [FiniteGrp.ofHom_apply, residueExponentTransition]
  map_comp := by
    intro X Y Z f g
    apply ConcreteCategory.hom_ext
    intro x
    apply Multiplicative.toAdd.injective
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    simp only [FiniteGrp.ofHom_apply, residueExponentTransition,
      AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      ConcreteCategory.comp_apply]
    apply Multiplicative.toAdd.injective
    change ((a : ZMod X.unop.val).cast : ZMod Z.unop.val) =
      (((a : ZMod X.unop.val).cast : ZMod Y.unop.val).cast : ZMod Z.unop.val)
    rw [ZMod.cast_intCast (g.unop.le.trans f.unop.le) a,
      ZMod.cast_intCast f.unop.le a, ZMod.cast_intCast g.unop.le a]

/-- The profinite exponent diagram has `Multiplicative (ZMod n)` at positive degree `n` and
the standard `ZMod.castHom` projection on every divisibility arrow. -/
noncomputable def residueExponentFunctor : ResidueDegreeᵒᵖ ⥤ ProfiniteGrp :=
  residueExponentFiniteFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp

/-- The compatible residue exponents as a continuous map to Mathlib's explicit profinite limit
model. -/
private noncomputable def residueExponentToExplicitLimit :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (ProfiniteGrp.limit residueExponentFunctor) where
  toMonoidHom :=
    { toFun := fun σ =>
        { val := fun n => residueExponentMap (k := k) n.unop σ
          property := fun {m n} f => by
            change (residueExponentFunctor.map f)
                (residueExponentMap (k := k) m.unop σ) =
              residueExponentMap (k := k) n.unop σ
            apply Multiplicative.toAdd.injective
            change ZMod.castHom f.unop.le (ZMod n.unop.val)
                (Multiplicative.toAdd
                  (residueExponentMap (k := k) m.unop σ)) =
              Multiplicative.toAdd (residueExponentMap (k := k) n.unop σ)
            exact residueExponentMap_compatible f.unop.le σ }
      map_one' := by
        apply ProfiniteGrp.limit_ext
        intro n
        exact map_one (residueExponentMap (k := k) n.unop)
      map_mul' := fun σ τ => by
        apply ProfiniteGrp.limit_ext
        intro n
        exact map_mul (residueExponentMap (k := k) n.unop) σ τ }
  continuous_toFun := by
    rw [continuous_induced_rng]
    refine continuous_pi (fun n => ?_)
    change Continuous (fun σ => residueExponentMap (k := k) n.unop σ)
    exact (residueExponentMap (k := k) n.unop).continuous

/-- The compatible finite residue exponents lifted to the categorical profinite inverse limit. -/
noncomputable def residueExponentToLimit :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      ↥(limit residueExponentFunctor : ProfiniteGrp) :=
  (limit.isoLimitCone
    ⟨ProfiniteGrp.limitCone residueExponentFunctor,
      ProfiniteGrp.limitConeIsLimit residueExponentFunctor⟩).inv.hom.comp
    residueExponentToExplicitLimit

/-- Projection from the residue-exponent limit recovers the original finite exponent map. -/
theorem residueExponentToLimit_proj (n : ResidueDegreeᵒᵖ)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    (limit.π residueExponentFunctor n).hom (residueExponentToLimit (k := k) σ) =
      residueExponentMap (k := k) n.unop σ := by
  let t : LimitCone residueExponentFunctor :=
    ⟨ProfiniteGrp.limitCone residueExponentFunctor,
      ProfiniteGrp.limitConeIsLimit residueExponentFunctor⟩
  change (((limit.isoLimitCone t).inv ≫ limit.π residueExponentFunctor n).hom)
      (residueExponentToExplicitLimit (k := k) σ) =
        residueExponentMap (k := k) n.unop σ
  rw [limit.isoLimitCone_inv_π]
  rfl

end LocalFieldBasics
