import Otriangle.LCFTImpl.ClosureTransport
import Otriangle.LFB.GaloisAction.AbsoluteResidueKernel
import Otriangle.LFB.GaloisAction.AbsoluteResidueFrobenius
import Otriangle.LFB.GaloisAction.FrobeniusTame

/-!
# Residue-side matching between the pointed and canonical presentations

The pointed local field `K` carries a canonical residue Galois action `K.residueGaloisMap` on
`𝓀[K.algebraicClosure]`, pinned by the canonicity fields of
`Anabelian.OTriangle.PointedMixedCharLocalField`.  The vendored `LocalFieldBasics` development
carries its own canonical residue action `LocalFieldBasics.absoluteResidueGalHom` on
`AlgebraicClosure 𝓀[K]`, built from Frobenius coordinates.  This file proves that the two actions
agree once the two residue algebraic closures are compared, and derives the corollaries used by
the final assembly.

## Main results

* `Anabelian.LCFT.residueClosureEquiv`: a fixed `𝓀[K]`-algebra equivalence
  `AlgebraicClosure 𝓀[K] ≃ₐ[𝓀[K]] 𝓀[K.algebraicClosure]`.
* `Anabelian.LCFT.residueFrobenius_transport`: the transported arithmetic Frobenius is arithmetic
  Frobenius.
* `Anabelian.LCFT.residueGaloisMap_comp_galoisGroupEquiv`: the pointed residue action equals the
  transported canonical residue action.
* `Anabelian.LCFT.abelianizationMk_mem_inertiaSubgroup_iff`: membership in the abelianized
  inertia subgroup is triviality of the residue action.
* `Anabelian.LCFT.inertiaSubgroup_eq_image`: the abelianized inertia subgroups correspond under
  the abelianized Galois-group comparison.
* `Anabelian.LCFT.unramifiedQuotientEquiv_frobProj_transport`: the unramified quotient
  identification intertwines the transported Frobenius projection.

## Proof strategy for the key lemma

Both `σ ↦ K.residueGaloisMap (galoisGroupEquiv K σ)` and
`σ ↦ AlgEquiv.autCongr (residueClosureEquiv K) (absoluteResidueGalHom σ)` are continuous
homomorphisms from the compact group `Gal(AlgebraicClosure K / K)` to the Hausdorff residue
Galois group.  The kernel of the canonical action is the landed inertia image, whose elements fix
all prime-to-`p` roots of unity; by the pointed root-of-unity exhaustion of the residue field this
forces triviality of the pointed action.  Both maps send an arithmetic Frobenius lift to
arithmetic Frobenius.  Since Frobenius powers are topologically dense in the residue Galois
group, the closed agreement set of the two maps is everything.
-/

noncomputable section

open ValuativeRel Topology
open scoped Pointwise

namespace Anabelian
namespace LCFT

open OTriangle
open scoped commutatorElement

universe u

/-! ### Krull-topology continuity of conjugation transport

Replicated from `Otriangle/LCFT.lean` (`continuous_autCongr`, `private` there). -/

/-- Conjugating automorphisms by an algebra equivalence is continuous for the Krull topologies. -/
private theorem continuous_autCongr
    {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Continuous (AlgEquiv.autCongr e : (A ≃ₐ[k] A) → (B ≃ₐ[k] B)) := by
  apply continuous_of_tendsto_nhds_one (AlgEquiv.autCongr e).toMonoidHom
  rw [Filter.tendsto_def]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff k B] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  letI : FiniteDimensional k E := hE
  let F : IntermediateField k A := E.map e.symm.toAlgHom
  have hF : FiniteDimensional k F := by
    exact Module.Finite.equiv
      (IntermediateField.equivMap E e.symm.toAlgHom).toLinearEquiv
  rw [krullTopology_mem_nhds_one_iff k A]
  refine ⟨F, hF, ?_⟩
  intro σ hσ
  apply hEs
  change σ ∈ F.fixingSubgroup at hσ
  change AlgEquiv.autCongr e σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  change e (σ (e.symm x)) = x
  rw [hσ]
  · exact e.apply_symm_apply x
  · exact ⟨x, hx, rfl⟩

/-! ### Density of Frobenius powers

Replicated from `Otriangle/LFB/GaloisAction/AbsoluteResidueQuotient.lean`
(`denseRange_frobeniusAlgEquivOfAlgebraic_pow`, `private` there). -/

/-- The powers of arithmetic Frobenius are dense in the absolute Galois group of a finite
field. -/
private theorem denseRange_frobeniusAlgEquivOfAlgebraic_pow
    {κ : Type u} [Field κ] [Fintype κ] :
    DenseRange fun n : ℕ =>
      (FiniteField.frobeniusAlgEquivOfAlgebraic κ
        (AlgebraicClosure κ)) ^ n := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro σ
  rw [mem_closure_iff]
  intro U hU hσU
  have hnhds : σ⁻¹ • U ∈ 𝓝 (1 : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) := by
    apply (hU.leftCoset σ⁻¹).mem_nhds
    rw [mem_leftCoset_iff]
    simpa using hσU
  obtain ⟨E, hE⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
      (k := κ) (K := AlgebraicClosure κ) (σ⁻¹ • U)).mp hnhds
  letI : Algebra κ E := E.algebra'
  let b := Module.Free.chooseBasis κ E
  letI : Finite (Module.Free.ChooseBasisIndex κ E) :=
    Module.Finite.finite_basis b
  letI : Finite E :=
    Finite.of_surjective b.repr.symm b.repr.symm.surjective
  let Φ := FiniteField.frobeniusAlgEquivOfAlgebraic κ (AlgebraicClosure κ)
  have hΦE :
      (AlgEquiv.restrictNormalHom E) Φ =
        FiniteField.frobeniusAlgEquivOfAlgebraic κ E := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    rfl
  obtain ⟨i, hi⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ E).2
      ((AlgEquiv.restrictNormalHom E) σ)
  have hi' :
      FiniteField.frobeniusAlgEquivOfAlgebraic κ E ^ i.1 =
        (AlgEquiv.restrictNormalHom E) σ := by
    simpa using hi
  have hfix : σ⁻¹ * Φ ^ i.1 ∈ E.fixingSubgroup := by
    rw [FiniteGaloisIntermediateField.mem_fixingSubgroup_iff]
    rw [map_mul, map_inv, map_pow, hΦE, hi']
    simp
  have hpowU : Φ ^ i.1 ∈ U := by
    have := hE hfix
    rw [mem_leftCoset_iff] at this
    simpa using this
  refine ⟨Φ ^ i.1, hpowU, ?_⟩
  exact ⟨i.1, rfl⟩

/-! ### The comparison of the two residue algebraic closures -/

variable (K : PointedMixedCharLocalField.{u})

/-- The comparison between Mathlib's algebraic closure of the residue field of `K` and the
residue field of the algebraic closure fixed by the pointing.  Both are algebraic closures of
`𝓀[K]` (the latter by `algebraicClosureResidueFieldIsAlgClosure`), so `IsAlgClosure.equiv`
supplies a `𝓀[K]`-algebra equivalence; this definition fixes one such equivalence once and for
all. -/
noncomputable def residueClosureEquiv :
    AlgebraicClosure (ResidueField K) ≃ₐ[ResidueField K] AlgebraicClosureResidueField K :=
  IsAlgClosure.equiv (ResidueField K) (AlgebraicClosure (ResidueField K))
    (AlgebraicClosureResidueField K)

/-! ### Roots of unity in the pointed algebraic closure -/

/-- Roots of unity of the pointed algebraic closure are integral: their valuation is a root of
unity of the linearly ordered value group, hence at most one. -/
private theorem rootOfUnity_mem_integer {m : ℕ} (hm : m ≠ 0) {ζ : K.algebraicClosure}
    (hζ : ζ ^ m = 1) : ζ ∈ 𝒪[K.algebraicClosure] := by
  rw [Valuation.mem_integer_iff]
  by_contra hgt
  rw [not_le] at hgt
  have h1 : (1 : ValueGroupWithZero K.algebraicClosure) <
      valuation K.algebraicClosure ζ ^ m := one_lt_pow₀ hgt hm
  rw [← map_pow, hζ, map_one] at h1
  exact lt_irrefl _ h1

set_option maxHeartbeats 1000000 in
-- The heartbeat limits are raised because elaboration of the intermediate-field layer data
-- (basis choice and finiteness of the adjoined subfield) against mathlib v4.32.0 exceeds the
-- default `whnf` and typeclass budgets, as in the analogous vendored lemmas.
set_option synthInstance.maxHeartbeats 400000 in
/-- Every nonzero element of the residue field of the pointed algebraic closure is the residue of
a root of unity of order prime to the residue cardinality.  The order is found in a finite
subfield of the algebraic residue extension, and the root lifts because `X^m - 1` splits into
linear factors over the algebraically closed pointed closure, one of which lies in the maximal
ideal. -/
private theorem exists_rootOfUnity_residue (z : AlgebraicClosureResidueField K) (hz : z ≠ 0) :
    ∃ m : ℕ, m.Coprime (Nat.card (ResidueField K)) ∧ m ≠ 0 ∧
      ∃ ζ : K.algebraicClosure, ζ ^ m = 1 ∧
        ∃ hζ : ζ ∈ 𝒪[K.algebraicClosure],
          IsLocalRing.residue 𝒪[K.algebraicClosure] ⟨ζ, hζ⟩ = z := by
  -- Step A: find `m = q ^ d - 1` with `z ^ m = 1` and `m` coprime to `q`.
  haveI : Algebra.IsAlgebraic (ResidueField K) (AlgebraicClosureResidueField K) :=
    (algebraicClosureResidueFieldIsAlgClosure K).isAlgebraic
  have hzint : IsIntegral (ResidueField K) z :=
    (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  haveI : FiniteDimensional (ResidueField K)
      (IntermediateField.adjoin (ResidueField K) {z}) :=
    IntermediateField.adjoin.finiteDimensional hzint
  set F := IntermediateField.adjoin (ResidueField K)
    ({z} : Set (AlgebraicClosureResidueField K)) with hF
  letI : Fintype (ResidueField K) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis (ResidueField K) F
  haveI : Finite (Module.Free.ChooseBasisIndex (ResidueField K) F) :=
    Module.Finite.finite_basis b
  haveI : Finite F := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  letI : Fintype F := Fintype.ofFinite _
  set d := Module.finrank (ResidueField K) F with hd
  have hd0 : d ≠ 0 := (Module.finrank_pos (R := ResidueField K) (M := F)).ne'
  have hq : 1 < Nat.card (ResidueField K) :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hcard : Fintype.card F = Nat.card (ResidueField K) ^ d := by
    simpa only [Nat.card_eq_fintype_card] using
      (Module.card_eq_pow_finrank (K := ResidueField K) (V := F))
  have hzF : z ∈ F := IntermediateField.mem_adjoin_simple_self (ResidueField K) z
  have hpow : z ^ (Nat.card (ResidueField K) ^ d) = z := by
    have h := FiniteField.pow_card (⟨z, hzF⟩ : F)
    rw [hcard] at h
    have h' := congrArg Subtype.val h
    simpa using h'
  have hQ1 : 1 < Nat.card (ResidueField K) ^ d := one_lt_pow₀ hq hd0
  set m := Nat.card (ResidueField K) ^ d - 1 with hm
  have hm1 : m + 1 = Nat.card (ResidueField K) ^ d := by omega
  have hm0 : m ≠ 0 := by omega
  have hzm : z ^ m = 1 := by
    apply mul_right_cancel₀ hz
    rw [← pow_succ, hm1, hpow, one_mul]
  have hcop : m.Coprime (Nat.card (ResidueField K)) := by
    have hsuble : m ≤ Nat.card (ResidueField K) ^ d := by omega
    have hone : Nat.card (ResidueField K) ^ d - m = 1 := by omega
    have hfull : Nat.Coprime m (Nat.card (ResidueField K) ^ d) := by
      have hsym : Nat.Coprime (Nat.card (ResidueField K) ^ d) m := by
        rw [← Nat.coprime_sub_self_left hsuble, hone]
        exact Nat.coprime_one_left _
      exact hsym.symm
    exact hfull.of_dvd dvd_rfl (dvd_pow_self _ hd0)
  -- Step B: lift `z` to a root of unity of the pointed closure.
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := 𝒪[K.algebraicClosure]) z
  letI : IsAlgClosed K.algebraicClosure := IsAlgClosure.isAlgClosed K
  set M := IsLocalRing.maximalIdeal 𝒪[K.algebraicClosure] with hM
  have hpoly : a ^ m - 1 ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue 𝒪[K.algebraicClosure] (a ^ m - 1) = 0
    rw [map_sub, map_pow, map_one, ha, hzm, sub_self]
  set f : Polynomial K.algebraicClosure := Polynomial.X ^ m - Polynomial.C 1 with hf
  have hfroot : ∀ {w : K.algebraicClosure}, w ∈ f.roots → w ^ m = 1 := by
    intro w hw
    have hw' := (Polynomial.mem_roots'.mp hw).2
    apply sub_eq_zero.mp
    simpa [Polynomial.IsRoot.def, hf] using hw'
  have hfmem : ∀ {w : K.algebraicClosure}, w ∈ f.roots → w ∈ 𝒪[K.algebraicClosure] :=
    fun {w} hw => rootOfUnity_mem_integer K hm0 (hfroot hw)
  set factors : Multiset 𝒪[K.algebraicClosure] :=
    f.roots.attach.map fun w =>
      ⟨(a : K.algebraicClosure) - w.1, sub_mem a.2 (hfmem w.2)⟩ with hfactors
  have hval : ((factors.prod : 𝒪[K.algebraicClosure]) : K.algebraicClosure) =
      (f.roots.map fun w => (a : K.algebraicClosure) - w).prod := by
    simp [hfactors]
  have heval : (a : K.algebraicClosure) ^ m - 1 =
      (f.roots.map fun w => (a : K.algebraicClosure) - w).prod := by
    have hs := (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic
      (Polynomial.monic_X_pow_sub_C (1 : K.algebraicClosure) hm0) (a : K.algebraicClosure)
    simpa [hf] using hs
  have hfactors_eq : factors.prod = a ^ m - 1 := by
    apply Subtype.ext
    exact hval.trans heval.symm
  have hprod : factors.prod ∈ M := by
    rw [hfactors_eq]
    exact hpoly
  have hMprime : M.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[K.algebraicClosure]).isPrime
  obtain ⟨bfac, hb, hbM⟩ :=
    (hMprime.multiset_prod_mem_iff_exists_mem factors).mp hprod
  rcases Multiset.mem_map.mp hb with ⟨w, hw, rfl⟩
  refine ⟨m, hcop, hm0, w.1, hfroot w.2, hfmem w.2, ?_⟩
  rw [← ha]
  apply Ideal.Quotient.eq.mpr
  change (⟨w.1, hfmem w.2⟩ : 𝒪[K.algebraicClosure]) - a ∈ M
  have hneg := M.neg_mem hbM
  convert hneg using 1
  apply Subtype.ext
  simp

/-! ### Frobenius transport -/

/-- Arithmetic Frobenius of the canonical residue closure transports along
`residueClosureEquiv` to the arithmetic Frobenius of the pointed presentation: both raise
elements to the residue cardinality. -/
theorem residueFrobenius_transport [Fintype (ResidueField K)] :
    AlgEquiv.autCongr (residueClosureEquiv K)
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField K)
          (AlgebraicClosure (ResidueField K))) =
      residueFrobenius K := by
  apply AlgEquiv.ext
  intro x
  rw [residueFrobenius_apply]
  have happ : AlgEquiv.autCongr (residueClosureEquiv K)
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField K)
        (AlgebraicClosure (ResidueField K))) x =
      residueClosureEquiv K
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField K)
          (AlgebraicClosure (ResidueField K)) ((residueClosureEquiv K).symm x)) := rfl
  rw [happ,
    show FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField K)
        (AlgebraicClosure (ResidueField K)) ((residueClosureEquiv K).symm x) =
      ((residueClosureEquiv K).symm x) ^ Fintype.card (ResidueField K) from
        congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic _ _) _,
    map_pow, (residueClosureEquiv K).apply_symm_apply, Fintype.card_eq_nat_card]

/-- Powers of the pointed arithmetic Frobenius are dense in the pointed residue Galois group:
transport of `denseRange_frobeniusAlgEquivOfAlgebraic_pow` along `residueClosureEquiv`. -/
private theorem denseRange_residueFrobenius_pow :
    DenseRange fun n : ℕ => (residueFrobenius K : ResidueAbsoluteGaloisGroup K) ^ n := by
  letI : Fintype (ResidueField K) := Fintype.ofFinite _
  have hdense := denseRange_frobeniusAlgEquivOfAlgebraic_pow (κ := ResidueField K)
  have hcont : Continuous (AlgEquiv.autCongr (residueClosureEquiv K) :
      (AlgebraicClosure (ResidueField K) ≃ₐ[ResidueField K]
        AlgebraicClosure (ResidueField K)) → ResidueAbsoluteGaloisGroup K) :=
    continuous_autCongr (residueClosureEquiv K)
  have hsurj : DenseRange (AlgEquiv.autCongr (residueClosureEquiv K) :
      (AlgebraicClosure (ResidueField K) ≃ₐ[ResidueField K]
        AlgebraicClosure (ResidueField K)) → ResidueAbsoluteGaloisGroup K) :=
    (AlgEquiv.autCongr (residueClosureEquiv K)).surjective.denseRange
  have hcomp := DenseRange.comp hsurj hdense hcont
  have heq : (fun n : ℕ => (residueFrobenius K : ResidueAbsoluteGaloisGroup K) ^ n) =
      (AlgEquiv.autCongr (residueClosureEquiv K) ∘ fun n : ℕ =>
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField K)
          (AlgebraicClosure (ResidueField K))) ^ n) := by
    funext n
    rw [Function.comp_apply, map_pow, residueFrobenius_transport]
  rw [heq]
  exact hcomp

/-! ### Evaluation of the pointed residue action through roots of unity -/

/-- An automorphism fixing all prime-to-`q` roots of unity acts trivially on the pointed residue
field. -/
private theorem residueGaloisMap_eq_one_of_fixes_rootsOfUnity
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hfix : ∀ m : ℕ, m.Coprime (Nat.card (ResidueField K)) → m ≠ 0 →
      ∀ ζ : AlgebraicClosure K, ζ ^ m = 1 → σ ζ = ζ) :
    K.residueGaloisMap (galoisGroupEquiv K σ) = 1 := by
  apply AlgEquiv.ext
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [map_zero]
  · obtain ⟨m, hcop, hm0, ζ, hζpow, hζmem, hζres⟩ := exists_rootOfUnity_residue K z hz
    rw [AlgEquiv.one_apply, ← hζres, K.residueGaloisMap_residue]
    have hτζ : (galoisGroupEquiv K σ) ζ = ζ := by
      have hζ' : ((closureEquiv K).symm ζ) ^ m = 1 := by
        rw [← map_pow, hζpow, map_one]
      have hfixζ := hfix m hcop hm0 _ hζ'
      calc (galoisGroupEquiv K σ) ζ
          = closureEquiv K (σ ((closureEquiv K).symm ζ)) := rfl
        _ = closureEquiv K ((closureEquiv K).symm ζ) := by rw [hfixζ]
        _ = ζ := (closureEquiv K).apply_symm_apply ζ
    congr 1
    exact Subtype.ext hτζ

/-- An automorphism raising all prime-to-`q` roots of unity to the `q`-th power acts as
arithmetic Frobenius on the pointed residue field. -/
private theorem residueGaloisMap_eq_frobenius_of_arithFrob
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hfrob : ∀ m : ℕ, m.Coprime (Nat.card (ResidueField K)) → m ≠ 0 →
      ∀ ζ : AlgebraicClosure K, ζ ^ m = 1 → σ ζ = ζ ^ Nat.card (ResidueField K)) :
    K.residueGaloisMap (galoisGroupEquiv K σ) = residueFrobenius K := by
  apply AlgEquiv.ext
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [map_zero]
  · obtain ⟨m, hcop, hm0, ζ, hζpow, hζmem, hζres⟩ := exists_rootOfUnity_residue K z hz
    rw [← hζres, K.residueGaloisMap_residue, residueFrobenius_apply]
    have hτζ : (galoisGroupEquiv K σ) ζ = ζ ^ Nat.card (ResidueField K) := by
      have hζ' : ((closureEquiv K).symm ζ) ^ m = 1 := by
        rw [← map_pow, hζpow, map_one]
      have hfrobζ := hfrob m hcop hm0 _ hζ'
      calc (galoisGroupEquiv K σ) ζ
          = closureEquiv K (σ ((closureEquiv K).symm ζ)) := rfl
        _ = closureEquiv K (((closureEquiv K).symm ζ) ^ Nat.card (ResidueField K)) := by
            rw [hfrobζ]
        _ = ζ ^ Nat.card (ResidueField K) := by
            rw [map_pow, (closureEquiv K).apply_symm_apply]
    have hsub : (⟨(galoisGroupEquiv K σ)
          ((⟨ζ, hζmem⟩ : 𝒪[K.algebraicClosure]) : K.algebraicClosure),
        K.galoisMap_mem_integer _ _⟩ : 𝒪[K.algebraicClosure]) =
        (⟨ζ, hζmem⟩ : 𝒪[K.algebraicClosure]) ^ Nat.card (ResidueField K) := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact hτζ
    rw [hsub, map_pow]

/-! ### The key lemma -/

set_option maxHeartbeats 1000000 in
-- The heartbeat limit is raised because the compactness/density argument elaborates large
-- Galois-group instances against mathlib v4.32.0 beyond the default budget.
/-- **Residue-side matching.**  The pointed residue action of `K`, evaluated through the Galois
group comparison, is the canonical `LocalFieldBasics` residue action transported along the
comparison of residue algebraic closures. -/
theorem residueGaloisMap_comp_galoisGroupEquiv
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    K.residueGaloisMap (galoisGroupEquiv K σ) =
      AlgEquiv.autCongr (residueClosureEquiv K)
        (LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) σ) := by
  letI := padicAlgebra K
  haveI : FiniteDimensional ℚ_[K.residueChar] K := padicFiniteDimensional K
  haveI : ValuativeExtension ℚ_[K.residueChar] K := padicValuativeExtension K
  letI : Fintype (ResidueField K) := Fintype.ofFinite _
  -- the two homomorphisms
  let f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ResidueAbsoluteGaloisGroup K :=
    K.residueGaloisMap.comp (galoisGroupEquiv K).toMonoidHom
  let g : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ResidueAbsoluteGaloisGroup K :=
    (AlgEquiv.autCongr (residueClosureEquiv K)).toMonoidHom.comp
      (LocalFieldBasics.absoluteResidueGalHom (k := K.carrier)).toMonoidHom
  suffices h : f σ = g σ by exact h
  -- topology of source and target
  haveI : Algebra.IsAlgebraic (ResidueField K) (AlgebraicClosureResidueField K) :=
    (algebraicClosureResidueFieldIsAlgClosure K).isAlgebraic
  haveI : Algebra.IsIntegral (ResidueField K) (AlgebraicClosureResidueField K) :=
    Algebra.IsAlgebraic.isIntegral
  haveI : IsGalois K.carrier (AlgebraicClosure K.carrier) := ⟨⟩
  haveI : CompactSpace (AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier) :=
    inferInstance
  have hf_cont : Continuous f := by
    have : ⇑f = ⇑K.residueGaloisMap ∘ ⇑(galoisGroupEquiv K) := rfl
    rw [this]
    exact K.residueGaloisMap_continuous.comp (galoisGroupEquiv_continuous K)
  have hg_cont : Continuous g := by
    have : ⇑g = ⇑(AlgEquiv.autCongr (residueClosureEquiv K)) ∘
        ⇑(LocalFieldBasics.absoluteResidueGalHom (k := K.carrier)) := rfl
    rw [this]
    exact (continuous_autCongr (residueClosureEquiv K)).comp
      (LocalFieldBasics.absoluteResidueGalHom (k := K.carrier)).continuous
  -- the kernel of the canonical action is killed by the pointed action
  have hker : ∀ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) τ = 1 → f τ = 1 := by
    intro τ hτ
    obtain ⟨x, rfl⟩ :=
      LocalFieldBasics.mem_toGal_range_of_absoluteResidueGalHom_eq_one K.residueChar τ hτ
    change K.residueGaloisMap
      (galoisGroupEquiv K (LocalFieldBasics.toGal K.residueChar K.carrier x)) = 1
    apply residueGaloisMap_eq_one_of_fixes_rootsOfUnity
    intro m hcop _hm0 ζ hζ
    exact LocalFieldBasics.inertia_fixes_rootOfUnity K.residueChar K.carrier x hcop hζ
  -- agreement on an arithmetic Frobenius lift
  obtain ⟨σ₀, hσ₀⟩ :=
    LocalFieldBasics.exists_isArithFrobAt (p := K.residueChar) (k := K.carrier)
  have hfσ₀ : f σ₀ = residueFrobenius K := by
    apply residueGaloisMap_eq_frobenius_of_arithFrob
    intro m hcop _hm0 ζ hζ
    exact LocalFieldBasics.arithFrob_apply_rootOfUnity K.residueChar K.carrier hσ₀ hcop hζ
  have hgσ₀ : g σ₀ = residueFrobenius K := by
    change AlgEquiv.autCongr (residueClosureEquiv K)
      (LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) σ₀) = residueFrobenius K
    rw [LocalFieldBasics.absoluteResidueGalHom_isArithFrobAt K.residueChar σ₀ hσ₀]
    exact residueFrobenius_transport K
  -- the agreement set is closed, contains the kernel and all Frobenius powers
  let S : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := {τ | f τ = g τ}
  have hS_closed : IsClosed S := isClosed_eq hf_cont hg_cont
  have hS_pow : ∀ n : ℕ, σ₀ ^ n ∈ S := by
    intro n
    change f (σ₀ ^ n) = g (σ₀ ^ n)
    rw [map_pow, map_pow, hfσ₀, hgσ₀]
  have himg_closed : IsClosed (g '' S) :=
    ((hS_closed.isCompact).image hg_cont).isClosed
  have himg_univ : g '' S = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    have hdense : closure (Set.range fun n : ℕ =>
        (residueFrobenius K : ResidueAbsoluteGaloisGroup K) ^ n) = Set.univ :=
      denseRange_iff_closure_range.mp (denseRange_residueFrobenius_pow K)
    rw [← hdense]
    apply closure_minimal _ himg_closed
    rintro _ ⟨n, rfl⟩
    exact ⟨σ₀ ^ n, hS_pow n, by rw [map_pow, hgσ₀]⟩
  -- conclude
  obtain ⟨s, hsS, hgs⟩ : ∃ s ∈ S, g s = g σ := by
    have : g σ ∈ g '' S := himg_univ ▸ Set.mem_univ (g σ)
    obtain ⟨s, hsS, hgs⟩ := this
    exact ⟨s, hsS, hgs⟩
  have hg1 : LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) (σ * s⁻¹) = 1 := by
    apply (AlgEquiv.autCongr (residueClosureEquiv K)).injective
    rw [map_one]
    change g (σ * s⁻¹) = 1
    rw [map_mul, map_inv, hgs, mul_inv_cancel]
  have hf1 : f (σ * s⁻¹) = 1 := hker _ hg1
  have hfs : f σ = f s := by
    rw [map_mul, map_inv] at hf1
    exact mul_inv_eq_one.mp hf1
  calc f σ = f s := hfs
    _ = g s := hsS
    _ = g σ := hgs

/-! ### The abelianized inertia subgroup -/

/-- Membership of a quotient representative in the abelianized inertia subgroup is triviality of
the pointed residue action.  `inertiaSubgroup K` is definitionally the kernel of the topological
abelianization lift of `K.residueGaloisMap`, whose value on `abelianizationMk K σ` is
definitionally `K.residueGaloisMap σ`. -/
theorem abelianizationMk_mem_inertiaSubgroup_iff (σ : AbsoluteGaloisGroup K) :
    abelianizationMk K σ ∈ inertiaSubgroup K ↔ K.residueGaloisMap σ = 1 :=
  Iff.rfl

/-- The abelianized inertia subgroup of the pointed presentation is the image of the
`LocalFieldBasics` abelianized inertia under the abelianized Galois-group comparison. -/
theorem inertiaSubgroup_eq_image :
    (inertiaSubgroup K : Set (AbelianizedAbsoluteGaloisGroup K)) =
      (abelianizedGaloisGroupEquiv K) ''
        (LocalFieldBasics.inertiaImage (k := K.carrier) : Set
          (TopologicalAbelianization
            (AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier))) := by
  ext y
  constructor
  · intro hy
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective
      (Subgroup.topologicalClosure (commutator (AbsoluteGaloisGroup K))) y
    have h1 : K.residueGaloisMap τ = 1 :=
      (abelianizationMk_mem_inertiaSubgroup_iff K τ).mp hy
    set σ := (galoisGroupEquiv K).symm τ with hσ
    have hτ : galoisGroupEquiv K σ = τ := (galoisGroupEquiv K).apply_symm_apply τ
    have hρ : LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) σ = 1 := by
      apply (AlgEquiv.autCongr (residueClosureEquiv K)).injective
      rw [map_one, ← residueGaloisMap_comp_galoisGroupEquiv K σ, hτ]
      exact h1
    refine ⟨LocalFieldBasics.topologicalAbelianizationMk σ, ?_, ?_⟩
    · change LocalFieldBasics.frobProj (k := K.carrier)
        (LocalFieldBasics.topologicalAbelianizationMk σ) = 1
      rw [LocalFieldBasics.frobProj_mk]
      exact hρ
    · calc abelianizedGaloisGroupEquiv K (LocalFieldBasics.topologicalAbelianizationMk σ)
          = abelianizationMk K (galoisGroupEquiv K σ) := abelianizedGaloisGroupEquiv_mk K σ
        _ = QuotientGroup.mk'
            (Subgroup.topologicalClosure (commutator (AbsoluteGaloisGroup K))) τ := by
              rw [hτ]
  · rintro ⟨x, hx, rfl⟩
    induction x using QuotientGroup.induction_on with
    | _ σ =>
      have hρ : LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) σ = 1 := by
        have h1 : LocalFieldBasics.frobProj (k := K.carrier)
            (LocalFieldBasics.topologicalAbelianizationMk σ) = 1 := hx
        rw [LocalFieldBasics.frobProj_mk] at h1
        exact h1
      have hres : K.residueGaloisMap (galoisGroupEquiv K σ) = 1 := by
        rw [residueGaloisMap_comp_galoisGroupEquiv K σ, hρ, map_one]
      exact (abelianizationMk_mem_inertiaSubgroup_iff K (galoisGroupEquiv K σ)).mpr hres

/-! ### The unramified quotient and the Frobenius projection -/

/-- The canonical identification of the unramified quotient with the pointed residue Galois
group intertwines the `LocalFieldBasics` Frobenius projection, transported along
`residueClosureEquiv`, through the abelianized Galois-group comparison. -/
theorem unramifiedQuotientEquiv_frobProj_transport
    (y : TopologicalAbelianization
      (AlgebraicClosure K.carrier ≃ₐ[K.carrier] AlgebraicClosure K.carrier)) :
    unramifiedQuotientEquiv K
        (QuotientGroup.mk' (inertiaSubgroup K) (abelianizedGaloisGroupEquiv K y)) =
      AlgEquiv.autCongr (residueClosureEquiv K)
        (LocalFieldBasics.frobProj (k := K.carrier) y) := by
  induction y using QuotientGroup.induction_on with
  | _ σ =>
    have h1 : LocalFieldBasics.frobProj (k := K.carrier)
        (LocalFieldBasics.topologicalAbelianizationMk σ) =
        LocalFieldBasics.absoluteResidueGalHom (k := K.carrier) σ :=
      LocalFieldBasics.frobProj_mk σ
    change unramifiedQuotientEquiv K
        (QuotientGroup.mk' (inertiaSubgroup K)
          (abelianizedGaloisGroupEquiv K (LocalFieldBasics.topologicalAbelianizationMk σ))) =
      AlgEquiv.autCongr (residueClosureEquiv K)
        (LocalFieldBasics.frobProj (k := K.carrier)
          (LocalFieldBasics.topologicalAbelianizationMk σ))
    rw [h1]
    exact residueGaloisMap_comp_galoisGroupEquiv K σ

end LCFT
end Anabelian
