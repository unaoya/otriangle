import Otriangle.LFB.GaloisAction.AbsoluteResidue

/-!
# Residue-root exhaustion for the algebraic-closure valuation ring

This file constructs the canonical residue-field map from the base local field, lifts specified
nonzero residue roots to ambient roots of unity, and packages every residue class into a finite
Galois residue layer.  The unconditional exhaustion theorem supplies integrality of the
algebraic-closure valuation ring locally, without installing a global instance.

## Main results

* `LocalFieldBasics.algClosureResidueHom`: the canonical map between the two residue fields.
* `LocalFieldBasics.algClosureResidueAlgebra`: the corresponding explicit algebra structure.
* `LocalFieldBasics.algClosureResidue_isAlgebraic_of_integer_isIntegral`: conditional residue
  algebraicity.
* `LocalFieldBasics.exists_rootOfUnity_reduces_to_of_pow_eq`: a root-of-unity lift with prescribed
  reduction.
* `LocalFieldBasics.residue_eq_zero_or_eq_finiteLayer_rootOfUnity_of_integer_isIntegral`: finite
  residue-layer exhaustion under the single integer-ring integrality hypothesis.
* `LocalFieldBasics.residueClass_eq_zero_or_eq_finiteLayer_rootOfUnity`: unconditional finite
  residue-layer exhaustion.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

section ResidueAlgebra

variable (p : ℕ) [Fact p.Prime]
variable (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [ValuativeExtension ℚ_[p] k]

/-- The residue map induced by the canonical inclusion of the base integer ring into the
algebraic-closure valuation ring. -/
noncomputable def algClosureResidueHom :
    IsLocalRing.ResidueField ↥𝒪[k] →+*
      IsLocalRing.ResidueField ↥(algClosureValuationSubring p k) := by
  let f : 𝒪[k] →+* ↥(algClosureValuationSubring p k) :=
    algebraMap 𝒪[k] ↥(algClosureValuationSubring p k)
  have hf : (IsLocalRing.maximalIdeal
      ↥(algClosureValuationSubring p k)).comap f =
      IsLocalRing.maximalIdeal 𝒪[k] := by
    simpa [f] using maximalIdeal_under_eq p k
  letI : IsLocalHom f :=
    ((IsLocalRing.local_hom_TFAE f).out 4 0).mp hf
  exact IsLocalRing.ResidueField.map f

/-- The explicit algebra structure on the algebraic-closure residue field induced by the
canonical residue map. -/
@[implicit_reducible]
noncomputable def algClosureResidueAlgebra :
    Algebra (IsLocalRing.ResidueField ↥𝒪[k])
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :=
  (algClosureResidueHom p k).toAlgebra

/-- The algebraic-closure residue field is algebraic over the base residue field whenever the
algebraic-closure valuation ring is integral over the base integer ring. -/
theorem algClosureResidue_isAlgebraic_of_integer_isIntegral
    [Algebra.IsIntegral 𝒪[k] ↥(algClosureValuationSubring p k)] :
    letI : Algebra (IsLocalRing.ResidueField ↥𝒪[k])
        (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :=
      algClosureResidueAlgebra p k
    Algebra.IsAlgebraic (IsLocalRing.ResidueField ↥𝒪[k])
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) := by
  let f : 𝒪[k] →+* ↥(algClosureValuationSubring p k) :=
    algebraMap 𝒪[k] ↥(algClosureValuationSubring p k)
  have hf : (IsLocalRing.maximalIdeal
      ↥(algClosureValuationSubring p k)).comap f =
      IsLocalRing.maximalIdeal 𝒪[k] := by
    simpa [f] using maximalIdeal_under_eq p k
  letI : IsLocalHom f :=
    ((IsLocalRing.local_hom_TFAE f).out 4 0).mp hf
  let h : IsLocalRing.ResidueField ↥𝒪[k] →+*
      IsLocalRing.ResidueField ↥(algClosureValuationSubring p k) :=
    IsLocalRing.ResidueField.map f
  letI : Algebra (IsLocalRing.ResidueField ↥𝒪[k])
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) := h.toAlgebra
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  have hb : f.IsIntegralElem b := Algebra.IsIntegral.isIntegral b
  have hbmap :
      ((IsLocalRing.residue ↥(algClosureValuationSubring p k)).comp f).IsIntegralElem
        (IsLocalRing.residue ↥(algClosureValuationSubring p k) b) :=
    hb.map (IsLocalRing.residue ↥(algClosureValuationSubring p k))
  have hcomp : (h.comp (IsLocalRing.residue ↥𝒪[k])).IsIntegralElem
      (IsLocalRing.residue ↥(algClosureValuationSubring p k) b) := by
    rw [IsLocalRing.ResidueField.map_comp_residue]
    exact hbmap
  have hint : IsIntegral (IsLocalRing.ResidueField ↥𝒪[k])
      (IsLocalRing.residue ↥(algClosureValuationSubring p k) b) := by
    change h.IsIntegralElem
      (IsLocalRing.residue ↥(algClosureValuationSubring p k) b)
    exact RingHom.IsIntegralElem.of_comp hcomp
  exact IsIntegral.isAlgebraic hint

end ResidueAlgebra

section RootLift

variable (p : ℕ) [Fact p.Prime]
variable {k : Type u} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

local notation "K" => AlgebraicClosure k
local notation "A" => {x : K // x ∈ algClosureValuationSubring p k}
local notation "R" => IsLocalRing.ResidueField A

/-- A nonzero residue element fixed by the `Q`-th power map is the reduction of an ambient
`(Q - 1)`-st root of unity in the algebraic-closure valuation ring. -/
theorem exists_rootOfUnity_reduces_to_of_pow_eq {Q : ℕ} (hQ : 1 < Q)
    (y : R) (hy0 : y ≠ 0) (hy : y ^ Q = y) :
    ∃ ζ : rootsOfUnity (Q - 1) K,
      ∃ hζ : ((ζ : Kˣ) : K) ∈ algClosureValuationSubring p k,
        IsLocalRing.residue A ⟨((ζ : Kˣ) : K), hζ⟩ = y := by
  let m := Q - 1
  have hm : 0 < m := Nat.sub_pos_of_lt hQ
  letI : NeZero m := ⟨hm.ne'⟩
  have hmQ : m + 1 = Q := by
    dsimp only [m]
    omega
  have hyroot : y ^ m = 1 := by
    apply mul_right_cancel₀ hy0
    calc
      y ^ m * y = y ^ (m + 1) := (pow_succ y m).symm
      _ = y ^ Q := by rw [hmQ]
      _ = y := hy
      _ = 1 * y := (one_mul y).symm
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y
  have haR : IsLocalRing.residue A a = y := by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a = y
    exact ha
  let M := IsLocalRing.maximalIdeal A
  have hpoly : a ^ m - 1 ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue A (a ^ m - 1) = 0
    rw [map_sub, map_pow, map_one, haR, hyroot, sub_self]
  let f : Polynomial K := Polynomial.X ^ m - Polynomial.C 1
  have hfroot {z : K} (hz : z ∈ f.roots) : z ^ m = 1 := by
    have hz' := (Polynomial.mem_roots'.mp hz).2
    apply sub_eq_zero.mp
    simpa [Polynomial.IsRoot.def, f] using hz'
  have hfmem {z : K} (hz : z ∈ f.roots) :
      z ∈ algClosureValuationSubring p k :=
    mem_avs_of_pow_eq_one p k hm (hfroot hz)
  let factors : Multiset A :=
    f.roots.attach.map fun z =>
      ⟨(a : K) - z.1,
        (algClosureValuationSubring p k).sub_mem a.2 (hfmem z.2)⟩
  have hval :
      ((factors.prod : A) : K) =
        (f.roots.map fun z => (a : K) - z).prod := by
    simp [factors]
  have heval :
      (a : K) ^ m - 1 =
        (f.roots.map fun z => (a : K) - z).prod := by
    have hs := (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic
      (Polynomial.monic_X_pow_sub_C (1 : K) hm.ne') (a : K)
    simpa [f] using hs
  have hfactors_eq : factors.prod = a ^ m - 1 := by
    apply Subtype.ext
    exact hval.trans heval.symm
  have hprod : factors.prod ∈ M := by
    rw [hfactors_eq]
    exact hpoly
  have hMprime : M.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  obtain ⟨b, hb, hbM⟩ :=
    (hMprime.multiset_prod_mem_iff_exists_mem factors).mp hprod
  rcases Multiset.mem_map.mp hb with ⟨z, hz, rfl⟩
  let ζ : rootsOfUnity m K :=
    rootsOfUnity.mkOfPowEq z.1 (hfroot z.2)
  have hζmem : ((ζ : Kˣ) : K) ∈ algClosureValuationSubring p k :=
    mem_avs_of_pow_eq_one p k hm (hfroot z.2)
  refine ⟨ζ, hζmem, ?_⟩
  rw [← haR]
  apply Ideal.Quotient.eq.mpr
  change (⟨((ζ : Kˣ) : K), hζmem⟩ : A) - a ∈ M
  have hneg := M.neg_mem hbM
  convert hneg using 1
  apply Subtype.ext
  simp [ζ]

end RootLift

section FiniteLayerExhaustion

variable (p : ℕ) [Fact p.Prime]
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

-- The instance-search limit is raised because synthesizing finiteness of the finitely
-- supported functions on a chosen basis exceeds the default budget on mathlib v4.32.0.
set_option synthInstance.maxHeartbeats 400000 in
/-- Internal packaging of a specified-reduction root lift into a finite Galois residue layer. -/
private theorem residueFiniteLayerRootOfUnity
    [Algebra 𝓀[k]
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k))]
    [Algebra.IsAlgebraic 𝓀[k]
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k))]
    (hLift : ∀ (n : ℕ) (_hn : n ≠ 0)
      (y : IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)),
      y ≠ 0 → y ^ (Nat.card 𝓀[k] ^ n) = y →
      ∃ ζ : rootsOfUnity (Nat.card 𝓀[k] ^ n - 1) (AlgebraicClosure k),
        ∃ hζ : ζ.val.val ∈ algClosureValuationSubring p k,
          IsLocalRing.residue ↥(algClosureValuationSubring p k)
            ⟨ζ.val.val, hζ⟩ = y) :
    ∀ y : IsLocalRing.ResidueField ↥(algClosureValuationSubring p k),
      y = 0 ∨
        ∃ E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]),
          ∃ ζ : rootsOfUnity
              (Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E - 1)
              (AlgebraicClosure k),
            ∃ hζ : ζ.val.val ∈ algClosureValuationSubring p k,
              IsLocalRing.residue ↥(algClosureValuationSubring p k)
                ⟨ζ.val.val, hζ⟩ = y := by
  let ι : IsLocalRing.ResidueField ↥(algClosureValuationSubring p k) →ₐ[𝓀[k]]
      AlgebraicClosure 𝓀[k] := IsAlgClosed.lift
  intro y
  by_cases hy : y = 0
  · exact Or.inl hy
  · right
    let E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]) :=
      FiniteGaloisIntermediateField.adjoin 𝓀[k]
        ({ι y} : Set (AlgebraicClosure 𝓀[k]))
    have hyE : ι y ∈ E.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin 𝓀[k]
        ({ι y} : Set (AlgebraicClosure 𝓀[k])) (Set.mem_singleton (ι y))
    let yE : E := ⟨ι y, hyE⟩
    letI : Fintype 𝓀[k] := Fintype.ofFinite _
    let b := Module.Free.chooseBasis 𝓀[k] E
    letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
      Module.Finite.finite_basis b
    letI : Finite E :=
      Finite.of_surjective b.repr.symm b.repr.symm.surjective
    letI : Fintype E := Fintype.ofFinite _
    have hcard : Fintype.card E =
        Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E := by
      simpa only [Nat.card_eq_fintype_card] using
        (Module.card_eq_pow_finrank (K := 𝓀[k]) (V := E))
    have hyEpow : yE ^ (Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E) = yE := by
      rw [← hcard]
      exact FiniteField.pow_card yE
    have hypow : y ^ (Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E) = y := by
      apply ι.injective
      simpa [yE] using congrArg Subtype.val hyEpow
    have hdegree : Module.finrank 𝓀[k] E ≠ 0 :=
      (Module.finrank_pos (R := 𝓀[k]) (M := E)).ne'
    exact ⟨E, hLift (Module.finrank 𝓀[k] E) hdegree y hy hypow⟩

/-- Every algebraic-closure residue class is either zero or is represented by a root of unity
whose order is attached to a finite Galois residue layer, assuming only integrality of the
algebraic-closure valuation ring over the base integer ring. -/
theorem residue_eq_zero_or_eq_finiteLayer_rootOfUnity_of_integer_isIntegral
    [ValuativeExtension ℚ_[p] k]
    [Algebra.IsIntegral 𝒪[k] ↥(algClosureValuationSubring p k)]
    (y : IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :
    y = 0 ∨
      ∃ E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]),
        ∃ ζ : rootsOfUnity
            (Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E - 1)
            (AlgebraicClosure k),
          ∃ hζ : ζ.val.val ∈ algClosureValuationSubring p k,
            IsLocalRing.residue ↥(algClosureValuationSubring p k)
              ⟨ζ.val.val, hζ⟩ = y := by
  letI : Algebra 𝓀[k]
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :=
    algClosureResidueAlgebra p k
  letI : Algebra.IsAlgebraic 𝓀[k]
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :=
    algClosureResidue_isAlgebraic_of_integer_isIntegral p k
  apply residueFiniteLayerRootOfUnity p
  intro n hn z hz hpow
  have hq : 1 < Nat.card 𝓀[k] :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hQ : 1 < Nat.card 𝓀[k] ^ n := one_lt_pow₀ hq hn
  exact exists_rootOfUnity_reduces_to_of_pow_eq p hQ z hz hpow

/-- Every algebraic-closure residue class is either zero or is represented by a root of unity
whose order is attached to a finite Galois residue layer. -/
theorem residueClass_eq_zero_or_eq_finiteLayer_rootOfUnity
    [ValuativeExtension ℚ_[p] k]
    (y : IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)) :
    y = 0 ∨
      ∃ E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]),
        ∃ ζ : rootsOfUnity
            (Nat.card 𝓀[k] ^ Module.finrank 𝓀[k] E - 1)
            (AlgebraicClosure k),
          ∃ hζ : ζ.val.val ∈ algClosureValuationSubring p k,
            IsLocalRing.residue ↥(algClosureValuationSubring p k)
              ⟨ζ.val.val, hζ⟩ = y := by
  letI : Algebra.IsIntegral 𝒪[k] ↥(algClosureValuationSubring p k) :=
    algClosureValuationSubring_isIntegral p
  exact residue_eq_zero_or_eq_finiteLayer_rootOfUnity_of_integer_isIntegral p y

end FiniteLayerExhaustion

end LocalFieldBasics
