import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Finite abelian Galois intermediate fields

This file packages finite abelian Galois intermediate fields and proves that their compositum is
again finite abelian Galois.  The proof detects automorphisms of the compositum by their two
restrictions, so commutativity descends from the two factors.

## Main results

- `FiniteAbelianIntermediateField`: a finite Galois intermediate field with abelian Galois group.
- `finiteAbelian_sup`: the compositum of two finite abelian intermediate fields, with its two
  canonical inclusions.
- `finiteAbelian_upperFinset`: a common finite abelian upper bound for a finite family of layers.
- `finiteAbelianGalFunctor`: the finite Galois group functor restricted to finite abelian
  intermediate fields.
-/

open CategoryTheory
open scoped IsMulCommutative

noncomputable section

namespace LocalFieldBasics

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A finite Galois intermediate field whose Galois group over the base field is abelian. -/
abbrev FiniteAbelianIntermediateField (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  { E : FiniteGaloisIntermediateField k K // IsAbelianGalois k E }

/-- The compositum of two finite abelian intermediate fields is finite abelian and contains both
fields.  Its underlying finite Galois intermediate field is exactly their supremum. -/
noncomputable def finiteAbelian_sup
    (E₁ E₂ : FiniteAbelianIntermediateField k K) :
    { E : FiniteAbelianIntermediateField k K //
      E₁.1 ≤ E.1 ∧ E₂.1 ≤ E.1 ∧ E.1 = E₁.1 ⊔ E₂.1 } := by
  let S : FiniteGaloisIntermediateField k K := E₁.1 ⊔ E₂.1
  letI : IsAbelianGalois k E₁.1 := E₁.2
  letI : IsAbelianGalois k E₂.1 := E₂.2
  letI : Algebra E₁.1 S :=
    RingHom.toAlgebra (Subsemiring.inclusion (show E₁.1 ≤ S from le_sup_left))
  letI : Algebra E₂.1 S :=
    RingHom.toAlgebra (Subsemiring.inclusion (show E₂.1 ≤ S from le_sup_right))
  letI : IsScalarTower k E₁.1 S := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  letI : IsScalarTower k E₂.1 S := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have restrict_pair_injective : Function.Injective
      (fun sigma : S ≃ₐ[k] S ↦
        (AlgEquiv.restrictNormalHom E₁.1 sigma,
          AlgEquiv.restrictNormalHom E₂.1 sigma)) := by
    intro sigma tau h
    have h₁ : AlgEquiv.restrictNormalHom E₁.1 sigma =
        AlgEquiv.restrictNormalHom E₁.1 tau := congrArg Prod.fst h
    have h₂ : AlgEquiv.restrictNormalHom E₂.1 sigma =
        AlgEquiv.restrictNormalHom E₂.1 tau := congrArg Prod.snd h
    change sigma.restrictNormal E₁.1 = tau.restrictNormal E₁.1 at h₁
    change sigma.restrictNormal E₂.1 = tau.restrictNormal E₂.1 at h₂
    have heq : sigma.toAlgHom = tau.toAlgHom := by
      apply IntermediateField.algHom_ext_of_eq_adjoin (K := S)
        (hS := IntermediateField.sup_def E₁.1.toIntermediateField
          E₂.1.toIntermediateField)
      intro x hx
      rcases hx with hx | hx
      · change sigma (algebraMap E₁.1 S ⟨x, hx⟩) =
            tau (algebraMap E₁.1 S ⟨x, hx⟩)
        rw [← AlgEquiv.restrictNormal_commutes sigma E₁.1,
          ← AlgEquiv.restrictNormal_commutes tau E₁.1, h₁]
      · change sigma (algebraMap E₂.1 S ⟨x, hx⟩) =
            tau (algebraMap E₂.1 S ⟨x, hx⟩)
        rw [← AlgEquiv.restrictNormal_commutes sigma E₂.1,
          ← AlgEquiv.restrictNormal_commutes tau E₂.1, h₂]
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun heq x
  have habelian : IsAbelianGalois k S :=
    { is_comm.comm sigma tau := by
        apply restrict_pair_injective
        apply Prod.ext
        · simp only [map_mul]
          rw [mul_comm]
        · simp only [map_mul]
          rw [mul_comm] }
  exact ⟨⟨S, habelian⟩, le_sup_left, le_sup_right, rfl⟩

/-- A finite family of finite abelian intermediate fields has a finite abelian upper bound. -/
theorem finiteAbelian_upperFinset
    (s : Finset (FiniteAbelianIntermediateField k K)) :
    ∃ M : FiniteAbelianIntermediateField k K,
      ∀ E ∈ s, E.1 ≤ M.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      let M₀ : FiniteGaloisIntermediateField k K := ⊥
      have hM₀ : IsAbelianGalois k M₀.1 := by
        change IsAbelianGalois k (⊥ : IntermediateField k K)
        infer_instance
      exact ⟨⟨M₀, hM₀⟩, by simp⟩
  | @insert E s hEs ih =>
      obtain ⟨M, hM⟩ := ih
      let N := (finiteAbelian_sup E M).1
      refine ⟨N, ?_⟩
      intro F hF
      rw [Finset.mem_insert] at hF
      rcases hF with hF | hF
      · subst F
        exact (finiteAbelian_sup E M).2.1
      · exact (hM F hF).trans (finiteAbelian_sup E M).2.2.1

/-- The inverse system of finite abelian Galois groups, indexed by finite abelian intermediate
fields ordered by reverse inclusion.  It is the pullback of `finGaloisGroupFunctor` along the
forgetful functor from the subtype of finite abelian intermediate fields. -/
noncomputable def finiteAbelianGalFunctor :
    (FiniteAbelianIntermediateField k K)ᵒᵖ ⥤ FiniteGrp :=
  let forgetAbelian :
      (FiniteAbelianIntermediateField k K)ᵒᵖ ⥤
        (FiniteGaloisIntermediateField k K)ᵒᵖ :=
    { obj := fun E => Opposite.op E.unop.1
      map := fun {E₁ E₂} f =>
        (homOfLE (show E₂.unop.1 ≤ E₁.unop.1 from f.unop.le)).op
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  forgetAbelian ⋙ finGaloisGroupFunctor k K

end LocalFieldBasics

end
