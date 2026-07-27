import Otriangle.LFB.GaloisAction.GaloisRestriction
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Transport of absolute Galois groups along field equivalences

For a field equivalence `e : k ≃+* k'` this file constructs the induced continuous
multiplicative equivalence of absolute Galois groups
(`absoluteGaloisEquivOfRingEquiv`, by semilinear conjugation with a chosen extension of
`e` to algebraic closures) and its descent to topological abelianizations
(`galAbelianizationEquivOfRingEquiv`).  The two available extensions of `e` and `e.symm`
compose to an inner automorphism, which dies in the abelianization, so the descended
equivalence is canonical.  `ℚ_p`-algebra wrappers matching the blueprint signatures are
provided.  Compare Serre, *Local Fields*, XIII §1.

## Main results

* `LocalFieldBasics.absoluteGaloisConjHom_continuous`: Krull continuity of semilinear
  conjugation.
* `LocalFieldBasics.absoluteGaloisEquivOfRingEquiv`: the equivalence `G_k ≃ₜ* G_k'`.
* `LocalFieldBasics.galAbelianizationEquivOfRingEquiv`: descent `G_k^ab ≃ₜ* G_k'^ab`.
* `LocalFieldBasics.absoluteGaloisEquivOfAlgEquiv`,
  `LocalFieldBasics.galAbelianizationEquivOfAlgEquiv`: `ℚ_p`-algebra wrappers.
-/

noncomputable section

namespace LocalFieldBasics


variable {k k' : Type*} [Field k] [Field k']

/-- Conjugation of absolute Galois groups by a semilinear closure comparison. -/
noncomputable def absoluteGaloisConjHom (e : k ≃+* k')
    (ê : AlgebraicClosure k ≃+* AlgebraicClosure k')
    (he : ∀ c, ê (algebraMap k (AlgebraicClosure k) c) =
      algebraMap k' (AlgebraicClosure k') (e c)) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k') where
  toFun σ :=
    { toRingEquiv := (ê.symm.trans σ.toRingEquiv).trans ê
      commutes' := fun c' => by
        have hsymm : ê.symm (algebraMap k' (AlgebraicClosure k') c') =
            algebraMap k (AlgebraicClosure k) (e.symm c') := by
          apply ê.injective
          rw [RingEquiv.apply_symm_apply, he, e.apply_symm_apply]
        show ê (σ (ê.symm (algebraMap k' (AlgebraicClosure k') c'))) = _
        rw [hsymm, σ.commutes, he, e.apply_symm_apply] }
  map_one' := by
    ext x
    show ê ((1 : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (ê.symm x)) = x
    exact ê.apply_symm_apply x
  map_mul' σ τ := by
    ext x
    show ê ((σ * τ) (ê.symm x)) = ê (σ (ê.symm (ê (τ (ê.symm x)))))
    rw [ê.symm_apply_apply]
    rfl

/-- Continuity of semilinear conjugation for the Krull topologies. -/
theorem absoluteGaloisConjHom_continuous (e : k ≃+* k')
    (ê : AlgebraicClosure k ≃+* AlgebraicClosure k')
    (he : ∀ c, ê (algebraMap k (AlgebraicClosure k) c) =
      algebraMap k' (AlgebraicClosure k') (e c)) :
    Continuous (absoluteGaloisConjHom (k := k) (k' := k') e ê he) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  rw [krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hEfin, hEsub⟩ := hU
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  let b := Module.finBasis k' E
  let S : Set (AlgebraicClosure k) := Set.range fun i => ê.symm (E.val (b i))
  haveI : Finite S := Set.finite_range _
  refine ⟨IntermediateField.adjoin k S, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsIntegral.isIntegral x)
  · intro σ hσ
    apply hEsub
    intro x
    obtain ⟨x, hx⟩ := x
    show ê (σ (ê.symm x)) = x
    have hgen : ∀ i, σ (ê.symm (E.val (b i))) = ê.symm (E.val (b i)) := by
      intro i
      have hmem : ê.symm (E.val (b i)) ∈ IntermediateField.adjoin k S :=
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      exact hσ ⟨_, hmem⟩
    -- expand x in the k'-basis; ê.symm is e.symm-semilinear
    have hsymm : ∀ c', ê.symm (algebraMap k' (AlgebraicClosure k') c') =
        algebraMap k (AlgebraicClosure k) (e.symm c') := by
      intro c'
      apply ê.injective
      rw [RingEquiv.apply_symm_apply, he, e.apply_symm_apply]
    have hsum : (E.val : E →ₐ[k'] AlgebraicClosure k')
        (∑ i, (b.repr ⟨x, hx⟩) i • b i) = x := by
      rw [b.sum_repr ⟨x, hx⟩]; rfl
    have hfix : σ (ê.symm x) = ê.symm x := by
      rw [← hsum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hsymm, AlgEquiv.commutes,
        hgen i]
    rw [hfix]
    exact ê.apply_symm_apply x

/-- The chosen semilinear comparison of algebraic closures extending `e`. -/
noncomputable def algebraicClosureEquivOfRingEquiv (e : k ≃+* k') :
    AlgebraicClosure k ≃+* AlgebraicClosure k' :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure k) (AlgebraicClosure k') e

/-- The lifted closure equivalence extends `e` on the embedded base field. -/
theorem algebraicClosureEquivOfRingEquiv_algebraMap (e : k ≃+* k') (c : k) :
    algebraicClosureEquivOfRingEquiv (k := k) (k' := k') e
        (algebraMap k (AlgebraicClosure k) c) =
      algebraMap k' (AlgebraicClosure k') (e c) :=
  IsAlgClosure.equivOfEquiv_algebraMap
    (L := AlgebraicClosure k) (M := AlgebraicClosure k') e c

/-- The inverse of the lifted closure equivalence extends `e.symm` on the embedded base field. -/
theorem algebraicClosureEquivOfRingEquiv_symm_algebraMap (e : k ≃+* k') (c' : k') :
    (algebraicClosureEquivOfRingEquiv (k := k) (k' := k') e).symm
        (algebraMap k' (AlgebraicClosure k') c') =
      algebraMap k (AlgebraicClosure k) (e.symm c') := by
  apply (algebraicClosureEquivOfRingEquiv (k := k) (k' := k') e).injective
  rw [RingEquiv.apply_symm_apply, algebraicClosureEquivOfRingEquiv_algebraMap,
    e.apply_symm_apply]

/-- **Semilinear absolute-Galois equivalence** attached to a field equivalence. -/
noncomputable def absoluteGaloisEquivOfRingEquiv (e : k ≃+* k') :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k') where
  toFun := absoluteGaloisConjHom (k := k) (k' := k') e
    (algebraicClosureEquivOfRingEquiv e)
    (algebraicClosureEquivOfRingEquiv_algebraMap e)
  invFun := absoluteGaloisConjHom (k := k') (k' := k) e.symm
    (algebraicClosureEquivOfRingEquiv e).symm
    (algebraicClosureEquivOfRingEquiv_symm_algebraMap e)
  left_inv σ := by
    ext x
    show (algebraicClosureEquivOfRingEquiv e).symm
        ((algebraicClosureEquivOfRingEquiv e)
          (σ ((algebraicClosureEquivOfRingEquiv e).symm
            ((algebraicClosureEquivOfRingEquiv e) x)))) = σ x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv σ := by
    ext x
    show (algebraicClosureEquivOfRingEquiv e)
        ((algebraicClosureEquivOfRingEquiv e).symm
          (σ ((algebraicClosureEquivOfRingEquiv e)
            ((algebraicClosureEquivOfRingEquiv e).symm x)))) = σ x
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' := map_mul _
  continuous_toFun := absoluteGaloisConjHom_continuous _ _ _
  continuous_invFun := absoluteGaloisConjHom_continuous _ _ _

/-- Forward abelianized map attached to a field equivalence. -/
noncomputable def galAbelianizationHomOfRingEquiv (e : k ≃+* k') :
    ContinuousMonoidHom
      (TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      (TopologicalAbelianization (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k')) :=
  (topologicalAbelianizationLift
    (topologicalAbelianizationMk.comp
      { toMonoidHom := absoluteGaloisConjHom (k := k) (k' := k') e
          (algebraicClosureEquivOfRingEquiv e)
          (algebraicClosureEquivOfRingEquiv_algebraMap e)
        continuous_toFun := absoluteGaloisConjHom_continuous _ _ _ })).1

/-- Coset-level formula for the abelianized conjugation homomorphism. -/
theorem galAbelianizationHomOfRingEquiv_mk (e : k ≃+* k')
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    galAbelianizationHomOfRingEquiv (k := k) (k' := k') e
        (topologicalAbelianizationMk σ) =
      topologicalAbelianizationMk
        (absoluteGaloisConjHom (k := k) (k' := k') e
          (algebraicClosureEquivOfRingEquiv e)
          (algebraicClosureEquivOfRingEquiv_algebraMap e) σ) :=
  topologicalAbelianizationLift_apply_mk _ σ

/-- Composing two semilinear conjugations along mutually inverse field equivalences is an
inner automorphism of the absolute Galois group. -/
theorem absoluteGaloisConjHom_comp_inner (e : k ≃+* k')
    (u : AlgebraicClosure k ≃+* AlgebraicClosure k')
    (hu : ∀ c, u (algebraMap k (AlgebraicClosure k) c) =
      algebraMap k' (AlgebraicClosure k') (e c))
    (v : AlgebraicClosure k' ≃+* AlgebraicClosure k)
    (hv : ∀ c', v (algebraMap k' (AlgebraicClosure k') c') =
      algebraMap k (AlgebraicClosure k) (e.symm c'))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteGaloisConjHom (k := k') (k' := k) e.symm v hv
        (absoluteGaloisConjHom (k := k) (k' := k') e u hu σ) =
      (AlgEquiv.ofRingEquiv (f := u.trans v)
          (fun c => by
            show v (u (algebraMap k (AlgebraicClosure k) c)) = _
            rw [hu, hv, e.symm_apply_apply])) * σ *
        (AlgEquiv.ofRingEquiv (f := u.trans v)
          (fun c => by
            show v (u (algebraMap k (AlgebraicClosure k) c)) = _
            rw [hu, hv, e.symm_apply_apply]))⁻¹ := by
  ext x
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rfl

/-- **Equivalence of abelianized absolute Galois groups** attached to a field
equivalence. -/
noncomputable def galAbelianizationEquivOfRingEquiv (e : k ≃+* k') :
    TopologicalAbelianization (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      TopologicalAbelianization (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k') := by
  have hinv₁ : (galAbelianizationHomOfRingEquiv (k := k') (k' := k) e.symm).comp
      (galAbelianizationHomOfRingEquiv (k := k) (k' := k') e) =
      ContinuousMonoidHom.id _ := by
    apply topologicalAbelianization_lift_unique
    ext σ
    show galAbelianizationHomOfRingEquiv (k := k') (k' := k) e.symm
        (galAbelianizationHomOfRingEquiv (k := k) (k' := k') e
          (topologicalAbelianizationMk σ)) = topologicalAbelianizationMk σ
    rw [galAbelianizationHomOfRingEquiv_mk, galAbelianizationHomOfRingEquiv_mk,
      absoluteGaloisConjHom_comp_inner]
    exact topologicalAbelianizationMk_conj _ _
  have hinv₂ : (galAbelianizationHomOfRingEquiv (k := k) (k' := k') e).comp
      (galAbelianizationHomOfRingEquiv (k := k') (k' := k) e.symm) =
      ContinuousMonoidHom.id _ := by
    apply topologicalAbelianization_lift_unique
    ext σ'
    show galAbelianizationHomOfRingEquiv (k := k) (k' := k') e
        (galAbelianizationHomOfRingEquiv (k := k') (k' := k) e.symm
          (topologicalAbelianizationMk σ')) = topologicalAbelianizationMk σ'
    have hcomp := absoluteGaloisConjHom_comp_inner (k := k') (k' := k) e.symm
      (algebraicClosureEquivOfRingEquiv e.symm)
      (algebraicClosureEquivOfRingEquiv_algebraMap e.symm)
      (algebraicClosureEquivOfRingEquiv e)
      (fun c => by
        rw [RingEquiv.symm_symm]
        exact algebraicClosureEquivOfRingEquiv_algebraMap e c) σ'
    rw [galAbelianizationHomOfRingEquiv_mk, galAbelianizationHomOfRingEquiv_mk]
    exact (congrArg topologicalAbelianizationMk hcomp).trans
      (topologicalAbelianizationMk_conj _ _)
  exact
    { toFun := galAbelianizationHomOfRingEquiv (k := k) (k' := k') e
      invFun := galAbelianizationHomOfRingEquiv (k := k') (k' := k) e.symm
      left_inv := fun x => DFunLike.congr_fun hinv₁ x
      right_inv := fun x => DFunLike.congr_fun hinv₂ x
      map_mul' := map_mul _
      continuous_toFun := (galAbelianizationHomOfRingEquiv e).continuous
      continuous_invFun := (galAbelianizationHomOfRingEquiv e.symm).continuous }


section PadicWrappers

/-- **Semilinear absolute-Galois equivalence** attached to a `ℚ_p`-algebra equivalence of
p-adic fields (blueprint signature wrapper). -/
noncomputable def absoluteGaloisEquivOfAlgEquiv
    (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k') :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k') :=
  absoluteGaloisEquivOfRingEquiv (k := k) (k' := k') (e : k ≃+* k')

/-- **Equivalence of abelianized absolute Galois groups** attached to a `ℚ_p`-algebra
equivalence of p-adic fields (blueprint signature wrapper). -/
noncomputable def galAbelianizationEquivOfAlgEquiv
    (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra ℚ_[p] k']
    (e : k ≃ₐ[ℚ_[p]] k') :
    TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃ₜ*
      TopologicalAbelianization
        (AlgebraicClosure k' ≃ₐ[k'] AlgebraicClosure k') :=
  galAbelianizationEquivOfRingEquiv (k := k) (k' := k') (e : k ≃+* k')

end PadicWrappers

end LocalFieldBasics
