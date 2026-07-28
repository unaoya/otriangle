import Otriangle.LFB.GaloisAction.UnramifiedTateInfNaturality

/-!
# Embedding independence of concrete Tate inflation

This file proves that degree-two concrete Tate inflation into a finite Galois target is
independent of the chosen base-field embedding.  The key input is the usual triviality of inner
automorphisms on degree-two group cohomology, proved directly on inhomogeneous cocycles.

## Main results

* `LocalFieldBasics.unramifiedTateInf_algEquiv`: inflation along a field automorphism is the
  identity.
* `LocalFieldBasics.unramifiedTateInf_algHom_independent`: two embeddings into the same finite
  Galois target induce the same inflation map.
* The `…OfCoeff` companion of each of the two, valid for a base field in any universe.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-- The coefficient morphism accompanying conjugation by `s⁻¹` on a group.

The underlying linear map is the action of `s`; equivariance follows from the identity
`s (s⁻¹ g s) = g s`. -/
private def innerActionHom
    {k G : Type u} [CommRing k] [Group G]
    (A : Rep k G) (s : G) :
    Rep.res (MulAut.conj s⁻¹).toMonoidHom A ⟶ A := by
  refine Rep.ofHom ⟨A.ρ s, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  simp only [MonoidHom.comp_apply, LinearMap.comp_apply]
  calc
    A.ρ s (A.ρ ((MulAut.conj s⁻¹).toMonoidHom g) x) =
        A.ρ (s * ((MulAut.conj s⁻¹).toMonoidHom g)) x := by
      exact congrArg (fun f => f x) (A.ρ.map_mul s _).symm
    _ = A.ρ (g * s) x := by simp [mul_assoc]
    _ = A.ρ g (A.ρ s x) := by
      exact congrArg (fun f => f x) (A.ρ.map_mul g s)

/-- Conjugation by a group element, together with its action on coefficients, induces the
identity on degree-two group cohomology.

For a cocycle `c`, the difference from its conjugate is the coboundary of
`b(g) = c(s, s⁻¹ g s) - c(g, s)`. -/
private theorem groupCohomology_map_inner_eq_id
    {k G : Type u} [CommRing k] [Group G]
    (A : Rep k G) (s : G) :
    groupCohomology.map (MulAut.conj s⁻¹).toMonoidHom
        (innerActionHom A s) 2 = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  refine groupCohomology.H2_induction_on x ?_
  intro c
  rw [groupCohomology.H2π_comp_map_apply]
  change groupCohomology.H2π A
      (groupCohomology.mapCocycles₂ (MulAut.conj s⁻¹).toMonoidHom
        (innerActionHom A s) c) = groupCohomology.H2π A c
  apply (groupCohomology.H2π_eq_iff _ _).2
  rw [groupCohomology.coboundaries₂]
  let b : G → A := fun g => c (s, s⁻¹ * g * s) - c (g, s)
  refine ⟨b, ?_⟩
  funext gh
  obtain ⟨g, h⟩ := gh
  simp only [groupCohomology.d₁₂_hom_apply, Pi.sub_apply]
  have hmap_apply :
      (groupCohomology.mapCocycles₂ (MulAut.conj s⁻¹).toMonoidHom
        (innerActionHom A s) c : G × G → A) (g, h) =
        A.ρ s (c ((MulAut.conj s⁻¹) g, (MulAut.conj s⁻¹) h)) := by
    rfl
  rw [hmap_apply]
  simp only [MulAut.conj_apply, inv_inv]
  change A.ρ g (b h) - b (g * h) + b g =
    A.ρ s (c (s⁻¹ * g * s, s⁻¹ * h * s)) - c (g, h)
  have hc := (groupCohomology.mem_cocycles₂_iff c).1 c.2
  dsimp only [b]
  have h1 := hc s (s⁻¹ * g * s) (s⁻¹ * h * s)
  have h2 := hc g s (s⁻¹ * h * s)
  have h3 := hc g h s
  simp [mul_assoc] at h1 h2
  rw [map_sub]
  have h1' : A.ρ s (c (s⁻¹ * g * s, s⁻¹ * h * s)) =
      c (g * s, s⁻¹ * h * s) + c (s, s⁻¹ * g * s) -
        c (s, s⁻¹ * (g * h) * s) := by
    apply (eq_sub_iff_add_eq).2
    simpa only [mul_assoc] using h1.symm
  have h2' : A.ρ g (c (s, s⁻¹ * h * s)) =
      c (g * s, s⁻¹ * h * s) + c (g, s) - c (g, h * s) := by
    apply (eq_sub_iff_add_eq).2
    simpa only [mul_assoc] using h2.symm
  have h3' : A.ρ g (c (h, s)) =
      c (g * h, s) + c (g, h) - c (g, h * s) := by
    apply (eq_sub_iff_add_eq).2
    exact h3.symm
  rw [h1', h2', h3']
  abel

/-- For an automorphism of a finite Galois extension, the embedding-based restriction map on
automorphism groups is conjugation by the inverse automorphism. -/
private theorem towerAutHom_algEquiv
    {k V : Type*} [Field k] [Field V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    (s : V ≃ₐ[k] V) :
    towerAutHom s.toAlgHom = (MulAut.conj s⁻¹).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  apply AlgEquiv.ext
  intro x
  apply s.injective
  calc
    s (towerAutHom s.toAlgHom g x) = g (s x) :=
      towerAutHom_commutes s.toAlgHom g x
    _ = s (((MulAut.conj s⁻¹).toMonoidHom g) x) := by
      change g (s x) = s ((s⁻¹ * g * s) x)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      exact (s.apply_symm_apply (g (s x))).symm

/-- For an automorphism of a finite Galois extension, the unit-coefficient map underlying
concrete Tate inflation is the coefficient action used with inner conjugation. -/
private theorem towerUnitsHomOfCoeff_algEquiv_linear
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k V : Type u} [Field k] [Field V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    (s : V ≃ₐ[k] V) :
    (towerUnitsHomOfCoeff R s.toAlgHom).hom.toLinearMap =
      (innerActionHom (galUnitsOfCoeff R k V) s).hom.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- Concrete degree-two Tate inflation along a base-field automorphism is the identity.

This transports the cocycle-level inner-invariance theorem through the positive-degree
Tate-to-group-cohomology comparison. -/
theorem unramifiedTateInfOfCoeff_algEquiv
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    (s : V ≃ₐ[k] V) :
    unramifiedTateInfOfCoeff R s.toAlgHom =
      AddMonoidHom.id ↑(tateCohomology (galUnitsOfCoeff R k V) 2) := by
  let e := (TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R k V)
  have hmap := groupCohomology.map_congr
    (towerAutHom_algEquiv s)
    (towerUnitsHomOfCoeff_algEquiv_linear R s) 2
  rw [groupCohomology_map_inner_eq_id] at hmap
  apply AddMonoidHom.ext
  intro x
  change e.inv
      (groupCohomology.map (towerAutHom s.toAlgHom)
        (towerUnitsHomOfCoeff R s.toAlgHom) 2 (e.hom x)) = x
  rw [hmap]
  exact e.hom_inv_id_apply x

/-- Concrete degree-two Tate inflation along a base-field automorphism is the identity.

This transports the cocycle-level inner-invariance theorem through the positive-degree
Tate-to-group-cohomology comparison. -/
theorem unramifiedTateInf_algEquiv
    {k V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    (s : V ≃ₐ[k] V) :
    unramifiedTateInf s.toAlgHom =
      AddMonoidHom.id ↑(tateCohomology (galUnits k V) 2) :=
  unramifiedTateInfOfCoeff_algEquiv ℤ s

/-- A target automorphism carrying one base-field embedding to another.

It is obtained by identifying the two field ranges and extending that equivalence through the
normal target. -/
private noncomputable def algHomComparisonAut
    {k E V : Type*} [Field k] [Field E] [Field V]
    [Algebra k E] [Algebra k V] [Normal k V]
    (i j : E →ₐ[k] V) : V ≃ₐ[k] V :=
  (i.equivFieldRange.symm.trans j.equivFieldRange).liftNormal V

/-- The comparison automorphism sends the first embedding to the second embedding. -/
private theorem algHomComparisonAut_comp
    {k E V : Type*} [Field k] [Field E] [Field V]
    [Algebra k E] [Algebra k V] [Normal k V]
    (i j : E →ₐ[k] V) :
    (algHomComparisonAut i j).toAlgHom.comp i = j := by
  apply AlgHom.ext
  intro x
  change algHomComparisonAut i j (i x) = j x
  simpa [algHomComparisonAut] using
    (AlgEquiv.liftNormal_commutes
      (i.equivFieldRange.symm.trans j.equivFieldRange) V
      (i.equivFieldRange x))

/-- Any two base-field embeddings into the same finite Galois target induce the same concrete
degree-two Tate inflation map.

The embeddings themselves need not be equal: a target automorphism compares them, and inflation
along that automorphism is the identity. -/
theorem unramifiedTateInfOfCoeff_algHom_independent
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k E V : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    [ValuativeExtension k E]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    (i j : E →ₐ[k] V) :
    unramifiedTateInfOfCoeff R i = unramifiedTateInfOfCoeff R j := by
  let s := algHomComparisonAut i j
  have hs : s.toAlgHom.comp i = j := algHomComparisonAut_comp i j
  rw [← hs, unramifiedTateInfOfCoeff_comp, unramifiedTateInfOfCoeff_algEquiv]
  rfl

/-- Any two base-field embeddings into the same finite Galois target induce the same concrete
degree-two Tate inflation map.

The embeddings themselves need not be equal: a target automorphism compares them, and inflation
along that automorphism is the identity. -/
theorem unramifiedTateInf_algHom_independent
    {k E V : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    [ValuativeExtension k E]
    [Field V] [ValuativeRel V] [TopologicalSpace V]
    [IsNonarchimedeanLocalField V]
    [Algebra k V] [FiniteDimensional k V] [IsGalois k V]
    [ValuativeExtension k V]
    (i j : E →ₐ[k] V) :
    unramifiedTateInf i = unramifiedTateInf j :=
  unramifiedTateInfOfCoeff_algHom_independent ℤ i j

end LocalFieldBasics
