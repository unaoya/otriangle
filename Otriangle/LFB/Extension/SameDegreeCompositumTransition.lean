import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Transition maps between common composita

This module constructs two separately aligned algebra homomorphisms between common composita.
One map commutes with the general-extension legs and the other with the comparison legs.  No
equality between the two maps is asserted.

## Main definitions

* `LocalFieldBasics.compositumTransitionGeneral`: a transition aligned with the general legs.
* `LocalFieldBasics.compositumTransitionUnramified`: a transition aligned with the comparison
  legs.
-/

noncomputable section

namespace LocalFieldBasics

universe u

/-- Two embeddings of a finite Galois extension into the same normal overfield have equal field
ranges. -/
private theorem fieldRange_eq_of_isGalois
    {k E Ω : Type*} [Field k] [Field E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [IsGalois k E] [Normal k Ω]
    (i j : E →ₐ[k] Ω) : i.fieldRange = j.fieldRange := by
  let e : E ≃ₐ[k] j.fieldRange := j.equivFieldRange
  letI : Normal k j.fieldRange := Normal.of_algEquiv e
  let σ : j.fieldRange →ₐ[k] Ω := i.comp e.symm.toAlgHom
  have hσ : σ.fieldRange = j.fieldRange :=
    (IntermediateField.normal_iff_forall_fieldRange_eq.mp inferInstance) σ
  calc
    i.fieldRange = σ.fieldRange := by
      ext x
      simp only [AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨e y, by simp [σ, e]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨e.symm y, rfl⟩
    _ = j.fieldRange := hσ

variable {k L₁ L₂ U₁ U₂ : Type u}
  [Field k]
  [Field L₁] [Algebra k L₁] [FiniteDimensional k L₁] [IsGalois k L₁]
  [Field L₂] [Algebra k L₂] [FiniteDimensional k L₂]
  [Field U₁] [Algebra k U₁] [FiniteDimensional k U₁] [IsGalois k U₁]
  [Field U₂] [Algebra k U₂] [FiniteDimensional k U₂]

/-- A raw transition between two common composita.  Both leg maps are used only to prove that the
source compositum has image in the target compositum. -/
private noncomputable def compositumTransitionRaw
    (D₁ : SameDegreeUnramifiedCompositumFieldData k L₁ U₁)
    (D₂ : SameDegreeUnramifiedCompositumFieldData k L₂ U₂)
    (fL : L₁ →ₐ[k] L₂) (fU : U₁ →ₐ[k] U₂) :
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : Algebra U₁ D₁.M := D₁.algebraUM
    letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
    letI : IsGalois k D₁.M := D₁.isGaloisKM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : Algebra U₂ D₂.M := D₂.algebraUM
    letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
    letI : IsGalois k D₂.M := D₂.isGaloisKM
    D₁.M →ₐ[k] D₂.M := by
  letI : Field D₁.M := D₁.fieldM
  letI : Algebra k D₁.M := D₁.algebraKM
  letI : Algebra L₁ D₁.M := D₁.algebraLM
  letI : Algebra U₁ D₁.M := D₁.algebraUM
  letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
  letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
  letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
  letI : IsGalois k D₁.M := D₁.isGaloisKM
  letI : Field D₂.M := D₂.fieldM
  letI : Algebra k D₂.M := D₂.algebraKM
  letI : Algebra L₂ D₂.M := D₂.algebraLM
  letI : Algebra U₂ D₂.M := D₂.algebraUM
  letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
  letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
  letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
  letI : IsGalois k D₂.M := D₂.isGaloisKM
  let a : D₁.M →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let b : D₂.M →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let iL₁ := IsScalarTower.toAlgHom k L₁ D₁.M
  let iU₁ := IsScalarTower.toAlgHom k U₁ D₁.M
  let iL₂ := IsScalarTower.toAlgHom k L₂ D₂.M
  let iU₂ := IsScalarTower.toAlgHom k U₂ D₂.M
  let cL : L₁ →ₐ[k] AlgebraicClosure k := b.comp (iL₂.comp fL)
  let cU : U₁ →ₐ[k] AlgebraicClosure k := b.comp (iU₂.comp fU)
  have hLrange : (a.comp iL₁).fieldRange = cL.fieldRange :=
    fieldRange_eq_of_isGalois (a.comp iL₁) cL
  have hUrange : (a.comp iU₁).fieldRange = cU.fieldRange :=
    fieldRange_eq_of_isGalois (a.comp iU₁) cU
  have hcL : cL.fieldRange ≤ b.fieldRange := by
    rintro x ⟨y, rfl⟩
    exact ⟨iL₂ (fL y), rfl⟩
  have hcU : cU.fieldRange ≤ b.fieldRange := by
    rintro x ⟨y, rfl⟩
    exact ⟨iU₂ (fU y), rfl⟩
  let S : Subalgebra k D₁.M := b.fieldRange.toSubalgebra.comap a
  have hgenerators :
      Set.range (algebraMap L₁ D₁.M) ∪ Set.range (algebraMap U₁ D₁.M) ≤ S := by
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨y, rfl⟩
      change a (iL₁ y) ∈ b.fieldRange
      apply hcL
      rw [← hLrange]
      exact ⟨y, rfl⟩
    · rcases hx with ⟨y, rfl⟩
      change a (iU₁ y) ∈ b.fieldRange
      apply hcU
      rw [← hUrange]
      exact ⟨y, rfl⟩
  have htop : (⊤ : Subalgebra k D₁.M) ≤ S := by
    rw [← D₁.compositum]
    exact Algebra.adjoin_le hgenerators
  have ha_mem (x : D₁.M) : a x ∈ b.fieldRange := by
    exact htop (show x ∈ (⊤ : Subalgebra k D₁.M) from trivial)
  let a' : D₁.M →ₐ[k] b.fieldRange :=
    a.codRestrict b.fieldRange.toSubalgebra ha_mem
  exact b.equivFieldRange.symm.toAlgHom.comp a'

/-- Postcompose an algebra homomorphism by an automorphism of a normal target so that it agrees
with a prescribed embedding on one source leg. -/
private noncomputable def alignAlgHomToNormalTarget
    {k E A B : Type*} [Field k] [Field E] [Field A] [Field B]
    [Algebra k E] [Algebra k A] [Algebra k B] [Normal k B]
    (d : A →ₐ[k] B) (i : E →ₐ[k] A) (t : E →ₐ[k] B) :
    {j : A →ₐ[k] B // j.comp i = t} := by
  let source : E →ₐ[k] B := d.comp i
  let e : source.fieldRange ≃ₐ[k] t.fieldRange :=
    source.equivFieldRange.symm.trans t.equivFieldRange
  let s : B ≃ₐ[k] B := e.liftNormal B
  let j : A →ₐ[k] B := s.toAlgHom.comp d
  refine ⟨j, ?_⟩
  apply AlgHom.ext
  intro x
  change s (source x) = t x
  simpa [s, e, source] using
    (AlgEquiv.liftNormal_commutes e B (source.equivFieldRange x))

/-- A transition between common composita whose triangle with the two general-extension legs
commutes. -/
noncomputable def compositumTransitionGeneral
    (D₁ : SameDegreeUnramifiedCompositumFieldData k L₁ U₁)
    (D₂ : SameDegreeUnramifiedCompositumFieldData k L₂ U₂)
    (fL : L₁ →ₐ[k] L₂) (fU : U₁ →ₐ[k] U₂) :
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra L₁ D₁.M := D₁.algebraLM
    letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra L₂ D₂.M := D₂.algebraLM
    letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
    {d : D₁.M →ₐ[k] D₂.M //
      d.comp (IsScalarTower.toAlgHom k L₁ D₁.M) =
        (IsScalarTower.toAlgHom k L₂ D₂.M).comp fL} := by
  letI : Field D₁.M := D₁.fieldM
  letI : Algebra k D₁.M := D₁.algebraKM
  letI : Algebra L₁ D₁.M := D₁.algebraLM
  letI : Algebra U₁ D₁.M := D₁.algebraUM
  letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
  letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
  letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
  letI : IsGalois k D₁.M := D₁.isGaloisKM
  letI : Field D₂.M := D₂.fieldM
  letI : Algebra k D₂.M := D₂.algebraKM
  letI : Algebra L₂ D₂.M := D₂.algebraLM
  letI : Algebra U₂ D₂.M := D₂.algebraUM
  letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
  letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
  letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
  letI : IsGalois k D₂.M := D₂.isGaloisKM
  let d := compositumTransitionRaw D₁ D₂ fL fU
  exact alignAlgHomToNormalTarget d
    (IsScalarTower.toAlgHom k L₁ D₁.M)
    ((IsScalarTower.toAlgHom k L₂ D₂.M).comp fL)

/-- A transition between common composita whose triangle with the two comparison legs commutes.
It is constructed independently of `compositumTransitionGeneral`. -/
noncomputable def compositumTransitionUnramified
    (D₁ : SameDegreeUnramifiedCompositumFieldData k L₁ U₁)
    (D₂ : SameDegreeUnramifiedCompositumFieldData k L₂ U₂)
    (fL : L₁ →ₐ[k] L₂) (fU : U₁ →ₐ[k] U₂) :
    letI : Field D₁.M := D₁.fieldM
    letI : Algebra k D₁.M := D₁.algebraKM
    letI : Algebra U₁ D₁.M := D₁.algebraUM
    letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
    letI : Field D₂.M := D₂.fieldM
    letI : Algebra k D₂.M := D₂.algebraKM
    letI : Algebra U₂ D₂.M := D₂.algebraUM
    letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
    {d : D₁.M →ₐ[k] D₂.M //
      d.comp (IsScalarTower.toAlgHom k U₁ D₁.M) =
        (IsScalarTower.toAlgHom k U₂ D₂.M).comp fU} := by
  letI : Field D₁.M := D₁.fieldM
  letI : Algebra k D₁.M := D₁.algebraKM
  letI : Algebra L₁ D₁.M := D₁.algebraLM
  letI : Algebra U₁ D₁.M := D₁.algebraUM
  letI : FiniteDimensional k D₁.M := D₁.finiteDimensionalKM
  letI : IsScalarTower k L₁ D₁.M := D₁.scalarTowerKLM
  letI : IsScalarTower k U₁ D₁.M := D₁.scalarTowerKUM
  letI : IsGalois k D₁.M := D₁.isGaloisKM
  letI : Field D₂.M := D₂.fieldM
  letI : Algebra k D₂.M := D₂.algebraKM
  letI : Algebra L₂ D₂.M := D₂.algebraLM
  letI : Algebra U₂ D₂.M := D₂.algebraUM
  letI : FiniteDimensional k D₂.M := D₂.finiteDimensionalKM
  letI : IsScalarTower k L₂ D₂.M := D₂.scalarTowerKLM
  letI : IsScalarTower k U₂ D₂.M := D₂.scalarTowerKUM
  letI : IsGalois k D₂.M := D₂.isGaloisKM
  let d := compositumTransitionRaw D₁ D₂ fL fU
  exact alignAlgHomToNormalTarget d
    (IsScalarTower.toAlgHom k U₁ D₁.M)
    ((IsScalarTower.toAlgHom k U₂ D₂.M).comp fU)

end LocalFieldBasics
