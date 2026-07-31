import Otriangle.LFB.GaloisAction.FiniteArtinBaseChange
import Otriangle.LFB.GaloisAction.FiniteNormIntersection

/-!
# Transport of finite Galois norm intersections

This file transports the universal finite abelian norm intersection along a finite Galois field
norm and constructs compatible norm preimages for each finite abelian layer upstairs.

## Main results

- `LocalFieldBasics.finiteAbelianNormIntersection_map_fieldNormUnits_le_of_isGalois`: the field
  norm maps the upstairs universal norm intersection into the downstairs one.
- `LocalFieldBasics.fieldNormUnits_fiber_inter_finiteAbelianNormRange_nonempty_of_isGalois`: a
  downstairs universal norm has a preimage in every finite abelian norm range upstairs.
-/

noncomputable section

namespace LocalFieldBasics

universe u

/-- The field norm along a finite Galois extension maps the upstairs universal finite abelian norm
intersection into the downstairs intersection.

Proved by combining:
- finite abelian base change of each downstairs layer;
- the norm-tower factorization for the base-changed layer. -/
theorem finiteAbelianNormIntersection_map_fieldNormUnits_le_of_isGalois
    {K L : Type u}
    [Field K] [CharZero K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (finiteAbelianNormIntersection L).map
        (fieldNormUnits (k := K) (L := L)) ≤
      finiteAbelianNormIntersection K := by
  let ι := algebraicClosureTowerEquiv (k := K) (L := L)
  rintro y ⟨x, hx, rfl⟩
  apply (mem_finiteAbelianNormIntersection_iff K _).2
  intro E
  have hxE := (mem_finiteAbelianNormIntersection_iff L x).1 hx
    (finiteAbelianLayerBaseChange (k := K) (L := L) ι E)
  obtain ⟨z, rfl⟩ := hxE
  exact fieldNormUnits_baseChange_mem_range
    (k := K) (L := L) (E := E) ι z

/-- For a finite Galois extension of nonarchimedean local fields, a downstairs universal norm has
a preimage in the norm range of every finite abelian layer upstairs.

Proved by combining:
- transport of the upstairs layer into the downstairs algebraic closure;
- a finite Galois normal-closure roof over the transported layer;
- norm transitivity in the towers `K ⊆ L ⊆ R` and `L ⊆ E ⊆ R`. -/
theorem fieldNormUnits_fiber_inter_finiteAbelianNormRange_nonempty_of_isGalois
    {K L : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeExtension K L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K]
    (a : Kˣ) (ha : a ∈ finiteAbelianNormIntersection K)
    (E : FiniteAbelianIntermediateField L (AlgebraicClosure L)) :
    ({x : Lˣ | fieldNormUnits (k := K) (L := L) x = a} ∩
      ((fieldNormUnits (k := L) (L := E.1)).range : Set Lˣ)).Nonempty := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ι := algebraicClosureTowerEquiv (k := K) (L := L)
  letI : IsScalarTower K L E.1 :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional K E.1 := Module.Finite.trans L E.1
  let T0 : IntermediateField K (AlgebraicClosure L) := E.1.1.restrictScalars K
  let e0 : E.1 ≃ₐ[K] T0 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  letI : FiniteDimensional K T0 :=
    Module.Finite.of_surjective e0.toLinearMap e0.surjective
  let T : IntermediateField K (AlgebraicClosure K) :=
    T0.map (ι : AlgebraicClosure L →ₐ[K] AlgebraicClosure K)
  let eT : T0 ≃ₐ[K] T :=
    IntermediateField.equivMap T0
      (ι : AlgebraicClosure L →ₐ[K] AlgebraicClosure K)
  letI : FiniteDimensional K T :=
    FiniteDimensional.of_injective eT.symm.toLinearMap eT.symm.injective
  let R := finiteNormalClosureLayer K T
  have hTR : T ≤ R.toIntermediateField := le_finiteNormalClosureLayer K T
  let jE_K : E.1 →ₐ[K] R :=
    (IntermediateField.inclusion hTR).comp (eT.toAlgHom.comp e0.toAlgHom)
  let jL : L →ₐ[K] R :=
    jE_K.comp ((Algebra.ofId L E.1).restrictScalars K)
  letI : Algebra L R := jL.toAlgebra
  letI : IsScalarTower K L R :=
    IsScalarTower.of_algebraMap_eq (fun x => (jL.commutes x).symm)
  let jE_L : E.1 →ₐ[L] R :=
    { toRingHom := jE_K.toRingHom
      commutes' := fun _ => rfl }
  letI : Algebra E.1 R := jE_L.toAlgebra
  letI : IsScalarTower L E.1 R :=
    IsScalarTower.of_algebraMap_eq (fun x => (jE_L.commutes x).symm)
  letI : FiniteDimensional L R := FiniteDimensional.right K L R
  letI : FiniteDimensional E.1 R := FiniteDimensional.right L E.1 R
  letI : Module.Free L R := Module.Free.of_divisionRing L R
  letI : Module.Free E.1 R := Module.Free.of_divisionRing E.1 R
  have haG : a ∈ finiteGaloisNormIntersection K := by
    rw [finiteGaloisNormIntersection_eq_finiteAbelianNormIntersection K p]
    exact ha
  have haR := (mem_finiteGaloisNormIntersection_iff K a).1 haG R
  obtain ⟨z, hz⟩ := haR
  refine ⟨fieldNormUnits (k := L) (L := R) z, ?_, ?_⟩
  · apply Units.ext
    change Algebra.norm K (Algebra.norm L (z : R)) = (a : K)
    rw [Algebra.norm_norm]
    exact congrArg Units.val hz
  · refine ⟨fieldNormUnits (k := E.1) (L := R) z, ?_⟩
    apply Units.ext
    exact Algebra.norm_norm (R := L) (S := E.1)

end LocalFieldBasics
