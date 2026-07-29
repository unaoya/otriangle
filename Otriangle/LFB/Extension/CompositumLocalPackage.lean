import Otriangle.LFB.Extension.FiniteExtensionLocalPackage

/-!
# Local-field structures on the common compositum

This file equips the carrier of `sameDegreeUnramifiedCompositum` with the spectral valuation
inherited from its finite extension of the general leg.  The resulting package records the local
field structure, valuation extensions along the relevant towers, and the composite p-adic algebra
data needed by invariant calculations.

The module also exposes the restriction homomorphism from the relative Galois group to the Galois
group of the other compositum leg, together with its equivariant map on unit coefficients.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-! ## Actual-field base change maps -/

/-- Restrict an automorphism over one compositum leg to the other, normal, leg. -/
noncomputable def compositumRestrictionHom
    {k L U M : Type*} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M] [Normal k U] :
    (M ≃ₐ[L] M) →* (U ≃ₐ[k] U) :=
  IntermediateField.restrictRestrictAlgEquivMapHom k U L M

/-- Extension of units from one compositum leg to the total field, equivariant for restriction of
relative automorphisms to that leg.

All four fields share one universe because `galUnits` does: its `Rep ℤ (L ≃ₐ[k] L)` places the
base field and the extension in a common universe. -/
noncomputable def compositumUnitsHom
    {k L U M : Type u} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U] :
    Rep.res (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (galUnits k U) ⟶ galUnits L M := by
  let fA : Additive Uˣ →+ Additive Mˣ :=
    MonoidHom.toAdditive (Units.map (algebraMap U M).toMonoidHom)
  let fL : (galUnits k U) →ₗ[ℤ] (galUnits L M) := fA.toIntLinearMap
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Units.ext
  change algebraMap U M
      ((compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) g)
        (((show Additive Uˣ from x).toMul : Uˣ) : U)) =
    g (algebraMap U M (((show Additive Uˣ from x).toMul : Uˣ) : U))
  exact (MulSemiringAction.toAlgEquiv k M g).restrictNormal_commutes U _

/-- Extension of units from one compositum leg to the total field, equivariant for restriction of
relative automorphisms to that leg, over an integer coefficient ring. -/
noncomputable def compositumUnitsHomOfCoeff
    (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
    {k L U M : Type u} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    [FiniteDimensional k U] [IsGalois k U] :
    Rep.res (compositumRestrictionHom (k := k) (L := L) (U := U) (M := M))
        (galUnitsOfCoeff R k U) ⟶ galUnitsOfCoeff R L M := by
  let fA : Additive Uˣ →+ Additive Mˣ :=
    MonoidHom.toAdditive (Units.map (algebraMap U M).toMonoidHom)
  let fL : (galUnitsOfCoeff R k U) →ₗ[R] (galUnitsOfCoeff R L M) := coeffAddLinearMap fA
  refine Rep.ofHom ⟨fL, ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply (Additive.toMul (α := Mˣ)).injective
  apply Units.ext
  change algebraMap U M
      ((compositumRestrictionHom (k := k) (L := L) (U := U) (M := M) g)
        ((Additive.toMul (α := Uˣ) x : Uˣ) : U)) =
    g (algebraMap U M ((Additive.toMul (α := Uˣ) x : Uˣ) : U))
  exact (MulSemiringAction.toAlgEquiv k M g).restrictNormal_commutes U _

/-! ## Public compositum package -/

/-- Local-field tower data for a finite Galois compositum over the general leg. -/
structure CompositumLocalFieldPackage
    (k L M : Type*)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Field M] [Algebra k M] [Algebra L M]
    [FiniteDimensional k M] [FiniteDimensional L M]
    [IsScalarTower k L M] [IsGalois k M] where
  /-- The spectral valuative relation on the compositum. -/
  [valuativeRelM : ValuativeRel M]
  /-- The topology induced by the spectral norm on the compositum. -/
  [topologicalSpaceM : TopologicalSpace M]
  /-- The compositum is a nonarchimedean local field. -/
  [localFieldM : IsNonarchimedeanLocalField M]
  /-- The compositum valuation extends the valuation on the general leg. -/
  [valuativeExtensionLM : ValuativeExtension L M]
  /-- The compositum valuation extends the valuation on the common base. -/
  [valuativeExtensionKM : ValuativeExtension k M]
  /-- The compositum is Galois over the general leg. -/
  [isGaloisLM : IsGalois L M]

/- 宇宙について: 各主張の `…General` 版は `GaloisAction/InvGeneral.lean` の体論的データ
`sameDegreeUnramifiedCompositumFieldData` だけを消費するので、任意宇宙の基礎体で成り立つ。
接尾辞のない版は `sameDegreeUnramifiedCompositum`（Tate コホモロジーの脚が係数環 `ℤ : Type 0`・
Galois 群・単数加群を同一宇宙に縛るため `Type 0` 固定）についての言明で、下流がその定義を
定義的に展開して使うため語句をそのまま保ち、証明を `…General` 版へ委譲する。 -/

/-- Equip the same-degree common compositum with characteristic-neutral local-field tower
structures.  Universe-polymorphic form, stated for the field-theoretic compositum data. -/
noncomputable def sameDegreeCompositumLocalFieldPackageGeneral
    {k L U : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    CompositumLocalFieldPackage k L D.M := by
  let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := finiteExtensionLocalPackage L D.M
  letI : ValuativeRel D.M := P.valuativeRelE
  letI : TopologicalSpace D.M := P.topologicalSpaceE
  letI : IsNonarchimedeanLocalField D.M := P.localFieldE
  letI : ValuativeExtension L D.M := P.valuativeExtensionKE
  letI : ValuativeExtension k D.M :=
    valuativeExtension_trans_of_tower (A := k) (K := L) (E := D.M)
  letI : IsGalois L D.M := IsGalois.tower_top_of_isGalois k L D.M
  exact
    { valuativeRelM := inferInstance
      topologicalSpaceM := inferInstance
      localFieldM := inferInstance
      valuativeExtensionLM := inferInstance
      valuativeExtensionKM := inferInstance
      isGaloisLM := inferInstance }

/-- Equip the same-degree common compositum with characteristic-neutral local-field tower
structures. -/
noncomputable def sameDegreeCompositumLocalFieldPackage
    {k L U : Type}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    CompositumLocalFieldPackage k L D.M :=
  sameDegreeCompositumLocalFieldPackageGeneral hU hdegree

/-- Local-field and p-adic tower data for a finite Galois compositum over the general leg. -/
structure CompositumLocalPackage
    (p : ℕ) [Fact p.Prime] (k L M : Type*)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Field M] [Algebra k M] [Algebra L M]
    [FiniteDimensional k M] [FiniteDimensional L M]
    [IsScalarTower k L M] [IsGalois k M]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] where
  /-- The spectral valuative relation on the compositum. -/
  [valuativeRelM : ValuativeRel M]
  /-- The topology induced by the spectral norm on the compositum. -/
  [topologicalSpaceM : TopologicalSpace M]
  /-- The compositum is a nonarchimedean local field. -/
  [localFieldM : IsNonarchimedeanLocalField M]
  /-- The compositum valuation extends the valuation on the general leg. -/
  [valuativeExtensionLM : ValuativeExtension L M]
  /-- The compositum valuation extends the valuation on the common base. -/
  [valuativeExtensionKM : ValuativeExtension k M]
  /-- The compositum is Galois over the general leg. -/
  [isGaloisLM : IsGalois L M]
  /-- The composite p-adic algebra structure on the compositum. -/
  [algebraQpM : Algebra ℚ_[p] M]
  /-- Compatibility of the p-adic algebra with the tower through `L`. -/
  [scalarTowerQpLM : IsScalarTower ℚ_[p] L M]
  /-- Compatibility of the p-adic algebra with the tower through `k`. -/
  [scalarTowerQpKM : IsScalarTower ℚ_[p] k M]
  /-- The compositum is finite-dimensional over the p-adic field. -/
  [finiteDimensionalQpM : FiniteDimensional ℚ_[p] M]
  /-- The compositum valuation extends the p-adic valuation. -/
  [valuativeExtensionQpM : ValuativeExtension ℚ_[p] M]

variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Equip the same-degree common compositum with local-field and p-adic tower structures.
Universe-polymorphic form, stated for the field-theoretic compositum data. -/
noncomputable def sameDegreeCompositumLocalPackageGeneral
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    CompositumLocalPackage p k L D.M := by
  let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackageGeneral hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  letI : Algebra ℚ_[p] D.M :=
    ((algebraMap L D.M).comp (algebraMap ℚ_[p] L)).toAlgebra
  letI : IsScalarTower ℚ_[p] L D.M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℚ_[p] k D.M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L D.M (algebraMap ℚ_[p] L x) =
        algebraMap k D.M (algebraMap ℚ_[p] k x)
      rw [IsScalarTower.algebraMap_apply ℚ_[p] k L,
        IsScalarTower.algebraMap_apply k L D.M]
  letI : FiniteDimensional ℚ_[p] D.M := FiniteDimensional.trans ℚ_[p] L D.M
  letI : ValuativeExtension ℚ_[p] D.M :=
    valuativeExtension_trans_of_tower (A := ℚ_[p]) (K := L) (E := D.M)
  exact
    { valuativeRelM := P.valuativeRelM
      topologicalSpaceM := P.topologicalSpaceM
      localFieldM := P.localFieldM
      valuativeExtensionLM := P.valuativeExtensionLM
      valuativeExtensionKM := P.valuativeExtensionKM
      isGaloisLM := P.isGaloisLM
      algebraQpM := inferInstance
      scalarTowerQpLM := inferInstance
      scalarTowerQpKM := inferInstance
      finiteDimensionalQpM := inferInstance
      valuativeExtensionQpM := inferInstance }

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- Equip the same-degree common compositum with local-field and p-adic tower structures. -/
noncomputable def sameDegreeCompositumLocalPackage
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra k D.M := D.algebraKM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional k D.M := D.finiteDimensionalKM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    letI : IsScalarTower k L D.M := D.scalarTowerKLM
    letI : IsGalois k D.M := D.isGaloisKM
    CompositumLocalPackage p k L D.M :=
  sameDegreeCompositumLocalPackageGeneral p hU hdegree

end LocalFieldBasics
