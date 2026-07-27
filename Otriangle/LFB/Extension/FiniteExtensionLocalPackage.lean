import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Local-field structures on finite extensions

This file equips a finite extension of a nonarchimedean local field with the spectral valuation.
The public package records only the induced valuative relation, topology, local-field structure,
and compatibility with the base valuation.  In particular, it does not choose any additional
p-adic algebra or module structures on the extension.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-! ## Spectral valuation on a finite extension -/

/-- The nontrivial normed-field structure induced by the valuation of a local field. -/
@[implicit_reducible]
private def finiteExtensionBaseNormedField {K : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    NontriviallyNormedField K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : Valued K (ValueGroupWithZero K) := inferInstance
  letI : Valuation.RankOne Valued.v := by
    change Valuation.RankOne (valuation K)
    infer_instance
  exact Valued.toNontriviallyNormedField K (ValueGroupWithZero K)

/-- The spectral normed-field structure on a finite extension of a local field. -/
@[implicit_reducible]
private def finiteExtensionNormedField {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] : NontriviallyNormedField E := by
  let alg : Algebra K E := inferInstance
  let fd : FiniteDimensional K E := inferInstance
  letI := finiteExtensionBaseNormedField (K := K)
  letI : Algebra K E := alg
  letI : FiniteDimensional K E := fd
  exact spectralNorm.nontriviallyNormedField K E

/-- The spectral norm on a finite extension of a local field is ultrametric. -/
private theorem finiteExtensionIsUltrametricDist {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    IsUltrametricDist E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := K) (L := E))

/-- The valuative relation induced by the spectral valuation. -/
@[implicit_reducible]
private def finiteExtensionValuativeRel {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] : ValuativeRel E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
  exact ValuativeRel.ofValuation NormedField.valuation

/-- The spectral-norm topology is the topology of the spectral valuation. -/
private theorem finiteExtensionIsValuativeTopology {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
    letI := finiteExtensionValuativeRel (K := K) (E := E)
    IsValuativeTopology E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
  letI := finiteExtensionValuativeRel (K := K) (E := E)
  letI : Valued E NNReal := NormedField.toValued
  letI : (NormedField.valuation (K := E)).Compatible :=
    Valuation.Compatible.ofValuation (NormedField.valuation (K := E))
  apply IsValuativeTopology.of_zero
  intro s
  rw [Filter.hasBasis_iff.mp (Valued.hasBasis_nhds_zero E NNReal) s]
  rw [show Valued.v = NormedField.valuation (K := E) from rfl]
  simpa only [true_and, sub_zero] using
    (NormedField.valuation.exists_setOf_restrict_le_iff (0 : E) s)

/-- A finite-dimensional spectral-norm extension of a local field is locally compact. -/
private theorem finiteExtensionLocallyCompact {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    LocallyCompactSpace E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  exact LocallyCompactSpace.of_finiteDimensional_of_complete K E

/-- The spectral valuation on a finite extension is nontrivial. -/
private theorem finiteExtensionIsNontrivial {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
    letI := finiteExtensionValuativeRel (K := K) (E := E)
    ValuativeRel.IsNontrivial E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
  letI := finiteExtensionValuativeRel (K := K) (E := E)
  letI : (NormedField.valuation (K := E)).Compatible :=
    Valuation.Compatible.ofValuation (NormedField.valuation (K := E))
  exact (ValuativeRel.isNontrivial_iff_isNontrivial
    (NormedField.valuation (K := E))).mpr inferInstance

/-- The spectral valuation extends the valuation of the local base field. -/
private theorem finiteExtensionValuativeExtension {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
    letI := finiteExtensionValuativeRel (K := K) (E := E)
    ValuativeExtension K E := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let valuedK : Valued K (ValueGroupWithZero K) := by infer_instance
  let rankK : Valuation.RankOne valuedK.v := by
    have hv : valuedK.v = valuation K := rfl
    rw [hv]
    infer_instance
  letI := finiteExtensionBaseNormedField (K := K)
  letI : Valued K (ValueGroupWithZero K) := valuedK
  letI : Valuation.RankOne Valued.v := rankK
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
  letI := finiteExtensionValuativeRel (K := K) (E := E)
  constructor
  intro a b
  change ‖algebraMap K E a‖₊ ≤ ‖algebraMap K E b‖₊ ↔ a ≤ᵥ b
  rw [← NNReal.coe_le_coe]
  rw [Valuation.Compatible.vle_iff_le (v := Valued.v)]
  change spectralNorm K E (algebraMap K E a) ≤
      spectralNorm K E (algebraMap K E b) ↔ Valued.v a ≤ Valued.v b
  rw [spectralNorm_extends, spectralNorm_extends]
  exact Valued.toNormedField.norm_le_iff

/-- A finite extension with its spectral valuation is a nonarchimedean local field. -/
private theorem finiteExtensionIsNonarchimedeanLocalField {K E : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    letI := finiteExtensionBaseNormedField (K := K)
    letI := finiteExtensionNormedField (K := K) (E := E)
    letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
    letI := finiteExtensionValuativeRel (K := K) (E := E)
    IsNonarchimedeanLocalField E := by
  letI := finiteExtensionBaseNormedField (K := K)
  letI := finiteExtensionNormedField (K := K) (E := E)
  letI := finiteExtensionIsUltrametricDist (K := K) (E := E)
  letI := finiteExtensionValuativeRel (K := K) (E := E)
  haveI : IsValuativeTopology E := finiteExtensionIsValuativeTopology
  haveI : LocallyCompactSpace E := finiteExtensionLocallyCompact
  haveI : ValuativeRel.IsNontrivial E := finiteExtensionIsNontrivial
  constructor

/-! ## Public package -/

/-- Local-field data canonically induced on a finite extension by the spectral norm. -/
structure FiniteExtensionLocalPackage (K E : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] where
  /-- The spectral valuative relation on the extension. -/
  [valuativeRelE : ValuativeRel E]
  /-- The spectral-norm topology on the extension. -/
  [topologicalSpaceE : TopologicalSpace E]
  /-- A finite extension with the spectral valuation is a local field. -/
  [localFieldE : IsNonarchimedeanLocalField E]
  /-- The spectral valuation extends the valuation of the base field. -/
  [valuativeExtensionKE : ValuativeExtension K E]

/-- Equip a finite extension of a nonarchimedean local field with its spectral local-field data. -/
noncomputable def finiteExtensionLocalPackage
    (K E : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [Algebra K E] [FiniteDimensional K E] :
    FiniteExtensionLocalPackage K E := by
  let normedFieldE := finiteExtensionNormedField (K := K) (E := E)
  let valuativeRelE := finiteExtensionValuativeRel (K := K) (E := E)
  let localFieldE :=
    finiteExtensionIsNonarchimedeanLocalField (K := K) (E := E)
  let valuativeExtensionKE :=
    finiteExtensionValuativeExtension (K := K) (E := E)
  letI : ValuativeRel E := valuativeRelE
  letI : TopologicalSpace E :=
    normedFieldE.toNormedField.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : IsNonarchimedeanLocalField E := localFieldE
  letI : ValuativeExtension K E := valuativeExtensionKE
  exact {}

/-- Valuative extensions compose along a scalar tower. -/
theorem valuativeExtension_trans_of_tower
    {A K E : Type*}
    [Field A] [ValuativeRel A]
    [Field K] [ValuativeRel K]
    [Field E] [ValuativeRel E]
    [Algebra A K] [Algebra K E] [Algebra A E]
    [IsScalarTower A K E]
    [ValuativeExtension A K] [ValuativeExtension K E] :
    ValuativeExtension A E := by
  constructor
  intro a b
  rw [IsScalarTower.algebraMap_apply A K E,
    IsScalarTower.algebraMap_apply A K E]
  exact (ValuativeExtension.vle_iff_vle (A := K) (B := E)
    (algebraMap A K a) (algebraMap A K b)).trans
    (ValuativeExtension.vle_iff_vle (A := A) (B := K) a b)

end LocalFieldBasics
