import Otriangle.LFB.GaloisAction.GaloisLocalExtension
import Otriangle.LFB.GaloisAction.UnramifiedUniformizer

/-!
# Fixed-field valuation and Tate-cohomology bridges

For a subgroup `H ≤ Gal(L/k)`, this file relates the fixed field `Lᴴ` to the restriction of the
canonical Galois representation on `Lˣ`.  It supplies the valuation on `Lᴴ`, the two valuative
extension structures in the tower `k ⊆ Lᴴ ⊆ L`, the definitional identification of the unit
representations, and the induced degree-two Tate-cohomology isomorphism.
-/

open CategoryTheory Rep
open ValuativeRel IsLocalRing

noncomputable section

namespace LocalFieldBasics

universe u

section ValuationBridges

variable {k L : Type u} [Field k] [Field L] [ValuativeRel L] [Algebra k L]

/-- The valuation of `L` restricted to the fixed field `Lᴴ`.

This is deliberately an explicit definition rather than an instance: making it canonical globally
would risk an instance conflict with other valuative relations on intermediate fields. -/
@[implicit_reducible]
noncomputable def fixedFieldValuativeRel (H : Subgroup (L ≃ₐ[k] L)) :
    ValuativeRel (IntermediateField.fixedField H) :=
  ValuativeRel.ofValuation <|
    (valuation L).comap (IntermediateField.fixedField H).val.toRingHom

variable [ValuativeRel k] [ValuativeExtension k L]

/-- With the valuation restricted from `L`, both steps `L/Lᴴ` and `Lᴴ/k` are valuative
extensions. -/
theorem fixedField_valuativeExtension (H : Subgroup (L ≃ₐ[k] L)) :
    letI : ValuativeRel (IntermediateField.fixedField H) :=
      fixedFieldValuativeRel H
    ValuativeExtension (IntermediateField.fixedField H) L ∧
      ValuativeExtension k (IntermediateField.fixedField H) := by
  let K := IntermediateField.fixedField H
  let vK := (valuation L).comap K.val.toRingHom
  letI : ValuativeRel K := fixedFieldValuativeRel H
  haveI : Valuation.Compatible vK := Valuation.Compatible.ofValuation vK
  constructor
  · constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := valuation L),
      Valuation.Compatible.vle_iff_le (v := vK)]
    rfl
  · constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := vK),
      Valuation.Compatible.vle_iff_le (v := valuation k)]
    change valuation L (algebraMap k L a) ≤ valuation L (algebraMap k L b) ↔ _
    rw [← Valuation.Compatible.vle_iff_le (v := valuation L),
      ← Valuation.Compatible.vle_iff_le (v := valuation k)]
    exact ValuativeExtension.vle_iff_vle a b

end ValuationBridges

section FixedFieldTopology

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [ValuativeExtension k L]

/-- The valuation restricted from `L` induces the subtype topology on a fixed field. -/
theorem fixedField_subtypeTopology_eq_valuativeTopology
    (H : Subgroup (L ≃ₐ[k] L)) :
    letI : ValuativeRel (IntermediateField.fixedField H) :=
      fixedFieldValuativeRel H
    IsValuativeTopology (IntermediateField.fixedField H) := by
  let K := IntermediateField.fixedField H
  let vK := (valuation L).comap K.val.toRingHom
  letI : ValuativeRel K := fixedFieldValuativeRel H
  haveI : Valuation.Compatible vK := Valuation.Compatible.ofValuation vK
  haveI : ValuativeExtension K L := by
    constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := valuation L),
      Valuation.Compatible.vle_iff_le (v := vK)]
    rfl
  haveI : ValuativeExtension k K := by
    constructor
    intro a b
    rw [Valuation.Compatible.vle_iff_le (v := vK),
      Valuation.Compatible.vle_iff_le (v := valuation k)]
    change valuation L (algebraMap k L a) ≤ valuation L (algebraMap k L b) ↔ _
    rw [← Valuation.Compatible.vle_iff_le (v := valuation L),
      ← Valuation.Compatible.vle_iff_le (v := valuation k)]
    exact ValuativeExtension.vle_iff_vle a b
  obtain ⟨a, ha0, ha⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation k)
  have hKa0 : algebraMap k K a ≠ 0 := (map_ne_zero (algebraMap k K)).mpr ha0
  have hKa : valuation K (algebraMap k K a) < 1 := by
    apply (valuation K).vlt_one_iff.mp
    simpa only [map_one] using
      (ValuativeExtension.vlt_iff_vlt (A := k) (B := K)).mpr
        ((valuation k).vlt_one_iff.mpr ha)
  let δ : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K (algebraMap k K a)) (by simp [hKa0])
  have hmap_strict : StrictMono (ValuativeExtension.mapValueGroupWithZero K L) :=
    ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L)
  letI : ContinuousConstVAdd K K := ⟨fun x => by
    change Continuous (fun y : K => x + y)
    exact (continuous_const.add continuous_subtype_val).subtype_mk _⟩
  refine IsValuativeTopology.of_zero fun s => ⟨?_, ?_⟩
  · intro hs
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hs
    rcases Filter.mem_comap.mp hs with ⟨t, ht, hts⟩
    obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.mp ht
    have hδ : ValuativeExtension.mapValueGroupWithZero K L (δ : ValueGroupWithZero K) < 1 := by
      simpa [δ] using hmap_strict hKa
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hδ γ
    refine ⟨δ ^ n, fun z hz => hts (hγ ?_)⟩
    have hz' := hmap_strict hz
    change ValuativeExtension.mapValueGroupWithZero K L (valuation K z) <
      ValuativeExtension.mapValueGroupWithZero K L ((δ : ValueGroupWithZero K) ^ n) at hz'
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow] at hz'
    exact hz'.trans hn
  · rintro ⟨γ, hγ⟩
    let γL : (ValueGroupWithZero L)ˣ :=
      Units.map (ValuativeExtension.mapValueGroupWithZero K L).toMonoidHom γ
    rw [Topology.IsInducing.subtypeVal.nhds_eq_comap]
    refine Filter.mem_comap.mpr ⟨
      {x : L | valuation L x < γL},
      (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.mpr ⟨γL, trivial, Set.Subset.rfl⟩,
      ?_⟩
    intro z hz
    apply hγ
    apply hmap_strict.lt_iff_lt.mp
    rw [ValuativeExtension.mapValueGroupWithZero_valuation]
    simpa [γL] using hz

end FixedFieldTopology

section FixedFieldClosed

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- A Galois fixed field is closed in the ambient local field. -/
theorem fixedField_isClosed (H : Subgroup (L ≃ₐ[k] L)) :
    IsClosed (IntermediateField.fixedField H : Set L) := by
  have hcontinuous (σ : L ≃ₐ[k] L) : Continuous (fun x : L => σ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt]
    refine ((IsValuativeTopology.hasBasis_nhds x).tendsto_iff
      (IsValuativeTopology.hasBasis_nhds (σ x))).mpr ?_
    intro γ _
    refine ⟨γ, trivial, ?_⟩
    intro y hy
    change valuation L ((σ : L → L) y - σ x) < γ
    rw [← map_sub, valuation_algEquiv_apply]
    exact hy
  have hzero : IsClosed ({0} : Set L) := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    refine (IsValuativeTopology.hasBasis_nhds x).mem_iff.mpr
      ⟨Units.mk0 (valuation L x) ((valuation L).ne_zero_iff.mpr hx0), trivial, ?_⟩
    intro y hy hy0
    subst y
    simp at hy
  rw [show (IntermediateField.fixedField H : Set L) =
      ⋂ σ : H, {x : L | (σ : L ≃ₐ[k] L) x = x} by
    ext x
    simp]
  refine isClosed_iInter fun σ => ?_
  rw [show {x : L | (σ : L ≃ₐ[k] L) x = x} =
      (fun x : L => (σ : L ≃ₐ[k] L) x - x) ⁻¹' {0} by
    ext x
    change (σ : L ≃ₐ[k] L) x = x ↔ (σ : L ≃ₐ[k] L) x - x = 0
    rw [sub_eq_zero]]
  exact hzero.preimage ((hcontinuous (σ : L ≃ₐ[k] L)).sub continuous_id)

/-- Local compactness descends from `L` to a fixed field through its closed embedding. -/
theorem fixedField_locallyCompact (H : Subgroup (L ≃ₐ[k] L)) :
    LocallyCompactSpace (IntermediateField.fixedField H) :=
  (fixedField_isClosed H).isClosedEmbedding_subtypeVal.locallyCompactSpace

end FixedFieldClosed

section FixedFieldNontrivial

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [Algebra k L] [ValuativeExtension k L]

/-- The restricted valuation on a fixed field is nontrivial. -/
theorem fixedField_isNontrivial (H : Subgroup (L ≃ₐ[k] L)) :
    letI : ValuativeRel (IntermediateField.fixedField H) :=
      fixedFieldValuativeRel H
    ValuativeRel.IsNontrivial (IntermediateField.fixedField H) := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  haveI : ValuativeExtension k K := (fixedField_valuativeExtension H).2
  obtain ⟨a, ha0, ha⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation k)
  refine (ValuativeRel.isNontrivial_iff_isNontrivial (valuation K)).mpr ?_
  refine (Valuation.isNontrivial_iff_exists_lt_one (valuation K)).mpr
    ⟨algebraMap k K a, (map_ne_zero (algebraMap k K)).mpr ha0, ?_⟩
  apply (valuation K).vlt_one_iff.mp
  simpa only [map_one] using
    (ValuativeExtension.vlt_iff_vlt (A := k) (B := K)).mpr
      ((valuation k).vlt_one_iff.mpr ha)

end FixedFieldNontrivial

section FixedFieldParents

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- A fixed field, with the valuation restricted from `L`, is a nonarchimedean local field. -/
theorem fixedField_isNonarchimedeanLocalField (H : Subgroup (L ≃ₐ[k] L)) :
    letI : ValuativeRel (IntermediateField.fixedField H) :=
      fixedFieldValuativeRel H
    IsNonarchimedeanLocalField (IntermediateField.fixedField H) := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  haveI : IsValuativeTopology K := fixedField_subtypeTopology_eq_valuativeTopology H
  haveI : LocallyCompactSpace K := fixedField_locallyCompact H
  haveI : ValuativeRel.IsNontrivial K := fixedField_isNontrivial H
  constructor

/-- If `L/k` is unramified, then the top extension over any fixed field is unramified. -/
theorem fixedField_unramified_top (h : IsUnramifiedLocalExt k L)
    (H : Subgroup (L ≃ₐ[k] L)) :
    letI : ValuativeRel (IntermediateField.fixedField H) :=
      fixedFieldValuativeRel H
    letI : IsNonarchimedeanLocalField (IntermediateField.fixedField H) :=
      fixedField_isNonarchimedeanLocalField H
    letI : ValuativeExtension (IntermediateField.fixedField H) L :=
      (fixedField_valuativeExtension H).1
    letI : ValuativeExtension k (IntermediateField.fixedField H) :=
      (fixedField_valuativeExtension H).2
    IsUnramifiedLocalExt (IntermediateField.fixedField H) L := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  letI : ValuativeExtension k K := hExt.2
  haveI : IsValuativeTopology K := fixedField_subtypeTopology_eq_valuativeTopology H
  haveI : LocallyCompactSpace K := fixedField_locallyCompact H
  haveI : ValuativeRel.IsNontrivial K := fixedField_isNontrivial H
  haveI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have htop : (maximalIdeal 𝒪[L]).ramificationIdx 𝒪[k] = 1 :=
    ramificationIdx_eq_one_of_unramified h
  letI : IsScalarTower 𝒪[k] 𝒪[K] 𝒪[L] :=
    IsScalarTower.of_algebraMap_eq fun x => by
      apply Subtype.ext
      rfl
  have htower := Ideal.ramificationIdx_tower
    (R := 𝒪[k]) (S := 𝒪[K]) (T := 𝒪[L])
    (q := maximalIdeal 𝒪[K]) (r := maximalIdeal 𝒪[L])
  have hram : (maximalIdeal 𝒪[L]).ramificationIdx 𝒪[K] = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← htop, htower]
    exact dvd_mul_left _ _
  have hram' : (maximalIdeal 𝒪[K]).ramificationIdx'
      (maximalIdeal 𝒪[L]) = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (maximalIdeal 𝒪[K]) (maximalIdeal 𝒪[L])
      (IsDiscreteValuationRing.not_a_field 𝒪[K])]
    exact hram
  have hf : (maximalIdeal 𝒪[K]).inertiaDeg' (maximalIdeal 𝒪[L]) =
      Module.finrank 𝓀[K] 𝓀[L] := by
    rw [Ideal.inertiaDeg'_algebraMap]
    apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _)
    ext x
    rfl
  change Module.finrank 𝓀[K] 𝓀[L] = Module.finrank K L
  have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext K L
  rw [hram', hf, one_mul] at hfund
  exact hfund.symm

end FixedFieldParents

section RepresentationBridges

variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]

/-- Pulling the fixed-field Galois representation on `Lˣ` back to `H` is definitionally the
restriction of the `Gal(L/k)` representation. -/
theorem subgroupUnitsRep_eq (H : Subgroup (L ≃ₐ[k] L)) :
    Rep.res (IntermediateField.subgroupEquivAlgEquiv H).toMonoidHom
        (Rep.ofAlgebraAutOnUnits (IntermediateField.fixedField H) L) =
      Rep.res H.subtype (galUnits k L) := by
  rfl

/-- The degree-two Tate cohomology of the restricted `H`-representation on `Lˣ` agrees with that
of the fixed-field Galois representation for `L/Lᴴ`. -/
noncomputable def tateTwo_subgroup_fixedField_iso
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    tateCohomology (Rep.res H.subtype (galUnits k L)) 2 ≅
      tateCohomology
        (Rep.ofAlgebraAutOnUnits (IntermediateField.fixedField H) L) 2 :=
  (TateCohomology.isoGroupCohomology
      (R := ℤ) (G := H) 2).app (Rep.res H.subtype (galUnits k L)) ≪≫
    groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
      (LinearEquiv.refl ℤ (Additive Lˣ)) (by intro g; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology
      (R := ℤ) (G := L ≃ₐ[IntermediateField.fixedField H] L) 2).app
        (Rep.ofAlgebraAutOnUnits (IntermediateField.fixedField H) L)).symm

end RepresentationBridges

end LocalFieldBasics

end
