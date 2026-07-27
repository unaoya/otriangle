import Otriangle.LFB.Extension.CompositumUnramified
import Otriangle.LFB.Extension.FundamentalIdentity
import Otriangle.LFB.GaloisAction.ResidueComponent

/-!
# Degree of the same-degree unramified compositum

This file computes the relative degree of the common compositum used in the comparison between a
general finite Galois extension and an unramified extension of the same degree.  The proof avoids
field intersections.  Instead, it embeds the Galois group over the unramified leg into the inertia
kernel over the general leg, and then obtains the reverse divisibility from the residue-field
tower.

The two public specializations identify the relative degree first with the quotient by the inertia
degree and then with the ramification index.
-/

open ValuativeRel
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- In a finite-field ambient extension, a normal intermediate field whose degree divides the
degree of another intermediate field is contained in it. -/
private theorem finiteField_intermediate_le_of_finrank_dvd
    {F M : Type u} [Field F] [Finite F] [Field M] [Algebra F M] [Finite M]
    (E U : IntermediateField F M)
    [FiniteDimensional F E] [FiniteDimensional F U] [Normal F E]
    (hd : Module.finrank F E ∣ Module.finrank F U) : E ≤ U := by
  let φ : E →ₐ[F] U := Classical.choice
    (FiniteField.nonempty_algHom_of_finrank_dvd hd)
  let g : E →ₐ[F] M := U.val.comp φ
  let σ : E ≃ₐ[F] E := Normal.algHomEquivAut F M (E := E) g
  intro x hx
  let xE : E := ⟨x, hx⟩
  let y : E := σ.symm xE
  have hinv := (Normal.algHomEquivAut F M (E := E)).symm_apply_apply g
  have hgy : g y = x := by
    have happ := DFunLike.congr_fun hinv y
    rw [← happ]
    change ((σ y : E) : M) = x
    exact congrArg Subtype.val (σ.apply_symm_apply xE)
  dsimp [g] at hgy
  rw [← hgy]
  exact (φ y).property

/-- Restriction to one leg is injective on automorphisms fixing the other leg when the two legs
generate the ambient field. -/
theorem compositumRestrictionHom_injective
    {k L U M : Type*} [Field k] [Field L] [Field U] [Field M]
    [Algebra k L] [Algebra k U] [Algebra k M]
    [Algebra L M] [Algebra U M]
    [IsScalarTower k L M] [IsScalarTower k U M] [Normal k L]
    (hcompositum : Algebra.adjoin k
      (Set.range (algebraMap L M) ∪ Set.range (algebraMap U M)) = ⊤) :
    Function.Injective
      (compositumRestrictionHom (k := k) (L := U) (U := L) (M := M)) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro z
  have heq :
      (MulSemiringAction.toAlgEquiv k M σ).toAlgHom =
        (MulSemiringAction.toAlgEquiv k M τ).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hcompositum
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨x, rfl⟩ := hx
      have hr :
          (MulSemiringAction.toAlgEquiv k M σ).restrictNormal L x =
            (MulSemiringAction.toAlgEquiv k M τ).restrictNormal L x := by
        exact DFunLike.congr_fun hστ x
      calc
        σ (algebraMap L M x) =
            algebraMap L M
              ((MulSemiringAction.toAlgEquiv k M σ).restrictNormal L x) :=
          ((MulSemiringAction.toAlgEquiv k M σ).restrictNormal_commutes L x).symm
        _ = algebraMap L M
              ((MulSemiringAction.toAlgEquiv k M τ).restrictNormal L x) := by rw [hr]
        _ = τ (algebraMap L M x) :=
          (MulSemiringAction.toAlgEquiv k M τ).restrictNormal_commutes L x
    · obtain ⟨x, rfl⟩ := hx
      exact (σ.commutes x).trans (τ.commutes x).symm
  exact DFunLike.congr_fun heq z

/-- Divisibility of residue degrees forces containment of the corresponding residue images in a
common finite local overfield. -/
private theorem residueFieldRange_le_of_finrank_dvd
    {k L U M : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] [ValuativeExtension L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M] [ValuativeExtension U M]
    [IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))]
    [IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation U)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))]
    (hd : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank 𝓀[k] 𝓀[U]) :
    (IsScalarTower.toAlgHom 𝓀[k] 𝓀[L] 𝓀[M]).fieldRange ≤
      (IsScalarTower.toAlgHom 𝓀[k] 𝓀[U] 𝓀[M]).fieldRange := by
  let iL := IsScalarTower.toAlgHom 𝓀[k] 𝓀[L] 𝓀[M]
  let iU := IsScalarTower.toAlgHom 𝓀[k] 𝓀[U] 𝓀[M]
  letI : Algebra 𝓀[k] iL.fieldRange := iL.fieldRange.algebra'
  letI : Algebra 𝓀[k] iU.fieldRange := iU.fieldRange.algebra'
  let eL := iL.equivFieldRange
  let eU := iU.equivFieldRange
  letI : FiniteDimensional 𝓀[k] iL.fieldRange :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : FiniteDimensional 𝓀[k] iU.fieldRange :=
    FiniteDimensional.of_injective eU.symm.toLinearMap eU.symm.injective
  letI : IsGalois 𝓀[k] iL.fieldRange := IsGalois.of_algEquiv eL
  apply finiteField_intermediate_le_of_finrank_dvd
  rw [← LinearEquiv.finrank_eq eL.toLinearEquiv,
    ← LinearEquiv.finrank_eq eU.toLinearEquiv]
  exact hd

/-- If the residue degree of `L/k` divides that of `U/k`, then an automorphism of the compositum
fixing `U` restricts to an inertia automorphism of `L/k`. -/
private theorem compositumRestrictionHom_mem_residueGalHom_ker
    {k L U M : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M] [ValuativeExtension L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M] [ValuativeExtension U M]
    [IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation L)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))]
    [IsScalarTower
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation k)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation U)))
      (IsLocalRing.ResidueField ↥(Valuation.integer (valuation M)))]
    (hd : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank 𝓀[k] 𝓀[U])
    (σ : M ≃ₐ[U] M) :
    compositumRestrictionHom (k := k) (L := U) (U := L) (M := M) σ ∈
      (residueGalHom k L).ker := by
  rw [MonoidHom.mem_ker]
  let σk : M ≃ₐ[k] M := MulSemiringAction.toAlgEquiv k M σ
  have hσU : (AlgEquiv.restrictNormalHom U) σk = 1 := by
    apply AlgEquiv.ext
    intro y
    apply (algebraMap U M).injective
    calc
      algebraMap U M (((AlgEquiv.restrictNormalHom U) σk) y) =
          σk (algebraMap U M y) := σk.restrictNormal_commutes U y
      _ = algebraMap U M y := σ.commutes y
      _ = algebraMap U M ((1 : U ≃ₐ[k] U) y) := rfl
  have hsub := residueFieldRange_le_of_finrank_dvd
    (k := k) (L := L) (U := U) (M := M) hd
  let iL := IsScalarTower.toAlgHom 𝓀[k] 𝓀[L] 𝓀[M]
  let iU := IsScalarTower.toAlgHom 𝓀[k] 𝓀[U] 𝓀[M]
  apply AlgEquiv.ext
  intro x
  apply iL.injective
  have hxL : iL x ∈ iL.fieldRange := ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hsub hxL
  have hnatL := residueGalHom_restrictNormal_ambient_embedding
    (k := k) (L := L) (M := M) (A := M) iL σk x
  have hnatU := residueGalHom_restrictNormal_ambient_embedding
    (k := k) (L := U) (M := M) (A := M) iU σk y
  change iL (residueGalHom k L ((AlgEquiv.restrictNormalHom L) σk) x) = iL x
  rw [hnatL]
  rw [AlgEquiv.restrictNormalHom_id]
  change residueGalHom k M σk (iL x) = iL x
  rw [← hy]
  change residueGalHom k M σk (iU y) = iU y
  simp only [AlgEquiv.restrictNormalHom_id, MonoidHom.id_apply] at hnatU
  rw [← hnatU, hσU]
  simp

/-- For a same-degree compositum whose extension over the general leg is unramified, the relative
degree is the base degree divided by the inertia degree of the general leg. -/
theorem compositum_finrank_eq_finrank_div_inertiaDeg
    {k L U M : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsScalarTower k L M]
    [ValuativeExtension L M] [IsGalois L M]
    [Algebra U M] [FiniteDimensional U M] [IsScalarTower k U M]
    (hU : IsUnramifiedLocalExt k U)
    (hM : IsUnramifiedLocalExt L M)
    (hdegree : Module.finrank k U = Module.finrank k L)
    (hcompositum : Algebra.adjoin k
      (Set.range (algebraMap L M) ∪ Set.range (algebraMap U M)) = ⊤) :
    Module.finrank L M =
      Module.finrank k L / Ideal.inertiaDeg' 𝓂[k] 𝓂[L] := by
  letI : ValuativeExtension L M :=
    finiteLocalTowerValuativeExtension (k := k) (L := L) (M := M)
  letI : ValuativeExtension U M :=
    finiteLocalTowerValuativeExtension (k := k) (L := U) (M := M)
  letI : IsScalarTower 𝓀[k] 𝓀[L] 𝓀[M] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := L) (M := M)
  letI : IsScalarTower 𝓀[k] 𝓀[U] 𝓀[M] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := U) (M := M)
  letI : IsGalois U M := IsGalois.tower_top_of_isGalois k U M
  let e := Ideal.ramificationIdx' 𝓂[k] 𝓂[L]
  let f := Module.finrank 𝓀[k] 𝓀[L]
  have hfI : Ideal.inertiaDeg' 𝓂[k] 𝓂[L] = f := by
    dsimp [f]
    rw [Ideal.inertiaDeg'_algebraMap]
    rfl
  have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext k L
  have hdecomp : Module.finrank k L = e * f := by
    simpa only [e, f, hfI] using hfund
  have hfdvdL : f ∣ Module.finrank k L := by
    refine ⟨e, ?_⟩
    simpa [mul_comm] using hdecomp
  have hfdvdU : Module.finrank 𝓀[k] 𝓀[L] ∣ Module.finrank 𝓀[k] 𝓀[U] := by
    change f ∣ Module.finrank 𝓀[k] 𝓀[U]
    rw [hU, hdegree]
    exact hfdvdL
  have hrel : Module.finrank U M = Module.finrank L M := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := L))
    calc
      Module.finrank k L * Module.finrank U M =
          Module.finrank k U * Module.finrank U M := by rw [hdegree]
      _ = Module.finrank k M := Module.finrank_mul_finrank k U M
      _ = Module.finrank k L * Module.finrank L M :=
        (Module.finrank_mul_finrank k L M).symm
  have hkerCard : Nat.card (residueGalHom k L).ker = e := by
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (residueGalHom k L).ker
    have hquot := Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        (residueGalHom k L) residueGalHom_surjective).toEquiv
    rw [IsGalois.card_aut_eq_finrank k L, hquot,
      IsGalois.card_aut_eq_finrank 𝓀[k] 𝓀[L]] at hc
    apply Nat.eq_of_mul_eq_mul_left
      (Module.finrank_pos (R := 𝓀[k]) (M := 𝓀[L]))
    change f * Nat.card (residueGalHom k L).ker = f * e
    calc
      f * Nat.card (residueGalHom k L).ker = Module.finrank k L := hc.symm
      _ = e * f := hdecomp
      _ = f * e := mul_comm _ _
  let r := compositumRestrictionHom (k := k) (L := U) (U := L) (M := M)
  let rker : (M ≃ₐ[U] M) → (residueGalHom k L).ker := fun σ ↦
    ⟨r σ, compositumRestrictionHom_mem_residueGalHom_ker
      (k := k) (L := L) (U := U) (M := M) hfdvdU σ⟩
  have hrinj : Function.Injective r := compositumRestrictionHom_injective hcompositum
  have hrkerinj : Function.Injective rker := by
    intro σ τ h
    apply hrinj
    exact congrArg Subtype.val h
  have hupper0 := Nat.card_le_card_of_injective rker hrkerinj
  have hupper : Module.finrank L M ≤ e := by
    rw [IsGalois.card_aut_eq_finrank U M, hkerCard] at hupper0
    rwa [hrel] at hupper0
  have hresDiv : Module.finrank 𝓀[k] 𝓀[U] ∣ Module.finrank 𝓀[k] 𝓀[M] :=
    FiniteField.nonempty_algHom_iff_finrank_dvd.mp
      ⟨IsScalarTower.toAlgHom 𝓀[k] 𝓀[U] 𝓀[M]⟩
  have hresTotal := Module.finrank_mul_finrank 𝓀[k] 𝓀[L] 𝓀[M]
  rw [hM] at hresTotal
  rw [← hresTotal, hU, hdegree, hdecomp, mul_comm e f] at hresDiv
  have heDvd : e ∣ Module.finrank L M :=
    (Nat.mul_dvd_mul_iff_left
      (Module.finrank_pos (R := 𝓀[k]) (M := 𝓀[L]))).mp hresDiv
  have hlower : e ≤ Module.finrank L M :=
    Nat.le_of_dvd (Module.finrank_pos (R := L) (M := M)) heDvd
  have heq : Module.finrank L M = e := le_antisymm hupper hlower
  rw [hfI, hdecomp]
  change Module.finrank L M = e * f / f
  exact heq.trans (Nat.mul_div_left e
    (Module.finrank_pos (R := 𝓀[k]) (M := 𝓀[L]))).symm

/- 宇宙について: `…General` 版は体論的データ `sameDegreeUnramifiedCompositumFieldData` だけを
消費するので任意宇宙で成り立つ。接尾辞のない二つは `sameDegreeUnramifiedCompositum`（Tate の脚を
持つため `Type 0` 固定）についての言明で、語句をそのまま保ち証明を `…General` に委譲する。 -/

variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The relative degree of the same-degree common compositum is the general degree divided by its
inertia degree.  Universe-polymorphic form, stated for the field-theoretic compositum data. -/
theorem sameDegreeUnramifiedCompositum_finrank_eq_finrank_div_inertiaDegGeneral
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    Module.finrank L D.M =
      Module.finrank k L / Ideal.inertiaDeg' 𝓂[k] 𝓂[L] := by
  let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra k D.M := D.algebraKM
  letI : Algebra L D.M := D.algebraLM
  letI : Algebra U D.M := D.algebraUM
  letI : FiniteDimensional k D.M := D.finiteDimensionalKM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  letI : FiniteDimensional U D.M := D.finiteDimensionalUM
  letI : IsScalarTower k L D.M := D.scalarTowerKLM
  letI : IsScalarTower k U D.M := D.scalarTowerKUM
  letI : IsGalois k D.M := D.isGaloisKM
  let P := sameDegreeCompositumLocalFieldPackageGeneral hU hdegree
  letI : ValuativeRel D.M := P.valuativeRelM
  letI : TopologicalSpace D.M := P.topologicalSpaceM
  letI : IsNonarchimedeanLocalField D.M := P.localFieldM
  letI : ValuativeExtension L D.M := P.valuativeExtensionLM
  letI : ValuativeExtension k D.M := P.valuativeExtensionKM
  letI : IsGalois L D.M := P.isGaloisLM
  apply compositum_finrank_eq_finrank_div_inertiaDeg hU
  · exact sameDegreeUnramifiedCompositum_isUnramifiedGeneral hU hdegree
  · exact hdegree
  · exact D.compositum

/-- The relative degree of the same-degree common compositum is the ramification index of the
general leg.  Universe-polymorphic form, stated for the field-theoretic compositum data. -/
theorem sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdxGeneral
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    Module.finrank L D.M = Ideal.ramificationIdx' 𝓂[k] 𝓂[L] := by
  let D := sameDegreeUnramifiedCompositumFieldData hU hdegree
  letI : Field D.M := D.fieldM
  letI : Algebra L D.M := D.algebraLM
  letI : FiniteDimensional L D.M := D.finiteDimensionalLM
  calc
    Module.finrank L D.M =
        Module.finrank k L / Ideal.inertiaDeg' 𝓂[k] 𝓂[L] :=
      sameDegreeUnramifiedCompositum_finrank_eq_finrank_div_inertiaDegGeneral
        hU hdegree
    _ = Ideal.ramificationIdx' 𝓂[k] 𝓂[L] := by
      have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext k L
      have hfpos : 0 < Ideal.inertiaDeg' 𝓂[k] 𝓂[L] := by
        rw [Ideal.inertiaDeg'_algebraMap]
        exact Module.finrank_pos
      rw [hfund]
      exact Nat.mul_div_left _ hfpos

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The relative degree of the same-degree common compositum is the general degree divided by its
inertia degree. -/
theorem sameDegreeUnramifiedCompositum_finrank_eq_finrank_div_inertiaDeg
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    Module.finrank L D.M =
      Module.finrank k L / Ideal.inertiaDeg' 𝓂[k] 𝓂[L] :=
  sameDegreeUnramifiedCompositum_finrank_eq_finrank_div_inertiaDegGeneral hU hdegree

/-- The relative degree of the same-degree common compositum is the ramification index of the
general leg. -/
theorem sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdx
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
    letI : Field D.M := D.fieldM
    letI : Algebra L D.M := D.algebraLM
    letI : FiniteDimensional L D.M := D.finiteDimensionalLM
    Module.finrank L D.M = Ideal.ramificationIdx' 𝓂[k] 𝓂[L] :=
  sameDegreeUnramifiedCompositum_finrank_eq_ramificationIdxGeneral hU hdegree

end LocalFieldBasics
