import Otriangle.LFB.Extension.CompositumLocalPackage

/-!
# Unramified base change to a compositum

This file proves that the compositum of a finite Galois extension with an unramified extension
is unramified over the first leg.  The proof uses the residue Galois map: an automorphism in the
relative inertia group also lies in the absolute inertia group, hence fixes the unramified leg.
Since it already fixes the other leg and the two legs generate the compositum, it is trivial.

The final theorem specializes this argument to `sameDegreeUnramifiedCompositum`, after installing
the spectral local-field package constructed in `CompositumLocalPackage`.
-/

open ValuativeRel IsLocalRing

noncomputable section

namespace LocalFieldBasics

universe u

/-- Injectivity of the residue Galois map characterizes an unramified finite Galois extension.
The reverse implication is `residueGalHom_injective_of_unramified`. -/
private theorem isUnramifiedLocalExt_of_residueGalHom_injective
    {K E : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
    (h : Function.Injective (residueGalHom K E)) :
    IsUnramifiedLocalExt K E := by
  let e : (E ≃ₐ[K] E) ≃ (𝓀[E] ≃ₐ[𝓀[K]] 𝓀[E]) :=
    Equiv.ofBijective (residueGalHom K E) ⟨h, residueGalHom_surjective⟩
  have hc := Nat.card_congr e
  rw [IsGalois.card_aut_eq_finrank K E,
    IsGalois.card_aut_eq_finrank 𝓀[K] 𝓀[E]] at hc
  exact hc.symm

/-- In a compatible finite local-field tower, the top valuation restricts to the given valuation
on the intermediate field. -/
private theorem valuativeExtension_of_local_tower
    {K E M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M] :
    ValuativeExtension E M := by
  have isIntegral_map_iff (x : E) :
      IsIntegral 𝒪[K] (algebraMap E M x) ↔ IsIntegral 𝒪[K] x := by
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      apply (algebraMap E M).injective
      rw [map_zero, Polynomial.hom_eval₂]
      simpa only [IsScalarTower.algebraMap_eq 𝒪[K] E M] using hpx
    · intro hx
      exact hx.map (IsScalarTower.toAlgHom K E M)
  have algebraMap_mem_integer_iff (x : E) :
      algebraMap E M x ∈ 𝒪[M] ↔ x ∈ 𝒪[E] := by
    rw [← integralClosure_eq_integer K M, ← integralClosure_eq_integer K E]
    exact isIntegral_map_iff x
  exact
    ⟨fun a b ↦ by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [← ValuativeRel.div_vle_one_iff ((map_ne_zero (algebraMap E M)).mpr hb),
          ← ValuativeRel.div_vle_one_iff hb, ← map_div₀]
        rw [Valuation.Compatible.vle_iff_le (v := valuation M),
          Valuation.Compatible.vle_iff_le (v := valuation E)]
        simp only [map_one]
        have hmemM : ∀ y : M, y ∈ 𝒪[M] ↔ valuation M y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        have hmemE : ∀ y : E, y ∈ 𝒪[E] ↔ valuation E y ≤ 1 :=
          fun y ↦ Valuation.mem_integer_iff _ _
        rw [← hmemM, ← hmemE]
        exact algebraMap_mem_integer_iff (a / b)⟩

/-- The induced residue-field algebras in a compatible local-field tower form a scalar tower. -/
private theorem residueScalarTower_of_local_tower
    {K E M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M] :
    letI : ValuativeExtension E M :=
      valuativeExtension_of_local_tower (K := K) (E := E) (M := M)
    IsScalarTower 𝓀[K] 𝓀[E] 𝓀[M] := by
  letI : ValuativeExtension E M :=
    valuativeExtension_of_local_tower (K := K) (E := E) (M := M)
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply congrArg (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]))
  apply Subtype.ext
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq K E M) x.1

/-- Restriction from a finite Galois local-field extension to a normal intermediate field
commutes with the corresponding restriction between residue Galois groups. -/
private theorem residueGalHom_restrictNormalHom
    {K E M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] [ValuativeExtension K M]
    [Algebra E M] [FiniteDimensional E M] [IsScalarTower K E M] :
    letI : ValuativeExtension E M :=
      valuativeExtension_of_local_tower (K := K) (E := E) (M := M)
    letI : IsScalarTower 𝓀[K] 𝓀[E] 𝓀[M] :=
      residueScalarTower_of_local_tower (K := K) (E := E) (M := M)
    (AlgEquiv.restrictNormalHom 𝓀[E]).comp (residueGalHom K M) =
      (residueGalHom K E).comp (AlgEquiv.restrictNormalHom E) := by
  letI : ValuativeExtension E M :=
    valuativeExtension_of_local_tower (K := K) (E := E) (M := M)
  letI : IsScalarTower 𝓀[K] 𝓀[E] 𝓀[M] :=
    residueScalarTower_of_local_tower (K := K) (E := E) (M := M)
  ext σ x
  simp only [MonoidHom.comp_apply]
  apply (algebraMap 𝓀[E] 𝓀[M]).injective
  change algebraMap 𝓀[E] 𝓀[M]
      ((residueGalHom K M σ).restrictNormal 𝓀[E] x) = _
  rw [AlgEquiv.restrictNormal_commutes]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hresM (tau : M ≃ₐ[K] M) (y : 𝒪[M]) :
      residueGalHom K M tau (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) (tau • y) := rfl
  have hresE (tau : E ≃ₐ[K] E) (y : 𝒪[E]) :
      residueGalHom K E tau (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E]) (tau • y) := rfl
  have halg (y : 𝒪[E]) :
      algebraMap 𝓀[E] 𝓀[M]
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[E]) y) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M])
          (algebraMap 𝒪[E] 𝒪[M] y) := rfl
  rw [halg, hresM, hresE, halg]
  apply congrArg (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]))
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ E (x : E)).symm

/-- If `M` is generated over `k` by `L` and an unramified finite Galois extension `U`, then
`M/L` is unramified. -/
theorem unramified_of_compositum_with_unramified
    {k L U M : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra k M] [FiniteDimensional k M] [IsGalois k M] [ValuativeExtension k M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [ValuativeExtension L M]
    [Algebra U M] [FiniteDimensional U M]
    [IsScalarTower k L M] [IsScalarTower k U M]
    (hU : IsUnramifiedLocalExt k U)
    (hcompositum : Algebra.adjoin k
      (Set.range (algebraMap L M) ∪ Set.range (algebraMap U M)) = ⊤) :
    IsUnramifiedLocalExt L M := by
  letI : ValuativeExtension U M :=
    valuativeExtension_of_local_tower (K := k) (E := U) (M := M)
  letI : IsScalarTower 𝓀[k] 𝓀[U] 𝓀[M] :=
    residueScalarTower_of_local_tower (K := k) (E := U) (M := M)
  apply isUnramifiedLocalExt_of_residueGalHom_injective
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro σ hσ
    change σ = 1
    let σk : M ≃ₐ[k] M := σ.restrictScalars k
    have hresM : residueGalHom k M σk = 1 := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hσx := DFunLike.congr_fun hσ
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) x)
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) (σ • x) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[M]) x at hσx
      exact hσx
    have hcomm := residueGalHom_restrictNormalHom (K := k) (E := U) (M := M)
    have hresU :
        residueGalHom k U ((AlgEquiv.restrictNormalHom U) σk) = 1 := by
      have happ := congrArg (fun f => f σk) hcomm
      simpa only [MonoidHom.comp_apply, hresM, map_one] using happ.symm
    have hfixU : (AlgEquiv.restrictNormalHom U) σk = 1 :=
      (residueGalHom_injective_of_unramified hU) (by simpa using hresU)
    have hkAlg : σk.toAlgHom = (1 : M ≃ₐ[k] M).toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hcompositum
      intro x hx
      rcases hx with hx | hx
      · obtain ⟨x, rfl⟩ := hx
        exact σ.commutes x
      · obtain ⟨x, rfl⟩ := hx
        calc
          σk (algebraMap U M x) =
              algebraMap U M (((AlgEquiv.restrictNormalHom U) σk) x) :=
            (AlgEquiv.restrictNormal_commutes σk U x).symm
          _ = algebraMap U M ((1 : U ≃ₐ[k] U) x) := by rw [hfixU]
          _ = (1 : M ≃ₐ[k] M) (algebraMap U M x) := rfl
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun hkAlg x
  · exact bot_le

/- 宇宙について: `…General` 版は体論的データ `sameDegreeUnramifiedCompositumFieldData` だけを
消費するので任意宇宙で成り立つ。接尾辞のない版は `sameDegreeUnramifiedCompositum`（Tate の脚を
持つため `Type 0` 固定）についての言明で、語句をそのまま保ち証明を `…General` に委譲する。 -/

variable {k L U : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The common compositum used by the same-degree comparison is unramified over its general leg.
Universe-polymorphic form, stated for the field-theoretic compositum data. -/
theorem sameDegreeUnramifiedCompositum_isUnramifiedGeneral
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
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
    IsUnramifiedLocalExt L D.M := by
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
  exact unramified_of_compositum_with_unramified hU D.compositum

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

variable {k L U : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
  [Field U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
  [Algebra k U] [FiniteDimensional k U] [IsGalois k U] [ValuativeExtension k U]

/-- The common compositum used by the same-degree comparison is unramified over its general leg. -/
theorem sameDegreeUnramifiedCompositum_isUnramified
    (hU : IsUnramifiedLocalExt k U)
    (hdegree : Module.finrank k U = Module.finrank k L) :
    let D := sameDegreeUnramifiedCompositum hU hdegree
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
    let P := sameDegreeCompositumLocalFieldPackage hU hdegree
    letI : ValuativeRel D.M := P.valuativeRelM
    letI : TopologicalSpace D.M := P.topologicalSpaceM
    letI : IsNonarchimedeanLocalField D.M := P.localFieldM
    letI : ValuativeExtension L D.M := P.valuativeExtensionLM
    letI : ValuativeExtension k D.M := P.valuativeExtensionKM
    letI : IsGalois L D.M := P.isGaloisLM
    IsUnramifiedLocalExt L D.M :=
  sameDegreeUnramifiedCompositum_isUnramifiedGeneral hU hdegree

end LocalFieldBasics
