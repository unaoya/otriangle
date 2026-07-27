import Otriangle.LFB.Auxiliary.TransferContinuity
import Otriangle.LFB.GaloisAction.GaloisRestriction

/-!
# Transfer of absolute abelianized Galois groups along field extensions

For a finite extension `L/k` (with `k` of characteristic zero so that the
absolute Galois group is profinite over a Galois closure), a comparison
`ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k` realizes `G_L` as the open
finite-index subgroup `(raw ι).range ≤ G_k`
(`absoluteGaloisRestrictionHom_injective_and_finiteIndex`,
`absoluteGaloisRestrictionRangeEquiv`).  Group-theoretic transfer along this
subgroup therefore yields `absoluteGaloisTransferHom : G_k →* G_L^ab`; it is
continuous because a compact group admits an open normal subgroup inside any
open subgroup and transfer is locally a finite product of conjugates
(`LocalFieldBasics.transfer_continuous`).  Descending through the topological
abelianization of `G_k` gives the transfer map
`galAbelianizationTransferHomOfEquiv : G_k^ab → G_L^ab` and its canonical
variant via the standard closure comparison.  Compare Serre, *Local Fields*,
VII §8 and XIII §4.

## Main results

* `LocalFieldBasics.absoluteGaloisTransferHom`: transfer `G_k →* G_L^ab`.
* `LocalFieldBasics.absoluteGaloisTransferHom_continuous`: Krull continuity.
* `LocalFieldBasics.galAbelianizationTransferHomOfEquiv`: descent to `G_k^ab`.
* `LocalFieldBasics.galAbelianizationTransferHom`: canonical-comparison variant.
-/

namespace LocalFieldBasics

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Algebraic transfer from `G_k` to `G_L^ab`, formed using the finite-index range of the
chosen absolute-Galois inclusion. -/
noncomputable def absoluteGaloisTransferHom [FiniteDimensional k L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) := by
  letI : (absoluteGaloisRestrictionHomOfEquiv
      (k := k) (L := L) ι).range.FiniteIndex :=
    (absoluteGaloisRestrictionHom_injective_and_finiteIndex
      (k := k) (L := L) ι).2.1
  exact MonoidHom.transfer
    ((topologicalAbelianizationMk (G :=
      AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).toMonoidHom.comp
      (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι).symm.toMonoidHom)

/-- **Continuity of transfer.** Algebraic transfer from the absolute Galois group to the
abelianization of the open finite-index range is continuous: a compact group has an open
normal subgroup inside the clopen range, where transfer is a finite product of conjugate
values. -/
theorem absoluteGaloisTransferHom_continuous [FiniteDimensional k L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    Continuous (absoluteGaloisTransferHom (k := k) (L := L) ι) := by
  letI : IsGalois k (AlgebraicClosure k) := { }
  obtain ⟨-, hfin, hopen⟩ :=
    absoluteGaloisRestrictionHom_injective_and_finiteIndex (k := k) (L := L) ι
  letI := hfin
  have hclosed : IsClosed
      ((absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι).range :
        Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :=
    OpenSubgroup.isClosed ⟨_, hopen⟩
  obtain ⟨N, hN⟩ :=
    IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      (G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      ⟨hclosed, hopen⟩ (Subgroup.one_mem _)
  exact transfer_continuous _
    ((topologicalAbelianizationMk (G :=
      AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).continuous_toFun.comp
      (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι).symm.continuous_toFun)
    N.isOpen (fun x hx => hN hx)

/-- **Transfer on topological abelianizations.** Continuous group transfer descends
from `G_k` through `G_k^ab` with values in `G_L^ab`; compare Milne, *Class Field Theory*,
III §4. -/
noncomputable def galAbelianizationTransferHomOfEquiv [FiniteDimensional k L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    ContinuousMonoidHom
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      (TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) := by
  letI : IsClosed
      ((commutator (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).topologicalClosure :
        Set (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) :=
    Subgroup.isClosed_topologicalClosure _
  let raw : ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) :=
    { toMonoidHom := absoluteGaloisTransferHom (k := k) (L := L) ι
      continuous_toFun := absoluteGaloisTransferHom_continuous (k := k) (L := L) ι }
  exact (topologicalAbelianizationLift raw).1

/-- **Canonical transfer.** Choose the standard algebraic-closure comparison; choice
independence shows the resulting continuous homomorphism does not depend on it. -/
noncomputable def galAbelianizationTransferHom [FiniteDimensional k L] [CharZero k] :
    ContinuousMonoidHom
      (TopologicalAbelianization
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
      (TopologicalAbelianization
        (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) :=
  galAbelianizationTransferHomOfEquiv (k := k) (L := L)
    (algebraicClosureTowerEquiv (k := k) (L := L))


section ChoiceIndependence

/-- Membership transport: the range for `ι₁` is the conjugation comap of the range
for `ι₂`. -/
theorem range_eq_comap_conj
    (ι₁ ι₂ : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₁).range =
      ((absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range).comap
        ((MulAut.conj (ι₁.symm.trans ι₂) :
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃*
            (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
            (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) := by
  ext x
  simp only [Subgroup.mem_comap, MonoidHom.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, ?_⟩
    show absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂ σ =
      (ι₁.symm.trans ι₂) * absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₁ σ *
        (ι₁.symm.trans ι₂)⁻¹
    exact absoluteGaloisRestrictionHomOfEquiv_conj ι₁ ι₂ σ
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have hσ' : absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂ σ =
        (ι₁.symm.trans ι₂) * x * (ι₁.symm.trans ι₂)⁻¹ := hσ
    have h2 := (absoluteGaloisRestrictionHomOfEquiv_conj ι₁ ι₂ σ).symm.trans hσ'
    have hcanc := congrArg
      (fun z => (ι₁.symm.trans ι₂)⁻¹ * z * (ι₁.symm.trans ι₂)) h2
    simpa [mul_assoc] using hcanc

/-- Coefficient identification across two comparisons. -/
theorem rangeEquiv_symm_conj [FiniteDimensional k L]
    (ι₁ ι₂ : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (x : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    (hx : x ∈ (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₁).range)
    (hx' : (ι₁.symm.trans ι₂) * x * (ι₁.symm.trans ι₂)⁻¹ ∈
      (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range) :
    (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₁).symm ⟨x, hx⟩ =
      (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₂).symm
        ⟨(ι₁.symm.trans ι₂) * x * (ι₁.symm.trans ι₂)⁻¹, hx'⟩ := by
  apply (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₂).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  show absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂
      ((absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₁).symm ⟨x, hx⟩) = _
  rw [absoluteGaloisRestrictionHomOfEquiv_conj ι₁ ι₂]
  congr 1
  congr 1
  have := congrArg Subtype.val
    ((absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₁).apply_symm_apply ⟨x, hx⟩)
  exact this

/-- **Choice independence at the raw level.**  The transfers built from two
algebraic-closure comparisons agree pointwise on `G_k`. -/
theorem absoluteGaloisTransferHom_choice_independent_raw [FiniteDimensional k L] [CharZero k]
    (ι₁ ι₂ : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (y : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteGaloisTransferHom (k := k) (L := L) ι₁ y =
      absoluteGaloisTransferHom (k := k) (L := L) ι₂ y := by
  letI hfin1 : (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₁).range.FiniteIndex :=
    (absoluteGaloisRestrictionHom_injective_and_finiteIndex (k := k) (L := L) ι₁).2.1
  letI hfin2 : (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range.FiniteIndex :=
    (absoluteGaloisRestrictionHom_injective_and_finiteIndex (k := k) (L := L) ι₂).2.1
  set g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := ι₁.symm.trans ι₂ with hg
  letI : ((absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range.comap
      ((MulAut.conj g :
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃*
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :
        (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))).FiniteIndex :=
    finiteIndex_comap_of_surjective _ (MulAut.conj g).surjective
  calc absoluteGaloisTransferHom (k := k) (L := L) ι₁ y
      = MonoidHom.transfer
          (((topologicalAbelianizationMk (G :=
              AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).toMonoidHom.comp
            (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₂).symm.toMonoidHom).comp
            (((MulAut.conj g :
              (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) ≃*
                (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)) :
              (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
                (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)).subgroupComap
              (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range)) y := by
        apply transfer_congr (range_eq_comap_conj ι₁ ι₂)
        intro x hx
        have hx' : g * x * g⁻¹ ∈
            (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι₂).range := by
          have hmem := (range_eq_comap_conj ι₁ ι₂) ▸ hx
          exact hmem
        show topologicalAbelianizationMk
            ((absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₁).symm ⟨x, hx⟩) =
          topologicalAbelianizationMk
            ((absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₂).symm
              ⟨g * x * g⁻¹, hx'⟩)
        rw [rangeEquiv_symm_conj ι₁ ι₂ x hx hx']
    _ = MonoidHom.transfer
          ((topologicalAbelianizationMk (G :=
              AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)).toMonoidHom.comp
            (absoluteGaloisRestrictionRangeEquiv (k := k) (L := L) ι₂).symm.toMonoidHom)
          ((MulAut.conj g) y) :=
        transfer_comap_mulEquiv (MulAut.conj g) _ y
    _ = absoluteGaloisTransferHom (k := k) (L := L) ι₂ y := by
        show MonoidHom.transfer _ (g * y * g⁻¹) = _
        exact monoidHom_apply_conj _ g y

/-- Coset-level formula for the descended transfer. -/
theorem galAbelianizationTransferHomOfEquiv_mk [FiniteDimensional k L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι
        (topologicalAbelianizationMk σ) =
      absoluteGaloisTransferHom (k := k) (L := L) ι σ :=
  topologicalAbelianizationLift_apply_mk _ σ

/-- **T5 — choice independence of transfer.**  The raw inclusions associated to two
algebraic-closure comparisons are conjugate; transfer into the abelianized target is
invariant under that conjugation, so the descended continuous maps agree. -/
theorem galAbelianizationTransferHom_choice_independent [FiniteDimensional k L] [CharZero k]
    (ι₁ ι₂ : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι₁ =
      galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι₂ := by
  apply topologicalAbelianization_lift_unique
  ext σ
  show galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι₁
      (topologicalAbelianizationMk σ) =
    galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι₂
      (topologicalAbelianizationMk σ)
  rw [galAbelianizationTransferHomOfEquiv_mk, galAbelianizationTransferHomOfEquiv_mk]
  exact absoluteGaloisTransferHom_choice_independent_raw ι₁ ι₂ σ

/-- **Canonical transfer specification.**  The canonical transfer equals the map formed
from any algebraic-closure comparison. -/
theorem galAbelianizationTransferHom_eq_ofEquiv [FiniteDimensional k L] [CharZero k]
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    galAbelianizationTransferHom (k := k) (L := L) =
      galAbelianizationTransferHomOfEquiv (k := k) (L := L) ι :=
  galAbelianizationTransferHom_choice_independent (k := k) (L := L)
    (algebraicClosureTowerEquiv (k := k) (L := L)) ι

end ChoiceIndependence

end LocalFieldBasics
