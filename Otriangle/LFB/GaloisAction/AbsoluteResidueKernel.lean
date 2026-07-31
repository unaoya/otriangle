import Otriangle.LFB.GaloisAction.ResidueRootExhaustion

/-!
# Kernel of the absolute residue Galois map

This file identifies the kernel of the absolute residue Galois map with the landed P-adic inertia
image.  The forward inclusion follows from the finite residue-exponent coordinates.  For the
converse, finite-layer root-of-unity exhaustion shows that trivial absolute residue image is
equivalent to trivial action on every residue class of the algebraic-closure valuation ring.

## Main results

* `LocalFieldBasics.absoluteResidueGalHom_eq_one_of_mem_toGal_range`: the landed inertia image is
  killed by the absolute residue Galois map.
* `LocalFieldBasics.absoluteResidueGalHom_eq_one_of_residue_action_trivial`: trivial residue action
  implies trivial absolute residue image.
* `LocalFieldBasics.toGal_range_le_absoluteResidueGalHom_ker`: subgroup form of the forward kernel
  bound.
* `LocalFieldBasics.residue_action_trivial_of_absoluteResidueGalHom_eq_one`: trivial absolute
  residue image forces trivial action on residue classes.
* `LocalFieldBasics.absoluteResidueGalHom_eq_one_iff_residue_action_trivial`: elementwise kernel
  membership is equivalent to trivial residue action.
* `LocalFieldBasics.mem_toGal_range_of_absoluteResidueGalHom_eq_one`: the reverse range inclusion.
* `LocalFieldBasics.absoluteResidueGalHom_ker`: the absolute residue kernel equals the landed
  P-adic inertia image.
-/

open ValuativeRel CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel Pointwise

noncomputable section

namespace LocalFieldBasics

universe u

/-- Mathlib's kernel definition of the valuation-subring inertia group agrees with the additive
inertia subgroup of its maximal ideal. -/
private lemma inertiaSubgroup_eq_maximalIdeal_inertia
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    ValuationSubring.inertiaSubgroup k (algClosureValuationSubring p k) =
      (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).inertia
          (ValuationSubring.decompositionSubgroup k
            (algClosureValuationSubring p k)) := by
  ext σ
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker,
    AddSubgroup.mem_inertia]
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h
      (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) x)
    exact Ideal.Quotient.eq.mp hx
  · intro h
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (h x)

/-- The range of `toGal` is the ideal-theoretic inertia subgroup of the maximal ideal in the
algebraic-closure valuation ring. -/
private lemma toGal_range_eq_maximalIdeal_inertia
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (toGal p k).range =
      (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).inertia
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) := by
  rw [toGal, MonoidHom.range_comp, Subgroup.range_subtype,
    inertiaSubgroup_eq_maximalIdeal_inertia p]
  rw [AddSubgroup.inertia_map_subtype,
    algClosure_decompositionSubgroup_eq_top, inf_top_eq]

-- The heartbeat limit is raised because elaboration of the residue-layer data against
-- mathlib v4.32.0 exceeds the default `whnf` budget.
set_option maxHeartbeats 1000000 in
/-- Every element of the landed P-adic inertia image maps to the identity under the absolute
residue Galois map. -/
theorem absoluteResidueGalHom_eq_one_of_mem_toGal_range
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : σ ∈ (toGal p k).range) :
    absoluteResidueGalHom (k := k) σ = 1 := by
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    (IsLocalRing.ResidueField ↥𝒪[k])
      (AlgebraicClosure (IsLocalRing.ResidueField ↥𝒪[k]))
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let e := InfiniteGalois.continuousMulEquivToLimit
    (IsLocalRing.ResidueField ↥𝒪[k])
      (AlgebraicClosure (IsLocalRing.ResidueField ↥𝒪[k]))
  apply e.injective
  change e (e.symm ((limit.isoLimitCone t).hom.hom
      (absoluteResidueGalHomToLimit (k := k) σ))) = e 1
  rw [e.apply_symm_apply, map_one]
  apply ProfiniteGrp.limit_ext
  intro E
  change (t.cone.π.app E).hom
      ((limit.isoLimitCone t).hom.hom
        (absoluteResidueGalHomToLimit (k := k) σ)) = 1
  change (((limit.isoLimitCone t).hom ≫ t.cone.π.app E).hom)
      (absoluteResidueGalHomToLimit (k := k) σ) = 1
  rw [limit.isoLimitCone_hom_π]
  rw [absoluteResidueGalHomToLimit, ResidueGalConeData.toLimit_proj]
  letI : Algebra (IsLocalRing.ResidueField ↥𝒪[k]) E.unop := E.unop.algebra'
  letI : Fintype (IsLocalRing.ResidueField ↥𝒪[k]) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis
    (IsLocalRing.ResidueField ↥𝒪[k]) E.unop
  letI : Finite (Module.Free.ChooseBasisIndex
      (IsLocalRing.ResidueField ↥𝒪[k]) E.unop) :=
    Module.Finite.finite_basis b
  letI : Finite E.unop :=
    Finite.of_surjective b.repr.symm b.repr.symm.surjective
  let n : ResidueDegree :=
    { val := Module.finrank (IsLocalRing.ResidueField ↥𝒪[k]) E.unop
      ne_zero := (Module.finrank_pos
        (R := IsLocalRing.ResidueField ↥𝒪[k])
          (M := E.unop)).ne' }
  change (finiteResidueGalZMod
      (κ := IsLocalRing.ResidueField ↥𝒪[k]) (E := E.unop)).symm
        ((limit.π residueExponentFunctor (Opposite.op n)).hom
          (residueExponentToLimit (k := k) σ)) = 1
  apply (finiteResidueGalZMod
    (κ := IsLocalRing.ResidueField ↥𝒪[k]) (E := E.unop)).injective
  rw [MulEquiv.apply_symm_apply, map_one, residueExponentToLimit_proj]
  apply Multiplicative.toAdd.injective
  simpa using residueExponentMap_eq_zero_of_mem_inertia p n σ hσ

/-- Triviality of the quotient action is equivalent to membership in the ideal-theoretic inertia
subgroup of the maximal ideal. -/
private lemma residue_action_trivial_iff_mem_maximalIdeal_inertia
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    (∀ x : ↥(algClosureValuationSubring p k),
        Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) (σ • x) =
        Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) x) ↔
      σ ∈ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).inertia
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) := by
  rw [AddSubgroup.mem_inertia]
  constructor
  · intro h x
    exact Ideal.Quotient.eq.mp (h x)
  · intro h x
    exact Ideal.Quotient.eq.mpr (h x)

/-- An automorphism acting trivially on the residue field of the algebraic-closure valuation ring
maps to the identity under the absolute residue Galois map. -/
theorem absoluteResidueGalHom_eq_one_of_residue_action_trivial
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : ∀ x : ↥(algClosureValuationSubring p k),
      Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) (σ • x) =
        Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) x) :
    absoluteResidueGalHom (k := k) σ = 1 := by
  apply absoluteResidueGalHom_eq_one_of_mem_toGal_range p σ
  rw [toGal_range_eq_maximalIdeal_inertia p]
  exact (residue_action_trivial_iff_mem_maximalIdeal_inertia p σ).mp hσ

/-- The landed P-adic inertia image is contained in the kernel of the absolute residue Galois
map. -/
theorem toGal_range_le_absoluteResidueGalHom_ker
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (toGal p k).range ≤
      (absoluteResidueGalHom (k := k)).toMonoidHom.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  exact absoluteResidueGalHom_eq_one_of_mem_toGal_range p σ hσ

-- The heartbeat limit is raised because elaboration of the residue-layer data against
-- mathlib v4.32.0 exceeds the default `whnf` budget.
set_option maxHeartbeats 1000000 in
/-- Triviality under the absolute residue map forces trivial action on every residue class of the
algebraic-closure valuation ring. -/
theorem residue_action_trivial_of_absoluteResidueGalHom_eq_one
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : absoluteResidueGalHom (k := k) σ = 1) :
    ∀ x : ↥(algClosureValuationSubring p k),
      IsLocalRing.residue ↥(algClosureValuationSubring p k) (σ • x) =
        IsLocalRing.residue ↥(algClosureValuationSubring p k) x := by
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    (IsLocalRing.ResidueField ↥𝒪[k])
      (AlgebraicClosure (IsLocalRing.ResidueField ↥𝒪[k]))
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let e := InfiniteGalois.continuousMulEquivToLimit
    (IsLocalRing.ResidueField ↥𝒪[k])
      (AlgebraicClosure (IsLocalRing.ResidueField ↥𝒪[k]))
  have hexplicit := congrArg e hσ
  change e (e.symm ((limit.isoLimitCone t).hom.hom
    (absoluteResidueGalHomToLimit (k := k) σ))) = e 1 at hexplicit
  rw [e.apply_symm_apply, map_one] at hexplicit
  intro x
  rcases residueClass_eq_zero_or_eq_finiteLayer_rootOfUnity
      p (IsLocalRing.residue ↥(algClosureValuationSubring p k) x) with
    hx0 | ⟨E, ζ, hζ, hζred⟩
  · calc
      IsLocalRing.residue ↥(algClosureValuationSubring p k) (σ • x) =
          σ • IsLocalRing.residue ↥(algClosureValuationSubring p k) x :=
        IsLocalRing.ResidueField.residue_smul
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ x
      _ = σ • 0 := by rw [hx0]
      _ = 0 := smul_zero σ
      _ = IsLocalRing.residue ↥(algClosureValuationSubring p k) x := hx0.symm
  · letI : Algebra (IsLocalRing.ResidueField ↥𝒪[k]) E := E.algebra'
    letI : Fintype (IsLocalRing.ResidueField ↥𝒪[k]) := Fintype.ofFinite _
    let b := Module.Free.chooseBasis (IsLocalRing.ResidueField ↥𝒪[k]) E
    letI : Finite (Module.Free.ChooseBasisIndex
        (IsLocalRing.ResidueField ↥𝒪[k]) E) :=
      Module.Finite.finite_basis b
    letI : Finite E :=
      Finite.of_surjective b.repr.symm b.repr.symm.surjective
    let n : ResidueDegree :=
      { val := Module.finrank (IsLocalRing.ResidueField ↥𝒪[k]) E
        ne_zero := (Module.finrank_pos
          (R := IsLocalRing.ResidueField ↥𝒪[k]) (M := E)).ne' }
    have hcoord := congrArg
      (fun z : ProfiniteGrp.limit F => z.val (Opposite.op E)) hexplicit
    change (((limit.isoLimitCone t).hom ≫
      t.cone.π.app (Opposite.op E)).hom)
        (absoluteResidueGalHomToLimit (k := k) σ) = 1 at hcoord
    rw [limit.isoLimitCone_hom_π] at hcoord
    rw [absoluteResidueGalHomToLimit,
      ResidueGalConeData.toLimit_proj] at hcoord
    change (finiteResidueGalZMod
        (κ := IsLocalRing.ResidueField ↥𝒪[k]) (E := E)).symm
          ((limit.π residueExponentFunctor (Opposite.op n)).hom
            (residueExponentToLimit (k := k) σ)) = 1 at hcoord
    have hexpMul := congrArg
      (finiteResidueGalZMod
        (κ := IsLocalRing.ResidueField ↥𝒪[k]) (E := E)) hcoord
    rw [MulEquiv.apply_symm_apply, map_one, residueExponentToLimit_proj] at hexpMul
    have hexp : Multiplicative.toAdd
        (residueExponentMap (k := k) n σ) = 0 := by
      simpa using congrArg Multiplicative.toAdd hexpMul
    have hspec := residueExponentMap_spec (k := k) n σ ζ
    have hspecval := congrArg
      (fun z : rootsOfUnity
        (Nat.card (IsLocalRing.ResidueField ↥𝒪[k]) ^ n.val - 1)
          (AlgebraicClosure k) => z.val.val) hspec
    change σ ζ.val.val =
      ζ.val.val ^ (Nat.card (IsLocalRing.ResidueField ↥𝒪[k]) ^
        (Multiplicative.toAdd (residueExponentMap (k := k) n σ)).val) at hspecval
    rw [hexp] at hspecval
    simp only [ZMod.val_zero, pow_zero, pow_one] at hspecval
    let z : ↥(algClosureValuationSubring p k) := ⟨ζ.val.val, hζ⟩
    have hzfixed : σ • z = z := by
      apply Subtype.ext
      exact hspecval
    calc
      IsLocalRing.residue ↥(algClosureValuationSubring p k) (σ • x) =
          σ • IsLocalRing.residue ↥(algClosureValuationSubring p k) x :=
        IsLocalRing.ResidueField.residue_smul
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ x
      _ = σ • IsLocalRing.residue ↥(algClosureValuationSubring p k) z := by
        rw [hζred]
      _ = IsLocalRing.residue ↥(algClosureValuationSubring p k) (σ • z) :=
        (IsLocalRing.ResidueField.residue_smul
          (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) σ z).symm
      _ = IsLocalRing.residue ↥(algClosureValuationSubring p k) z := by rw [hzfixed]
      _ = IsLocalRing.residue ↥(algClosureValuationSubring p k) x := hζred

/-- An automorphism has trivial absolute residue image exactly when it acts trivially on every
residue class of the algebraic-closure valuation ring. -/
theorem absoluteResidueGalHom_eq_one_iff_residue_action_trivial
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueGalHom (k := k) σ = 1 ↔
      ∀ x : ↥(algClosureValuationSubring p k),
        IsLocalRing.residue ↥(algClosureValuationSubring p k) (σ • x) =
          IsLocalRing.residue ↥(algClosureValuationSubring p k) x := by
  constructor
  · exact residue_action_trivial_of_absoluteResidueGalHom_eq_one p σ
  · exact absoluteResidueGalHom_eq_one_of_residue_action_trivial p σ

/-- An automorphism in the kernel of the absolute residue map belongs to the landed P-adic
inertia image. -/
theorem mem_toGal_range_of_absoluteResidueGalHom_eq_one
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : absoluteResidueGalHom (k := k) σ = 1) :
    σ ∈ (toGal p k).range := by
  rw [toGal_range_eq_maximalIdeal_inertia p]
  exact (residue_action_trivial_iff_mem_maximalIdeal_inertia p σ).mp
    (residue_action_trivial_of_absoluteResidueGalHom_eq_one p σ hσ)

/-- The kernel of the absolute residue Galois map is exactly the landed P-adic inertia image. -/
theorem absoluteResidueGalHom_ker
    (p : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    (absoluteResidueGalHom (k := k)).toMonoidHom.ker =
      (toGal p k).range := by
  apply le_antisymm
  · intro σ hσ
    exact mem_toGal_range_of_absoluteResidueGalHom_eq_one p σ
      (MonoidHom.mem_ker.mp hσ)
  · exact toGal_range_le_absoluteResidueGalHom_ker p

end LocalFieldBasics
