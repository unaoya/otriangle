import Otriangle.LFB.GaloisAction.ResidueExponent
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The absolute residue Galois cone

Finite Galois extensions of the residue field form the target diagram for the absolute residue
Galois map.  This file records the compatible-cone interface, proves objectwise cofinality, and
constructs the inverse-limit map associated to any supplied cone.

## Main results

* `LocalFieldBasics.ResidueGalConeData`: compatible continuous finite-layer maps.
* `LocalFieldBasics.unramifiedResidueTowerCofinal`: objectwise unramified cofinality.
* `LocalFieldBasics.ResidueGalConeData.toLimit`: the inverse-limit map induced by a cone.
* `LocalFieldBasics.absoluteResidueGalHomToLimit`: the Frobenius-coordinate map to the residue
  Galois inverse limit.
* `LocalFieldBasics.absoluteResidueGalHom`: the resulting absolute residue Galois map.
-/

open ValuativeRel CategoryTheory CategoryTheory.Limits
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- A compatible family of continuous maps from the absolute Galois group of `k` to every finite
Galois layer of the residue-field algebraic closure. -/
structure ResidueGalConeData (k : Type*)
    [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where
  /-- The component at a finite residue Galois layer. -/
  hom : ∀ E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]),
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →* (E ≃ₐ[𝓀[k]] E)
  /-- Every finite residue component is continuous. -/
  continuous : ∀ E, Continuous (hom E)
  /-- Compatibility with residue-field restriction. -/
  compatible : ∀ {E M : FiniteGaloisIntermediateField 𝓀[k]
      (AlgebraicClosure 𝓀[k])} (h : E ≤ M)
      (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k),
    ((finGaloisGroupFunctor 𝓀[k] (AlgebraicClosure 𝓀[k])).map
      (homOfLE h).op) (hom M σ) = hom E σ

-- The heartbeat limit is raised because elaboration of the layer data against mathlib v4.32.0
-- exceeds the default `whnf` budget.
set_option maxHeartbeats 1000000 in
/-- Every finite Galois residue layer has the same automorphism group as an unramified local layer
of the same degree.

The unramified layer exists because a finite-dimensional field extension has positive finrank.
Both automorphism groups are finite cyclic groups, and their cardinalities equal their common
extension degree. -/
theorem unramifiedResidueTowerCofinal
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    ∃ d : UnramifiedLayerData k (Module.finrank 𝓀[k] E),
      letI : Field d.U := d.fieldU
      letI : Algebra k d.U := d.algebraU
      Nonempty ((d.U ≃ₐ[k] d.U) ≃* (E ≃ₐ[𝓀[k]] E)) := by
  have hn : Module.finrank 𝓀[k] E ≠ 0 :=
    (Module.finrank_pos (R := 𝓀[k]) (M := E)).ne'
  obtain ⟨d⟩ := unramifiedLayer_exists (k := k) (Module.finrank 𝓀[k] E) hn
  refine ⟨d, ?_⟩
  letI : Field d.U := d.fieldU
  letI : ValuativeRel d.U := d.valuativeRelU
  letI : TopologicalSpace d.U := d.topologicalSpaceU
  letI : IsNonarchimedeanLocalField d.U := d.localFieldU
  letI : Algebra k d.U := d.algebraU
  letI : FiniteDimensional k d.U := d.finiteDimensionalU
  letI : IsGalois k d.U := d.isGaloisU
  letI : ValuativeExtension k d.U := d.valuativeExtensionU
  have hcard : Nat.card (d.U ≃ₐ[k] d.U) =
      Nat.card (E ≃ₐ[𝓀[k]] E) := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      d.finrank_eq]
  letI : IsCyclic (d.U ≃ₐ[k] d.U) := isCyclic_of_unramified d.unramified
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  letI : Finite E := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  letI : IsCyclic (E ≃ₐ[𝓀[k]] E) := inferInstance
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- A compatible residue cone determines a continuous homomorphism into Mathlib's explicit model
of the profinite inverse limit. -/
noncomputable def ResidueGalConeData.toExplicitLimit
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (c : ResidueGalConeData k) :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor
        𝓀[k] (AlgebraicClosure 𝓀[k]))) where
  toMonoidHom :=
    { toFun := fun σ =>
        { val := fun E => c.hom E.unop σ
          property := fun {E M} f => by
            change ((finGaloisGroupFunctor 𝓀[k]
              (AlgebraicClosure 𝓀[k])).map f) (c.hom E.unop σ) = c.hom M.unop σ
            have hf : (homOfLE f.unop.le).op = f := Subsingleton.elim _ _
            rw [← hf]
            exact c.compatible f.unop.le σ }
      map_one' := by
        apply ProfiniteGrp.limit_ext
        intro E
        exact map_one (c.hom E.unop)
      map_mul' := fun σ τ => by
        apply ProfiniteGrp.limit_ext
        intro E
        exact map_mul (c.hom E.unop) σ τ }
  continuous_toFun := by
    rw [continuous_induced_rng]
    refine continuous_pi (fun E => ?_)
    convert! c.continuous E.unop
    exact (DiscreteTopology.eq_bot
      (α := E.unop ≃ₐ[𝓀[k]] E.unop)).symm

/-- A compatible residue cone determines a continuous homomorphism into the categorical inverse
limit of all finite residue Galois groups. -/
noncomputable def ResidueGalConeData.toLimit
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (c : ResidueGalConeData k) :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      ↥(limit (InfiniteGalois.asProfiniteGaloisGroupFunctor
        𝓀[k] (AlgebraicClosure 𝓀[k])) : ProfiniteGrp) := by
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  exact (limit.isoLimitCone
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩).inv.hom.comp
      c.toExplicitLimit

/-- Projection from a compatible residue cone's categorical limit recovers its finite component. -/
theorem ResidueGalConeData.toLimit_proj
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (c : ResidueGalConeData k)
    (E : (FiniteGaloisIntermediateField 𝓀[k]
      (AlgebraicClosure 𝓀[k]))ᵒᵖ)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    (limit.π (InfiniteGalois.asProfiniteGaloisGroupFunctor
      𝓀[k] (AlgebraicClosure 𝓀[k])) E).hom (c.toLimit σ) =
      c.hom E.unop σ := by
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  change (((limit.isoLimitCone t).inv ≫ limit.π F E).hom)
      (c.toExplicitLimit σ) = c.hom E.unop σ
  rw [limit.isoLimitCone_inv_π]
  rfl

/-! ## Frobenius-coordinate absolute residue map -/

/-- The positive degree attached to a finite Galois residue layer. -/
private def absoluteResidueDegree
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) : ResidueDegree := by
  letI : Algebra 𝓀[k] E := E.algebra'
  exact
    { val := Module.finrank 𝓀[k] E
      ne_zero := (Module.finrank_pos (R := 𝓀[k]) (M := E)).ne' }

/-- Frobenius power actions on all ambient roots determine exponent one at a positive degree. -/
private theorem absoluteResidueExponent_eq_one
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (n : ResidueDegree) (e : ZMod n.val)
    (he : ∀ ζ : rootsOfUnity
        (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k),
      ζ ^ (Nat.card 𝓀[k] ^ e.val) = ζ ^ Nat.card 𝓀[k]) :
    e = 1 := by
  let q := Nat.card 𝓀[k]
  let Q := q ^ n.val - 1
  have hq : 2 ≤ q :=
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).succ_le
  have hn : 0 < n.val := Nat.pos_of_ne_zero n.ne_zero
  by_cases hn1 : n.val = 1
  · letI : Subsingleton (ZMod n.val) := by rw [hn1]; infer_instance
    exact Subsingleton.elim _ _
  have hn2 : 2 ≤ n.val := by omega
  have hQ0 : Q ≠ 0 := by
    dsimp [Q]
    have hp : 1 < q ^ n.val := one_lt_pow₀ (by omega) n.ne_zero
    omega
  letI : NeZero n.val := ⟨n.ne_zero⟩
  letI : NeZero Q := ⟨hQ0⟩
  letI : IsCyclic (rootsOfUnity Q (AlgebraicClosure k)) :=
    (ambientRootsOfUnityCyclic (k := k) n).1
  obtain ⟨ζ, hζ⟩ :=
    (IsCyclic.exists_ofOrder_eq_natCard :
      ∃ ζ : rootsOfUnity Q (AlgebraicClosure k),
        orderOf ζ = Nat.card (rootsOfUnity Q (AlgebraicClosure k)))
  have horder : orderOf ζ = Q :=
    hζ.trans (ambientRootsOfUnityCyclic (k := k) n).2
  have hpows : ζ ^ (q ^ e.val) = ζ ^ q := by
    simpa [q, Q] using he ζ
  have hmod : q ^ e.val ≡ q [MOD Q] := by
    rw [← horder]
    exact pow_eq_pow_iff_modEq.mp hpows
  have hpow_lt (j : ℕ) (hj : j < n.val) : q ^ j < Q := by
    by_cases hj0 : j = 0
    · subst j
      have hq2 : 4 ≤ q ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul hq hq
      have hmono : q ^ 2 ≤ q ^ n.val :=
        pow_le_pow_right₀ (by omega) hn2
      dsimp [Q]
      omega
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hqj2 : 2 ≤ q ^ j :=
        (one_lt_pow₀ (by omega) hj0).succ_le
      have hstep : q ^ j + 2 ≤ q ^ (j + 1) := by
        rw [pow_succ]
        nlinarith
      have hj1n : j + 1 ≤ n.val := by omega
      have hmono : q ^ (j + 1) ≤ q ^ n.val :=
        pow_le_pow_right₀ (by omega) hj1n
      dsimp [Q]
      omega
  have he_lt : e.val < n.val := ZMod.val_lt e
  have hq_lt : q < Q := by
    simpa only [pow_one] using hpow_lt 1 (by omega)
  have heqpow : q ^ e.val = q := by
    change q ^ e.val % Q = q % Q at hmod
    rw [Nat.mod_eq_of_lt (hpow_lt e.val he_lt),
      Nat.mod_eq_of_lt hq_lt] at hmod
    exact hmod
  have heval : e.val = 1 :=
    Nat.pow_right_injective hq (by simpa only [pow_one] using heqpow)
  calc
    e = (e.val : ZMod n.val) := (ZMod.natCast_zmod_val e).symm
    _ = 1 := by rw [heval]; norm_num

/-- An arithmetic Frobenius lift has exponent one in every finite residue coordinate. -/
private theorem residueExponentMap_eq_one_of_isArithFrobAt
    (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [fκ : Fintype 𝓀[k]]
    (n : ResidueDegree)
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : IsArithFrobAt ↥𝒪[k] σ
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) :
    residueExponentMap (k := k) n σ =
      Multiplicative.ofAdd (1 : ZMod n.val) := by
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (residueExponentMap (k := k) n σ) = 1
  apply absoluteResidueExponent_eq_one (k := k) n
  intro ζ
  let q := Nat.card 𝓀[k]
  let m := q ^ n.val - 1
  have hq : 2 ≤ q :=
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).succ_le
  have hqm : 1 < q ^ n.val := one_lt_pow₀ (by omega) n.ne_zero
  have hsuble : q ^ n.val - 1 ≤ q ^ n.val := Nat.sub_le _ _
  have hone : q ^ n.val - (q ^ n.val - 1) = 1 := by omega
  have hfull : Nat.Coprime (q ^ n.val - 1) (q ^ n.val) := by
    have hsym : Nat.Coprime (q ^ n.val) (q ^ n.val - 1) := by
      rw [← Nat.coprime_sub_self_left hsuble, hone]
      exact Nat.coprime_one_left _
    exact hsym.symm
  have hm : m.Coprime q := by
    dsimp [m]
    exact hfull.of_dvd dvd_rfl (dvd_pow_self q n.ne_zero)
  have hzpow : ζ.val.val ^ m = 1 := by
    simpa [m, q, Nat.card_eq_fintype_card] using congrArg Units.val ζ.property
  have hfrob := arithFrob_apply_rootOfUnity p k hσ hm hzpow
  have hspec := residueExponentMap_spec (k := k) n σ ζ
  have hspecval := congrArg
    (fun z : rootsOfUnity
      (Nat.card 𝓀[k] ^ n.val - 1) (AlgebraicClosure k) => z.val.val) hspec
  change σ ζ.val.val =
    ζ.val.val ^ (Nat.card 𝓀[k] ^
      (Multiplicative.toAdd (residueExponentMap (k := k) n σ)).val) at hspecval
  apply Subtype.ext
  apply Units.ext
  change ζ.val.val ^ (Nat.card 𝓀[k] ^
      (Multiplicative.toAdd (residueExponentMap (k := k) n σ)).val) =
    ζ.val.val ^ Nat.card 𝓀[k]
  exact hspecval.symm.trans hfrob

/-- The finite residue component obtained by projecting the global exponent and converting the
Frobenius coordinate back to a finite-field automorphism. -/
private noncomputable def absoluteResidueComponent
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (E ≃ₐ[𝓀[k]] E) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  letI : Finite E := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  exact
    { toMonoidHom :=
        (finiteResidueGalZMod (κ := 𝓀[k]) (E := E)).symm.toMonoidHom.comp
          ((limit.π residueExponentFunctor
            (Opposite.op (absoluteResidueDegree E))).hom.toMonoidHom.comp
            (residueExponentToLimit (k := k)).toMonoidHom)
      continuous_toFun := by
        have hcoord : Continuous
            (finiteResidueGalZMod (κ := 𝓀[k]) (E := E)).symm :=
          continuous_of_discreteTopology
        exact hcoord.comp ((limit.π residueExponentFunctor
            (Opposite.op (absoluteResidueDegree E))).hom.continuous.comp
              (residueExponentToLimit (k := k)).continuous) }

/-- An irreducible name for a finite residue Galois group object.  It prevents elaboration of
compatibility statements from expanding the entire intermediate-field subobject tower. -/
noncomputable def FiniteResidueGal
    {κ : Type*} [Field κ]
    (E : (FiniteGaloisIntermediateField κ (AlgebraicClosure κ))ᵒᵖ) : FiniteGrp :=
  (finGaloisGroupFunctor κ (AlgebraicClosure κ)).obj E

/-- The finite component with its codomain expressed through `FiniteResidueGal`. -/
private noncomputable def absoluteResidueWrappedComponent
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) →*
      ↥(FiniteResidueGal (Opposite.op E)) :=
  (absoluteResidueComponent E).toMonoidHom

/-- The wrapped finite residue group has the usual finite-field automorphism group as carrier. -/
private noncomputable def absoluteResidueWrappedToRaw
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    ↥(FiniteResidueGal (Opposite.op E)) ≃* (E ≃ₐ[𝓀[k]] E) :=
  MulEquiv.refl _

/-- Restriction between wrapped finite residue Galois groups. -/
private noncomputable def absoluteResidueWrappedRestriction
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) :
    ↥(FiniteResidueGal (Opposite.op M)) →*
      ↥(FiniteResidueGal (Opposite.op E)) :=
  ((finGaloisGroupFunctor 𝓀[k] (AlgebraicClosure 𝓀[k])).map
    (homOfLE h).op).hom.hom

/-- Frobenius coordinates on the wrapped finite residue Galois group. -/
private noncomputable def absoluteResidueWrappedCoordinate
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    ↥(FiniteResidueGal (Opposite.op E)) ≃*
      Multiplicative (ZMod (absoluteResidueDegree E).val) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  letI : Finite E := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  exact (absoluteResidueWrappedToRaw E).trans
    (finiteResidueGalZMod (κ := 𝓀[k]) (E := E))

/-- The normalized cyclic coordinate on a finite residue Galois layer. -/
noncomputable def absoluteResidueFiniteCoordinate
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) :
    ↥((InfiniteGalois.asProfiniteGaloisGroupFunctor
      𝓀[k] (AlgebraicClosure 𝓀[k])).obj (Opposite.op E)) ≃*
      Multiplicative (ZMod (canonicalResidueDegree E).val) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  letI : Finite E := Finite.of_surjective b.repr.symm b.repr.symm.surjective
  exact (absoluteResidueWrappedToRaw E).trans
    (finiteResidueGalZMod (κ := 𝓀[k]) (E := E))

/-- A finite Galois intermediate residue field is finite as a type. -/
private theorem finiteResidueGal_finite
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])) : Finite E := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  let b := Module.Free.chooseBasis 𝓀[k] E
  letI : Finite (Module.Free.ChooseBasisIndex 𝓀[k] E) :=
    Module.Finite.finite_basis b
  exact Finite.of_surjective b.repr.symm b.repr.symm.surjective

/-- The algebra structure on an inclusion of finite residue Galois layers. -/
@[reducible] private noncomputable def finiteResidueTowerAlgebra
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) : Algebra E M :=
  RingHom.toAlgebra (IntermediateField.inclusion h)

/-- The named finite-residue inclusion algebra forms the expected scalar tower. -/
private theorem finiteResidueTowerScalar
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) :
    letI : Algebra 𝓀[k] E := E.algebra'
    letI : Algebra 𝓀[k] M := M.algebra'
    letI : Algebra E M := finiteResidueTowerAlgebra h
    IsScalarTower 𝓀[k] E M := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Algebra 𝓀[k] M := M.algebra'
  letI : Algebra E M := finiteResidueTowerAlgebra h
  exact IsScalarTower.of_algebraMap_eq (congrFun rfl)

/-- Evaluation of the wrapped coordinate is evaluation of `finiteResidueGalZMod` after unwrapping. -/
private theorem absoluteResidueWrappedCoordinate_apply
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (τ : ↥(FiniteResidueGal (Opposite.op E))) :
    absoluteResidueWrappedCoordinate E τ =
      letI : Algebra 𝓀[k] E := E.algebra'
      letI : Fintype 𝓀[k] := Fintype.ofFinite _
      letI : Finite E := finiteResidueGal_finite E
      finiteResidueGalZMod (κ := 𝓀[k]) (E := E)
        (absoluteResidueWrappedToRaw E τ) := by
  rfl

/-- Unwrapping the wrapped component recovers the original continuous component. -/
private theorem absoluteResidueWrappedComponent_toRaw
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueWrappedToRaw E (absoluteResidueWrappedComponent E σ) =
      absoluteResidueComponent E σ := by
  rfl

/-- Before sealing, the finite coordinate of a component is its degree projection from the
residue-exponent limit. -/
private theorem absoluteResidueComponent_coordinate_unsealed
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    letI : Algebra 𝓀[k] E := E.algebra'
    letI : Fintype 𝓀[k] := Fintype.ofFinite _
    letI : Finite E := finiteResidueGal_finite E
    finiteResidueGalZMod (κ := 𝓀[k]) (E := E) (absoluteResidueComponent E σ) =
      (limit.π residueExponentFunctor
        (Opposite.op (absoluteResidueDegree E))).hom
          (residueExponentToLimit (k := k) σ) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : Finite E := finiteResidueGal_finite E
  dsimp only [absoluteResidueComponent]
  exact (finiteResidueGalZMod (κ := 𝓀[k]) (E := E)).apply_symm_apply _

/-- Every finite component of an arithmetic Frobenius lift is finite-field Frobenius. -/
private theorem absoluteResidueComponent_eq_frobenius_of_isArithFrobAt
    (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [fκ : Fintype 𝓀[k]]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : IsArithFrobAt ↥𝒪[k] σ
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) :
    absoluteResidueComponent E σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E := by
  let targetFrob :=
    FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : Finite E := finiteResidueGal_finite E
  have hcanonical : absoluteResidueComponent E σ =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E := by
    apply (finiteResidueGalZMod (κ := 𝓀[k]) (E := E)).injective
    have hfrob :
        finiteResidueGalZMod (κ := 𝓀[k]) (E := E)
            (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E) =
          Multiplicative.ofAdd (1 : ZMod (Module.finrank 𝓀[k] E)) :=
      finiteResidueGalZMod_frobenius (κ := 𝓀[k]) (E := E)
    rw [hfrob]
    rw [absoluteResidueComponent_coordinate_unsealed]
    rw [residueExponentToLimit_proj]
    exact residueExponentMap_eq_one_of_isArithFrobAt
      p (absoluteResidueDegree E) σ hσ
  calc
    absoluteResidueComponent E σ =
        FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E := hcanonical
    _ = targetFrob := by
      apply AlgEquiv.ext
      intro x
      change x ^ @Fintype.card 𝓀[k] (Fintype.ofFinite 𝓀[k]) =
        x ^ @Fintype.card 𝓀[k] fκ
      have hcard : @Fintype.card 𝓀[k] (Fintype.ofFinite 𝓀[k]) =
          @Fintype.card 𝓀[k] fκ := by
        rw [← @Nat.card_eq_fintype_card 𝓀[k] (Fintype.ofFinite 𝓀[k]),
          ← @Nat.card_eq_fintype_card 𝓀[k] fκ]
      rw [hcard]

/-- Stable wrapped form of the finite-component evaluation formula. -/
private theorem absoluteResidueWrappedComponent_coordinate_core
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueWrappedCoordinate E (absoluteResidueWrappedComponent E σ) =
      (limit.π residueExponentFunctor
        (Opposite.op (absoluteResidueDegree E))).hom
          (residueExponentToLimit (k := k) σ) := by
  rw [absoluteResidueWrappedCoordinate_apply, absoluteResidueWrappedComponent_toRaw]
  exact absoluteResidueComponent_coordinate_unsealed E σ

/-- The public finite coordinate of a constructed component is its residue exponent. -/
private theorem absoluteResidueFiniteCoordinate_component
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueFiniteCoordinate E (absoluteResidueComponent E σ) =
      residueExponentMap (k := k)
        { val := (canonicalResidueDegree E).val
          ne_zero := (canonicalResidueDegree E).ne_zero } σ := by
  change absoluteResidueWrappedCoordinate E (absoluteResidueWrappedComponent E σ) = _
  rw [absoluteResidueWrappedComponent_coordinate_core, residueExponentToLimit_proj]
  rfl

/-- Wrapped restriction agrees with categorical finite Galois restriction after unwrapping. -/
private theorem absoluteResidueWrappedRestriction_toRaw
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (τ : ↥(FiniteResidueGal (Opposite.op M))) :
    ((finGaloisGroupFunctor 𝓀[k] (AlgebraicClosure 𝓀[k])).map
        (homOfLE h).op) (absoluteResidueWrappedToRaw M τ) =
      absoluteResidueWrappedToRaw E (absoluteResidueWrappedRestriction h τ) := by
  rfl

/-- Degrees of nested finite residue layers divide. -/
private theorem absoluteResidueDegree_dvd
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) : (absoluteResidueDegree E).val ∣ (absoluteResidueDegree M).val := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Algebra 𝓀[k] M := M.algebra'
  exact IntermediateField.finrank_dvd_of_le_right h

/-- Wrapped restriction is ordinary normal restriction in the named tower algebra. -/
private theorem absoluteResidueWrappedRestriction_toRestrictNormal
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (τ : ↥(FiniteResidueGal (Opposite.op M))) :
    letI : Algebra 𝓀[k] E := E.algebra'
    letI : Algebra 𝓀[k] M := M.algebra'
    letI : Algebra E M := finiteResidueTowerAlgebra h
    letI : IsScalarTower 𝓀[k] E M := finiteResidueTowerScalar h
    (AlgEquiv.restrictNormalHom E) (absoluteResidueWrappedToRaw M τ) =
      absoluteResidueWrappedToRaw E (absoluteResidueWrappedRestriction h τ) := by
  rfl

/-- Restricting an unwrapped component agrees with restricting its wrapped form. -/
private theorem absoluteResidueWrappedRestriction_component_toRestrictNormal
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    letI : Algebra 𝓀[k] E := E.algebra'
    letI : Algebra 𝓀[k] M := M.algebra'
    letI : Algebra E M := finiteResidueTowerAlgebra h
    letI : IsScalarTower 𝓀[k] E M := finiteResidueTowerScalar h
    (AlgEquiv.restrictNormalHom E) (absoluteResidueComponent M σ) =
      absoluteResidueWrappedToRaw E
        (absoluteResidueWrappedRestriction h (absoluteResidueWrappedComponent M σ)) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Algebra 𝓀[k] M := M.algebra'
  letI : Algebra E M := finiteResidueTowerAlgebra h
  letI : IsScalarTower 𝓀[k] E M := finiteResidueTowerScalar h
  exact (congrArg (AlgEquiv.restrictNormalHom E)
    (absoluteResidueWrappedComponent_toRaw M σ).symm).trans
      (absoluteResidueWrappedRestriction_toRestrictNormal h
        (absoluteResidueWrappedComponent M σ))

/-- Frobenius coordinates commute with wrapped restriction on the constructed components. -/
private theorem absoluteResidueWrappedRestriction_component_coordinate_core
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ZMod.castHom (absoluteResidueDegree_dvd h) (ZMod (absoluteResidueDegree E).val)
        (Multiplicative.toAdd
          (absoluteResidueWrappedCoordinate M (absoluteResidueWrappedComponent M σ))) =
      Multiplicative.toAdd
        (absoluteResidueWrappedCoordinate E
          (absoluteResidueWrappedRestriction h (absoluteResidueWrappedComponent M σ))) := by
  letI : Algebra 𝓀[k] E := E.algebra'
  letI : Algebra 𝓀[k] M := M.algebra'
  letI : Algebra E M := finiteResidueTowerAlgebra h
  letI : IsScalarTower 𝓀[k] E M := finiteResidueTowerScalar h
  letI : Fintype 𝓀[k] := Fintype.ofFinite _
  letI : Finite E := finiteResidueGal_finite E
  letI : Finite M := finiteResidueGal_finite M
  have hdiv : Module.finrank 𝓀[k] E ∣ Module.finrank 𝓀[k] M :=
    IntermediateField.finrank_dvd_of_le_right h
  have hM := congrArg
    (fun x => ZMod.castHom (absoluteResidueDegree_dvd h)
      (ZMod (absoluteResidueDegree E).val) (Multiplicative.toAdd x))
    (absoluteResidueWrappedCoordinate_apply M (absoluteResidueWrappedComponent M σ))
  have hMraw := congrArg
    (fun x => ZMod.castHom (absoluteResidueDegree_dvd h)
      (ZMod (absoluteResidueDegree E).val)
      (Multiplicative.toAdd (finiteResidueGalZMod (κ := 𝓀[k]) (E := M) x)))
    (absoluteResidueWrappedComponent_toRaw M σ)
  have hfinite := finiteResidueGalZMod_restrict hdiv (absoluteResidueComponent M σ)
  have hrestrict := congrArg
    (fun x => Multiplicative.toAdd
      (finiteResidueGalZMod (κ := 𝓀[k]) (E := E) x))
    (absoluteResidueWrappedRestriction_component_toRestrictNormal h σ)
  have hE := congrArg Multiplicative.toAdd
    (absoluteResidueWrappedCoordinate_apply E
      (absoluteResidueWrappedRestriction h (absoluteResidueWrappedComponent M σ))).symm
  exact hM.trans (hMraw.trans (hfinite.trans (hrestrict.trans hE)))

attribute [irreducible] FiniteResidueGal

set_option allowUnsafeReducibility true in
seal FiniteGaloisIntermediateField.toIntermediateField IntermediateField.toSubalgebra
  Subalgebra.toSubsemiring Subsemiring.toSubmonoid Submonoid.toSubsemigroup
  Subring.toSubsemiring IntermediateField.toSubfield Subfield.toSubring

/-- Under the irreducible wrapper and sealed subobject projections, a component evaluates to the
corresponding degree projection of `residueExponentToLimit`. -/
private theorem absoluteResidueWrappedComponent_coordinate
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueWrappedCoordinate E (absoluteResidueWrappedComponent E σ) =
      (limit.π residueExponentFunctor
        (Opposite.op (absoluteResidueDegree E))).hom
          (residueExponentToLimit (k := k) σ) := by
  exact absoluteResidueWrappedComponent_coordinate_core E σ

/-- Under sealing, restriction of a constructed wrapped component is reduction of its Frobenius
coordinate. -/
private theorem absoluteResidueWrappedRestriction_component_coordinate
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ZMod.castHom (absoluteResidueDegree_dvd h) (ZMod (absoluteResidueDegree E).val)
        (Multiplicative.toAdd
          (absoluteResidueWrappedCoordinate M (absoluteResidueWrappedComponent M σ))) =
      Multiplicative.toAdd
        (absoluteResidueWrappedCoordinate E
          (absoluteResidueWrappedRestriction h (absoluteResidueWrappedComponent M σ))) := by
  exact absoluteResidueWrappedRestriction_component_coordinate_core h σ

/-- The wrapped finite components commute with finite Galois restriction. -/
private theorem absoluteResidueWrappedComponent_compatible
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {E M : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k])}
    (h : E ≤ M) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueWrappedRestriction h (absoluteResidueWrappedComponent M σ) =
      absoluteResidueWrappedComponent E σ := by
  apply (absoluteResidueWrappedCoordinate E).injective
  apply Multiplicative.toAdd.injective
  have hrestrict :=
    (absoluteResidueWrappedRestriction_component_coordinate h σ).symm
  have hcomponentM := congrArg
    (fun x => ZMod.castHom (absoluteResidueDegree_dvd h)
      (ZMod (absoluteResidueDegree E).val) (Multiplicative.toAdd x))
    (absoluteResidueWrappedComponent_coordinate M σ)
  have hprojM := congrArg
    (fun x => ZMod.castHom (absoluteResidueDegree_dvd h)
      (ZMod (absoluteResidueDegree E).val) (Multiplicative.toAdd x))
    (residueExponentToLimit_proj (Opposite.op (absoluteResidueDegree M)) σ)
  have hcompatible := residueExponentMap_compatible
    (m := absoluteResidueDegree E) (n := absoluteResidueDegree M)
      (absoluteResidueDegree_dvd h) σ
  have hprojE := congrArg Multiplicative.toAdd
    (residueExponentToLimit_proj (Opposite.op (absoluteResidueDegree E)) σ).symm
  have hcomponentE := congrArg Multiplicative.toAdd
    (absoluteResidueWrappedComponent_coordinate E σ).symm
  exact hrestrict.trans
    (hcomponentM.trans (hprojM.trans (hcompatible.trans (hprojE.trans hcomponentE))))

set_option allowUnsafeReducibility true in
unseal FiniteGaloisIntermediateField.toIntermediateField IntermediateField.toSubalgebra
  Subalgebra.toSubsemiring Subsemiring.toSubmonoid Submonoid.toSubsemigroup
  Subring.toSubsemiring IntermediateField.toSubfield Subfield.toSubring

/-- The compatible raw finite components assembled from the sealed wrapped compatibility proof. -/
private noncomputable def absoluteResidueCone
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : ResidueGalConeData k where
  hom E := (absoluteResidueComponent E).toMonoidHom
  continuous E := (absoluteResidueComponent E).continuous
  compatible {E M} h σ := by
    have hM := congrArg
      (fun τ => ((finGaloisGroupFunctor 𝓀[k]
        (AlgebraicClosure 𝓀[k])).map (homOfLE h).op) τ)
      (absoluteResidueWrappedComponent_toRaw M σ).symm
    have hrestrict :=
      absoluteResidueWrappedRestriction_toRaw h (absoluteResidueWrappedComponent M σ)
    have hcompatible := congrArg (absoluteResidueWrappedToRaw E)
      (absoluteResidueWrappedComponent_compatible h σ)
    exact hM.trans
      (hrestrict.trans (hcompatible.trans (absoluteResidueWrappedComponent_toRaw E σ)))

/-- The Frobenius-coordinate absolute residue map into the inverse limit of all finite residue
Galois groups. -/
noncomputable def absoluteResidueGalHomToLimit
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      ↥(limit (InfiniteGalois.asProfiniteGaloisGroupFunctor
        𝓀[k] (AlgebraicClosure 𝓀[k])) : ProfiniteGrp) :=
  absoluteResidueCone.toLimit

/-- Applying the normalized cyclic coordinate to a finite projection of the absolute residue
Galois map recovers the residue exponent at the degree of that finite layer. -/
theorem absoluteResidueGalHomToLimit_proj_coordinate
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (E : FiniteGaloisIntermediateField 𝓀[k] (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    absoluteResidueFiniteCoordinate E
        ((limit.π (InfiniteGalois.asProfiniteGaloisGroupFunctor
          𝓀[k] (AlgebraicClosure 𝓀[k])) (Opposite.op E)).hom
            (absoluteResidueGalHomToLimit (k := k) σ)) =
      residueExponentMap (k := k)
        { val := (canonicalResidueDegree E).val
          ne_zero := (canonicalResidueDegree E).ne_zero } σ := by
  change absoluteResidueFiniteCoordinate E
      ((limit.π (InfiniteGalois.asProfiniteGaloisGroupFunctor
        𝓀[k] (AlgebraicClosure 𝓀[k])) (Opposite.op E)).hom
          (absoluteResidueCone.toLimit σ)) = _
  rw [ResidueGalConeData.toLimit_proj]
  change absoluteResidueFiniteCoordinate E
      (absoluteResidueComponent E σ) = _
  exact absoluteResidueFiniteCoordinate_component E σ

/-- An arithmetic Frobenius lift has finite-field Frobenius in every categorical limit
coordinate. -/
theorem absoluteResidueGalHomToLimit_proj_isArithFrobAt
    (p : ℕ) [Fact p.Prime]
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [Fintype 𝓀[k]]
    (E : FiniteGaloisIntermediateField 𝓀[k]
      (AlgebraicClosure 𝓀[k]))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hσ : IsArithFrobAt ↥𝒪[k] σ
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) :
    (limit.π (InfiniteGalois.asProfiniteGaloisGroupFunctor
      𝓀[k] (AlgebraicClosure 𝓀[k])) (Opposite.op E)).hom
        (absoluteResidueGalHomToLimit (k := k) σ) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[k] E := by
  change (limit.π (InfiniteGalois.asProfiniteGaloisGroupFunctor
      𝓀[k] (AlgebraicClosure 𝓀[k])) (Opposite.op E)).hom
        (absoluteResidueCone.toLimit σ) = _
  rw [ResidueGalConeData.toLimit_proj]
  exact absoluteResidueComponent_eq_frobenius_of_isArithFrobAt p E σ hσ

/-- The absolute residue Galois map obtained from the finite Frobenius coordinates and Mathlib's
continuous equivalence between the absolute residue Galois group and its finite-layer limit. -/
noncomputable def absoluteResidueGalHom
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    ContinuousMonoidHom
      (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
      (AlgebraicClosure 𝓀[k] ≃ₐ[𝓀[k]] AlgebraicClosure 𝓀[k]) :=
  let F := InfiniteGalois.asProfiniteGaloisGroupFunctor
    𝓀[k] (AlgebraicClosure 𝓀[k])
  let t : LimitCone F :=
    ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  (ContinuousMonoidHom.toContinuousMonoidHom
    (InfiniteGalois.continuousMulEquivToLimit
      𝓀[k] (AlgebraicClosure 𝓀[k])).symm).comp
    ((limit.isoLimitCone t).hom.hom.comp
      (absoluteResidueGalHomToLimit (k := k)))

end LocalFieldBasics
