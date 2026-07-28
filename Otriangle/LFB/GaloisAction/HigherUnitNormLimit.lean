import Otriangle.LFB.GaloisAction.HigherUnitNormCorrection
import Otriangle.LFB.GaloisAction.HigherUnitIntersection
import Otriangle.LFB.GaloisAction.UnitsHerbrand
import Mathlib.Topology.Constructions

/-!
# Exact norm lifting on first higher units

This module upgrades one-step norm correction along the higher-unit filtration to an exact norm
preimage in `U⁽¹⁾`.  Correction fibers are nonempty by induction, closed without assuming
continuity of the representation norm, and nested.  Compactness of `U⁽¹⁾` and separation of the
higher-unit filtration then produce an exact norm preimage.

## Main result

* `LocalFieldBasics.higherUnitOne_mem_norm_range_of_invariant`: every invariant first higher unit
  in an unramified extension lies in the representation-norm range.
-/

open ValuativeRel IsLocalRing
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- Every positive-depth higher-unit group embeds into the first higher-unit group. -/
private theorem higherUnitGroup_le_one {n : ℕ} (hn : 1 ≤ n) :
    higherUnitGroup L n ≤ higherUnitGroup L 1 := by
  intro u hu
  exact Ideal.pow_le_pow_right hn hu

/-- Direct inclusion of a positive-depth higher-unit group into `U⁽¹⁾`, additively linearized. -/
private def higherUnitInclOneLinearMap {n : ℕ} (hn : 1 ≤ n) :
    Additive ↑(higherUnitGroup L n) →ₗ[ℤ]
      Additive ↑(higherUnitGroup L 1) :=
  (Subgroup.inclusion (higherUnitGroup_le_one (L := L) hn)).toAdditive.toIntLinearMap

/-- Direct Galois-equivariant inclusion of a positive higher-unit representation into `U⁽¹⁾`. -/
private def higherUnitInclOneRepHom {n : ℕ} (hn : 1 ≤ n) :
    higherUnitRep k L n ⟶ higherUnitRep k L 1 :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRep k L n).ρ (higherUnitRep k L 1).ρ
    (higherUnitInclOneLinearMap (L := L) hn) (by
      intro σ a
      rfl)

/-- The direct inclusion into the first higher-unit representation is injective. -/
private theorem higherUnitInclOneRepHom_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (higherUnitInclOneRepHom (k := k) (L := L) hn) := by
  intro a b hab
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg (fun z : higherUnitRep k L 1 =>
    (((Additive.toMul z : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ))) hab

/-- The representation norm on first higher units in representation coordinates. -/
private abbrev unitOneNormRep :
    higherUnitRep k L 1 →ₗ[ℤ] higherUnitRep k L 1 :=
  (higherUnitRep k L 1).norm.hom.toLinearMap

/-- The representation norm on first higher units in explicit additive coordinates. -/
private abbrev unitOneNorm :
    Additive ↑(higherUnitGroup L 1) →ₗ[ℤ]
      Additive ↑(higherUnitGroup L 1) :=
  (higherUnitRep k L 1).norm.hom.toLinearMap

/-- The tautological additive coordinates on the first higher-unit representation. -/
private abbrev unitOneToAdditive :
    higherUnitRep k L 1 ≃+ Additive ↑(higherUnitGroup L 1) :=
  Rep.toAdditive

/-- The tautological additive coordinates commute with the first higher-unit norm. -/
private theorem unitOneToAdditive_norm (y : higherUnitRep k L 1) :
    unitOneToAdditive (k := k) (L := L)
        (unitOneNormRep (k := k) (L := L) y) =
      unitOneNorm (k := k) (L := L)
        (unitOneToAdditive (k := k) (L := L) y) :=
  rfl

/-- Correction fiber carrying an explicit witness in the relevant higher-unit stage. -/
private def directCorrectionFiber
    (x : higherUnitRep k L 1) (n : ℕ) : Set (higherUnitRep k L 1) :=
  {y | ∃ e : higherUnitRep k L (n + 1),
    higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos n) e =
      x - unitOneNormRep (k := k) (L := L) y}

/-- The depth-one direct correction fiber is nonempty. -/
private theorem directCorrectionFiber_zero_nonempty
    (x : higherUnitRep k L 1) :
    (directCorrectionFiber (k := k) (L := L) x 0).Nonempty := by
  refine ⟨0, x, ?_⟩
  rw [map_zero, sub_zero]
  apply Additive.toMul.injective
  rfl

/-- One-step norm correction advances a nonempty direct correction fiber by one level. -/
private theorem directCorrectionFiber_succ_nonempty
    (h : IsUnramifiedLocalExt k L)
    (x : higherUnitRep k L 1)
    (hx : x ∈ (higherUnitRep k L 1).ρ.invariants)
    (n : ℕ)
    (hn : (directCorrectionFiber (k := k) (L := L) x n).Nonempty) :
    (directCorrectionFiber (k := k) (L := L) x (n + 1)).Nonempty := by
  obtain ⟨y, e, he⟩ := hn
  let j := higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos n)
  have heInv : e ∈ (higherUnitRep k L (n + 1)).ρ.invariants := by
    intro σ
    apply higherUnitInclOneRepHom_injective (k := k) (L := L) (Nat.succ_pos n)
    rw [Rep.hom_comm_apply, he]
    change (higherUnitRep k L 1).ρ σ
        (x - (higherUnitRep k L 1).ρ.norm y) =
      x - (higherUnitRep k L 1).ρ.norm y
    rw [map_sub, hx σ, Representation.self_norm_apply]
  obtain ⟨yc, z, hz⟩ := higherUnit_norm_correction_mod_succ
    h (Nat.succ_pos n) e heInv
  let yc1 : higherUnitRep k L 1 := j.hom yc
  refine ⟨y + yc1, z, ?_⟩
  have hcomp :
      higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos (n + 1)) z =
        j.hom ((higherUnitInclRepHom k L (n + 1)).hom z) := by
    apply Additive.toMul.injective
    rfl
  have hz' : (higherUnitInclRepHom k L (n + 1)).hom z =
      e - (higherUnitRep k L (n + 1)).norm.hom yc := hz
  have hjhz : j.hom ((higherUnitInclRepHom k L (n + 1)).hom z) =
      j.hom (e - (higherUnitRep k L (n + 1)).norm.hom yc) :=
    congrArg (fun t => j.hom t) hz'
  have hnat : (higherUnitRep k L 1).norm.hom (j.hom yc) =
      j.hom ((higherUnitRep k L (n + 1)).norm.hom yc) := by
    change (higherUnitRep k L 1).ρ.norm (j.hom yc) =
      j.hom ((higherUnitRep k L (n + 1)).ρ.norm yc)
    exact Rep.norm_comm_apply j yc
  calc
    higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos (n + 1)) z =
        j.hom ((higherUnitInclRepHom k L (n + 1)).hom z) := hcomp
    _ = j.hom (e - (higherUnitRep k L (n + 1)).norm.hom yc) := hjhz
    _ = j.hom e - j.hom ((higherUnitRep k L (n + 1)).norm.hom yc) :=
      map_sub j.hom e _
    _ = (x - unitOneNormRep (k := k) (L := L) y) -
        unitOneNormRep (k := k) (L := L) yc1 := by
      rw [he, ← hnat]
      rfl
    _ = x - unitOneNormRep (k := k) (L := L) (y + yc1) := by
      rw [map_add]
      abel

/-- All direct correction fibers of an invariant first higher unit are nonempty. -/
private theorem directCorrectionFiber_nonempty
    (h : IsUnramifiedLocalExt k L)
    (x : higherUnitRep k L 1)
    (hx : x ∈ (higherUnitRep k L 1).ρ.invariants) :
    ∀ n, (directCorrectionFiber (k := k) (L := L) x n).Nonempty := by
  intro n
  induction n with
  | zero => exact directCorrectionFiber_zero_nonempty x
  | succ n ih => exact directCorrectionFiber_succ_nonempty h x hx n ih

/-- The copy of `U⁽ⁿ⁺¹⁾` inside the additive first higher-unit group. -/
private abbrev higherUnitTailSubmodule (n : ℕ) :
    Submodule ℤ (Additive ↑(higherUnitGroup L 1)) :=
  ((higherUnitGroup L (n + 1)).subgroupOf
    (higherUnitGroup L 1)).toAddSubgroup.toIntSubmodule

/-- Preimage of a higher-unit tail under the first higher-unit norm. -/
private abbrev normTailSubmodule (n : ℕ) :
    Submodule ℤ (Additive ↑(higherUnitGroup L 1)) :=
  (higherUnitTailSubmodule (L := L) n).comap
    (unitOneNorm (k := k) (L := L))

/-- Topological correction fiber defined by membership of the norm error in `U⁽ⁿ⁺¹⁾`. -/
private def correctionFiber
    (x : Additive ↑(higherUnitGroup L 1)) (n : ℕ) :
    Set (Additive ↑(higherUnitGroup L 1)) :=
  {y | x - unitOneNorm (k := k) (L := L) y ∈
    higherUnitTailSubmodule (L := L) n}

/-- A direct correction witness supplies a point of the corresponding topological fiber. -/
private theorem correctionFiber_nonempty_of_direct
    (x : higherUnitRep k L 1) (n : ℕ)
    (hdirect : (directCorrectionFiber (k := k) (L := L) x n).Nonempty) :
    (correctionFiber (k := k) (L := L)
      (unitOneToAdditive (k := k) (L := L) x) n).Nonempty := by
  obtain ⟨y, e, he⟩ := hdirect
  refine ⟨unitOneToAdditive (k := k) (L := L) y, ?_⟩
  change unitOneToAdditive (k := k) (L := L) x -
      unitOneNorm (k := k) (L := L)
        (unitOneToAdditive (k := k) (L := L) y) ∈
    higherUnitTailSubmodule (L := L) n
  have he' : unitOneToAdditive (k := k) (L := L)
        (higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos n) e) =
      unitOneToAdditive (k := k) (L := L) x -
        unitOneNorm (k := k) (L := L)
          (unitOneToAdditive (k := k) (L := L) y) := by
    rw [← unitOneToAdditive_norm]
    exact congrArg (unitOneToAdditive (k := k) (L := L)) he
  change ((Additive.toMul
      (unitOneToAdditive (k := k) (L := L) x -
        unitOneNorm (k := k) (L := L)
          (unitOneToAdditive (k := k) (L := L) y)) :
        ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) ∈ higherUnitGroup L (n + 1)
  rw [← he']
  exact (Additive.toMul e).2

/-- The first higher-unit norm preserves every higher-unit tail. -/
private theorem unitOneNorm_preserves_tail (n : ℕ) :
    higherUnitTailSubmodule (L := L) n ≤
      normTailSubmodule (k := k) (L := L) n := by
  intro z hz
  let zn : Additive ↑(higherUnitGroup L (n + 1)) :=
    Additive.ofMul ⟨((Additive.toMul z : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ), hz⟩
  have hcomm := Rep.norm_comm_apply
    (f := higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos n)) zn
  have hzn : higherUnitInclOneRepHom (k := k) (L := L) (Nat.succ_pos n) zn = z := by
    apply Additive.toMul.injective
    rfl
  rw [hzn] at hcomm
  have hunit : unitOneNorm (k := k) (L := L) z =
      (higherUnitRep k L 1).ρ.norm z := rfl
  change ((Additive.toMul (unitOneNorm (k := k) (L := L) z) :
    ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) ∈ higherUnitGroup L (n + 1)
  rw [hunit, hcomm]
  exact (Additive.toMul
    ((higherUnitRep k L (n + 1)).norm.hom zn)).2

/-- Every nonempty topological correction fiber is closed. -/
private theorem correctionFiber_isClosed
    (x : Additive ↑(higherUnitGroup L 1)) (n : ℕ)
    (hnonempty : (correctionFiber (k := k) (L := L) x n).Nonempty) :
    IsClosed (correctionFiber (k := k) (L := L) x n) := by
  have hTailOpen : IsOpen (higherUnitTailSubmodule (L := L) n :
      Set (Additive ↑(higherUnitGroup L 1))) := by
    change IsOpen ((higherUnitGroup L (n + 1)).subgroupOf
      (higherUnitGroup L 1) : Set ↑(higherUnitGroup L 1))
    exact Subgroup.subgroupOf_isOpen _ _ (higherUnitGroup_isOpen (L := L) (n + 1))
  have hKOpen : IsOpen (normTailSubmodule (k := k) (L := L) n :
      Set (Additive ↑(higherUnitGroup L 1))) :=
    AddSubgroup.isOpen_mono
      (H₁ := (higherUnitTailSubmodule (L := L) n).toAddSubgroup)
      (H₂ := (normTailSubmodule (k := k) (L := L) n).toAddSubgroup)
      (unitOneNorm_preserves_tail (k := k) (L := L) n) hTailOpen
  have hKClosed : IsClosed (normTailSubmodule (k := k) (L := L) n :
      Set (Additive ↑(higherUnitGroup L 1))) :=
    AddSubgroup.isClosed_of_isOpen
      (normTailSubmodule (k := k) (L := L) n).toAddSubgroup hKOpen
  obtain ⟨a, ha⟩ := hnonempty
  have hfiber : correctionFiber (k := k) (L := L) x n =
      (fun y => y - a) ⁻¹'
        (normTailSubmodule (k := k) (L := L) n :
          Set (Additive ↑(higherUnitGroup L 1))) := by
    ext y
    change (x - unitOneNorm (k := k) (L := L) y ∈
        higherUnitTailSubmodule (L := L) n) ↔
      (unitOneNorm (k := k) (L := L) (y - a) ∈
        higherUnitTailSubmodule (L := L) n)
    have ha' : x - unitOneNorm (k := k) (L := L) a ∈
        higherUnitTailSubmodule (L := L) n := ha
    rw [map_sub]
    constructor
    · intro hy
      have hmem := (higherUnitTailSubmodule (L := L) n).sub_mem ha' hy
      convert hmem using 1
      abel
    · intro hy
      have hmem := (higherUnitTailSubmodule (L := L) n).sub_mem ha' hy
      convert hmem using 1
      abel
  rw [hfiber]
  exact hKClosed.preimage (continuous_id.sub continuous_const)

/-- The sequence of topological correction fibers is decreasing. -/
private theorem correctionFiber_antitone
    (x : Additive ↑(higherUnitGroup L 1)) (n : ℕ) :
    correctionFiber (k := k) (L := L) x (n + 1) ⊆
      correctionFiber (k := k) (L := L) x n := by
  intro y hy
  change x - unitOneNorm (k := k) (L := L) y ∈
    higherUnitTailSubmodule (L := L) (n + 1) at hy
  change x - unitOneNorm (k := k) (L := L) y ∈
    higherUnitTailSubmodule (L := L) n
  change ((Additive.toMul
      (x - unitOneNorm (k := k) (L := L) y) :
        ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) ∈
      higherUnitGroup L ((n + 1) + 1) at hy
  change ((Additive.toMul
      (x - unitOneNorm (k := k) (L := L) y) :
        ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) ∈ higherUnitGroup L (n + 1)
  exact higherUnitGroup_succ_le L (n + 1) hy

/-- Compactness gives a common point of all nonempty correction fibers. -/
private theorem correctionFiber_iInter_nonempty
    (x : Additive ↑(higherUnitGroup L 1))
    (hnonempty : ∀ n, (correctionFiber (k := k) (L := L) x n).Nonempty) :
    (⋂ n, correctionFiber (k := k) (L := L) x n).Nonempty := by
  have hUclosed : IsClosed (higherUnitGroup L 1 : Set 𝒪[L]ˣ) :=
    Subgroup.isClosed_of_isOpen _ (higherUnitGroup_isOpen (L := L) 1)
  letI : CompactSpace ↑(higherUnitGroup L 1) :=
    (Topology.IsClosedEmbedding.subtypeVal hUclosed).compactSpace
  let hclosed : ∀ n, IsClosed (correctionFiber (k := k) (L := L) x n) :=
    fun n => correctionFiber_isClosed x n (hnonempty n)
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (correctionFiber (k := k) (L := L) x)
    (correctionFiber_antitone x) hnonempty (hclosed 0).isCompact hclosed

/-- A point in every correction fiber is an exact norm preimage. -/
private theorem exact_of_mem_all_correctionFibers
    (x y : Additive ↑(higherUnitGroup L 1))
    (hy : y ∈ ⋂ n, correctionFiber (k := k) (L := L) x n) :
    x = unitOneNorm (k := k) (L := L) y := by
  let e : Additive ↑(higherUnitGroup L 1) :=
    x - unitOneNorm (k := k) (L := L) y
  have hall : ∀ n : ℕ,
      (((Additive.toMul e : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ)) ∈
        higherUnitGroup L n := by
    intro n
    cases n with
    | zero =>
        change ((((Additive.toMul e : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ) : 𝒪[L])) - 1 ∈
          (maximalIdeal 𝒪[L]) ^ 0
        simp
    | succ n =>
        have hn := Set.mem_iInter.mp hy n
        exact hn
  have hiall :
      (((Additive.toMul e : ↑(higherUnitGroup L 1)) : 𝒪[L]ˣ)) ∈
        (⨅ n : ℕ, higherUnitGroup L n) :=
    Subgroup.mem_iInf.mpr hall
  rw [iInf_higherUnitGroup_eq_bot] at hiall
  have heMul : Additive.toMul e = 1 := by
    apply Subtype.ext
    simpa using hiall
  have he : e = 0 := by
    apply Additive.toMul.injective
    simpa using heMul
  exact sub_eq_zero.mp he

/-- Every invariant first higher unit is a representation norm in an unramified extension. -/
theorem higherUnitOne_mem_norm_range_of_invariant
    (h : IsUnramifiedLocalExt k L)
    (x : higherUnitRep k L 1)
    (hx : x ∈ (higherUnitRep k L 1).ρ.invariants) :
    x ∈ LinearMap.range (higherUnitRep k L 1).norm.hom.toLinearMap := by
  have hdirect := directCorrectionFiber_nonempty h x hx
  let xA : Additive ↑(higherUnitGroup L 1) :=
    unitOneToAdditive (k := k) (L := L) x
  have hnonempty : ∀ n,
      (correctionFiber (k := k) (L := L) xA n).Nonempty := fun n =>
    correctionFiber_nonempty_of_direct x n (hdirect n)
  obtain ⟨y, hy⟩ := correctionFiber_iInter_nonempty xA hnonempty
  have heq := exact_of_mem_all_correctionFibers xA y hy
  let yR : higherUnitRep k L 1 :=
    (unitOneToAdditive (k := k) (L := L)).symm y
  refine ⟨yR, ?_⟩
  have hnorm : unitOneToAdditive (k := k) (L := L)
        ((higherUnitRep k L 1).norm.hom yR) =
      unitOneNorm (k := k) (L := L) y := by
    change unitOneToAdditive (k := k) (L := L)
        (unitOneNormRep (k := k) (L := L) yR) =
      unitOneNorm (k := k) (L := L) y
    rw [unitOneToAdditive_norm]
    simp [yR]
  apply (unitOneToAdditive (k := k) (L := L)).injective
  calc
    unitOneToAdditive (k := k) (L := L)
        ((higherUnitRep k L 1).norm.hom yR) =
      unitOneNorm (k := k) (L := L) y := hnorm
    _ = xA := heq.symm
    _ = unitOneToAdditive (k := k) (L := L) x := rfl

end LocalFieldBasics
