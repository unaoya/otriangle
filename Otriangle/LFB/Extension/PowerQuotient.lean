import Otriangle.LFB.Extension.NormOpenness
import Otriangle.LFB.LocalField.OrdHom

/-!
# Finite power quotients of p-adic fields

This module proves that the subgroup of `n`-th powers in the multiplicative group of a finite
extension of `ℚ_p` is open and has finite index when `n` is nonzero.  The analytic input is the
p-adic exponential/logarithm equivalence on sufficiently deep higher units; the valuation
direction is handled by `ordHom`.

## Main results

- `LocalFieldBasics.deepUnits_subset_powRange_padic`: sufficiently deep higher units are
  `n`-th powers.
- `LocalFieldBasics.powRange_open_finiteIndex_padic`: the `n`-th-power subgroup is open and has
  finite index.
- `LocalFieldBasics.finite_powerQuotient_padic`: `kˣ/(kˣ)^n` is finite.
-/

open ValuativeRel IsLocalRing
open scoped NNReal Topology Nat ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- Sufficiently deep higher units are `n`-th powers in a finite extension of `ℚ_p`.

Proved by combining:
- the spectral-norm description of higher units;
- the logarithm estimate on a sufficiently small norm ball;
- `normBallUnitsEquivBall`, with multiplication by `(n : k)⁻¹` on the additive side. -/
theorem deepUnits_subset_powRange_padic
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ,
      (higherUnitGroup k m).map
          (Units.map (algebraMap 𝒪[k] k).toMonoidHom) ≤
        (powMonoidHom n : kˣ →* kˣ).range := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[k]
  let r := spectralNorm ℚ_[p] k (π : k)
  have hrpos : 0 < r := by
    dsimp [r]
    letI := spectralNormedField p k
    exact norm_pos_iff.mpr (by exact_mod_cast hπ.ne_zero)
  have hrlt : r < 1 := by
    dsimp [r]
    apply (mem_maximalIdeal_iff_spectralNorm_lt_one p k π).mp
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  let s := absRamificationIdx (p := p) k + 1
  have hscond : s * (p - 1) > absRamificationIdx (p := p) k := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc
      absRamificationIdx (p := p) k < absRamificationIdx (p := p) k + 1 :=
        Nat.lt_succ_self _
      _ ≤ (absRamificationIdx (p := p) k + 1) * (p - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      _ = s * (p - 1) := by rfl
  let c := r ^ s
  have hcpos : 0 < c := by
    dsimp [c]
    exact pow_pos hrpos _
  have hc0 : 0 ≤ c := hcpos.le
  have hcp : c ^ (p - 1) * (p : ℝ) < 1 := by
    exact (deepUnits_ball_numeric p k hπ s).2.mpr hscond
  letI := spectralNontriviallyNormedField p k
  haveI := spectralIsUltrametricDist p k
  letI := spectralNormedAlgebra p k
  haveI : CompleteSpace k := spectralCompleteSpace p k
  have hnQ : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnK : (n : k) ≠ 0 := by
    simpa only [map_natCast] using
      ((map_ne_zero (algebraMap ℚ_[p] k)).mpr hnQ)
  let q : k := (n : k)⁻¹
  have hqne : q ≠ 0 := inv_ne_zero hnK
  have hqnormpos : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hcpos hqnormpos) hrlt
  let m := m₀ + s
  have hrpow : r ^ m < c / ‖q‖ := by
    rw [show m = m₀ + s by rfl, pow_add]
    calc
      r ^ m₀ * r ^ s ≤ r ^ m₀ * 1 := by
        gcongr
        exact pow_le_one₀ hrpos.le hrlt.le
      _ = r ^ m₀ := mul_one _
      _ < c / ‖q‖ := hm₀
  have hrpowc : r ^ m ≤ c := by
    rw [show m = m₀ + s by rfl, pow_add]
    calc
      r ^ m₀ * r ^ s ≤ 1 * r ^ s := by
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ hrpos.le hrlt.le)
          (pow_nonneg hrpos.le _)
      _ = c := by simp [c]
  refine ⟨m, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  let z : k := ((u : 𝒪[k]) : k)
  have hdeep := deepUnits_ball_numeric p k hπ m
  have hdiff : ‖z - 1‖ ≤ r ^ m := by
    change spectralNorm ℚ_[p] k (z - 1) ≤ r ^ m
    have hmem := (hdeep.1 ((u : 𝒪[k]) - 1)).mp hu
    change spectralNorm ℚ_[p] k ((((u : 𝒪[k]) - 1 : 𝒪[k]) : k)) ≤ r ^ m at hmem
    simpa [z] using hmem
  have hdiffc : ‖z - 1‖ ≤ c := hdiff.trans hrpowc
  have hdiffcond : ‖z - 1‖ ^ (p - 1) * (p : ℝ) < 1 :=
    cond_strict_mono p (norm_nonneg _) hdiffc hcp
  have hlogle : ‖kLog z‖ ≤ ‖z - 1‖ := norm_kLog_le p hdiffcond.le
  have hxle : ‖q * kLog z‖ ≤ c := by
    rw [norm_mul]
    calc
      ‖q‖ * ‖kLog z‖ ≤ ‖q‖ * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_left hlogle (norm_nonneg q)
      _ ≤ ‖q‖ * r ^ m :=
        mul_le_mul_of_nonneg_left hdiff (norm_nonneg q)
      _ ≤ ‖q‖ * (c / ‖q‖) := (mul_lt_mul_of_pos_left hrpow hqnormpos).le
      _ = c := mul_div_cancel₀ c hqnormpos.ne'
  let uc : ↥(normBallUnits p k c hc0 (lt_one_of_cond p hc0 hcp.le)) :=
    ⟨u, by
      rw [mem_normBallUnits_iff]
      exact hdiffc⟩
  let xb : ↥(normBallSubmodule p k c hc0) :=
    ⟨q * kLog z, by
      rw [mem_normBallSubmodule_iff]
      exact hxle⟩
  let E := normBallUnitsEquivBall p k c hc0 hcp
  let yb := E.symm (Multiplicative.ofAdd xb)
  have hypow : yb ^ n = uc := by
    apply E.injective
    rw [map_pow]
    dsimp [yb]
    rw [E.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change n • (q * kLog z) = kLog z
    rw [nsmul_eq_mul, ← mul_assoc]
    change (n : k) * (n : k)⁻¹ * kLog z = kLog z
    rw [mul_inv_cancel₀ hnK, one_mul]
  refine ⟨(Units.map (algebraMap 𝒪[k] k).toMonoidHom) (yb : 𝒪[k]ˣ), ?_⟩
  change ((Units.map (algebraMap 𝒪[k] k).toMonoidHom) (yb : 𝒪[k]ˣ)) ^ n =
    (Units.map (algebraMap 𝒪[k] k).toMonoidHom) u
  rw [← map_pow]
  exact congrArg (Units.map (algebraMap 𝒪[k] k).toMonoidHom)
    (congrArg Subtype.val hypow)

/-- The subgroup of `n`-th powers in a finite extension of `ℚ_p` is open and has finite
index.

Proved by combining:
- openness of the image of a sufficiently deep higher-unit subgroup;
- compactness of the integer-unit subgroup;
- finite index of `nℤ` in the valuation group and surjectivity of `ordHom`;
- the relative-index formula for `H ≤ H ⊔ U`. -/
theorem powRange_open_finiteIndex_padic
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ℕ) (hn : n ≠ 0) :
    IsOpen ((powMonoidHom n : kˣ →* kˣ).range : Set kˣ) ∧
      (powMonoidHom n : kˣ →* kˣ).range.FiniteIndex := by
  let H : Subgroup kˣ := (powMonoidHom n).range
  let U : Subgroup kˣ := (integerUnitsHom k).range
  let J : Subgroup kˣ := H ⊔ U
  let d : ℤ := n
  let D : Subgroup (Multiplicative ℤ) := (AddSubgroup.zmultiples d).toSubgroup
  have hHopen : IsOpen (H : Set kˣ) := by
    obtain ⟨m, hm⟩ := deepUnits_subset_powRange_padic (k := k) p n hn
    exact Subgroup.isOpen_mono hm (mappedHigherUnitGroup_isOpen_padic (k := k) p m)
  have hUcompact : IsCompact (U : Set kˣ) := by
    change IsCompact (Set.range (integerUnitsHom k))
    exact isCompact_range <| Units.continuous_map (Continuous.subtype_val continuous_id)
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hUcompact
  have hHUopen : IsOpen (H.subgroupOf U : Set U) :=
    Subgroup.subgroupOf_isOpen U H hHopen
  haveI : Finite (U ⧸ H.subgroupOf U) :=
    Subgroup.quotient_finite_of_isOpen (H.subgroupOf U) hHUopen
  have hHUfinite : H.IsFiniteRelIndex U := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
    exact Subgroup.finiteIndex_of_finite_quotient
  have hDfinite : D.FiniteIndex := by
    change (AddSubgroup.zmultiples d).toSubgroup.FiniteIndex
    rw [AddSubgroup.finiteIndex_toSubgroup_iff, AddSubgroup.finiteIndex_iff,
      Int.index_zmultiples]
    have hdne : d ≠ 0 := by
      dsimp [d]
      exact_mod_cast hn
    exact (Int.natAbs_pos.mpr hdne).ne'
  letI : D.FiniteIndex := hDfinite
  have hDle : D ≤ H.map (ordHom k) := by
    intro z hz
    change Multiplicative.toAdd z ∈ AddSubgroup.zmultiples d at hz
    rw [Int.mem_zmultiples_iff] at hz
    obtain ⟨m, hm⟩ := hz
    obtain ⟨x, hx⟩ := ordHom_surjective (L := k) (Multiplicative.ofAdd m)
    refine ⟨x ^ n, ?_, ?_⟩
    · change x ^ n ∈ (powMonoidHom n : kˣ →* kˣ).range
      exact ⟨x, rfl⟩
    · rw [map_pow, hx]
      apply (show Function.Injective (@Multiplicative.toAdd ℤ) from fun _ _ h ↦ h)
      change (n : ℤ) * m = Multiplicative.toAdd z
      rw [hm]
  have hUker : U = (ordHom k).ker := by
    apply le_antisymm
    · rintro u ⟨w, rfl⟩
      exact integerUnits_mem_ker_ord w
    · intro u hu
      change ordHom k u = 1 at hu
      exact (ordHom_eq_one_iff u).mp hu
  have hDleJmap : D ≤ J.map (ordHom k) :=
    hDle.trans (Subgroup.map_mono le_sup_left)
  have hJmapfinite : (J.map (ordHom k)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hDleJmap
  have hkerJ : (ordHom k).ker ≤ J := by
    rw [← hUker]
    exact le_sup_right
  have hJindex : (J.map (ordHom k)).index = J.index :=
    Subgroup.index_map_eq J (ordHom_surjective (L := k)) hkerJ
  have hJfinite : J.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← hJindex]
    exact hJmapfinite.index_ne_zero
  letI : J.FiniteIndex := hJfinite
  have hHJfinite : H.IsFiniteRelIndex J := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
    simpa only [J, Subgroup.relIndex_sup_left] using hHUfinite.relIndex_ne_zero
  have hHfinite : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,
      ← Subgroup.relIndex_mul_index (show H ≤ J by exact le_sup_left)]
    exact mul_ne_zero hHJfinite.relIndex_ne_zero hJfinite.index_ne_zero
  exact ⟨hHopen, hHfinite⟩

/-- The quotient of the multiplicative group of a finite extension of `ℚ_p` by its
`n`-th powers is finite.

Proved by combining:
- `powRange_open_finiteIndex_padic`;
- the finite-index characterization of a subgroup quotient. -/
theorem finite_powerQuotient_padic
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (n : ℕ) (hn : n ≠ 0) :
    Finite (kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range) := by
  exact Subgroup.finiteIndex_iff_finite_quotient.mp
    (powRange_open_finiteIndex_padic (k := k) p n hn).2

/-- **有限指数部分群の自動開性**: p 進局所体の単数群では、有限指数部分群は
冪部分群 `(kˣ)^n`（`n` = 指数）を含むため自動的に開になる。抽象 profinite 完備化と
位相的完備化の一致（完備化形主定理・補 2）の鍵。 -/
theorem finiteIndex_isOpen_units_padic
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    (U : Subgroup kˣ) [U.FiniteIndex] :
    IsOpen (U : Set kˣ) := by
  have hn : U.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hsub : ((powMonoidHom U.index : kˣ →* kˣ).range : Subgroup kˣ) ≤ U := by
    rintro x ⟨y, rfl⟩
    exact Subgroup.pow_index_mem U y
  exact Subgroup.isOpen_mono hsub
    (powRange_open_finiteIndex_padic (k := k) p U.index hn).1

end LocalFieldBasics
