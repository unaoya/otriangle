import Otriangle.LFB.GaloisAction.GalEquivExpLog
import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.Extension.UnitGroupExtension
import Otriangle.LFB.LocalField.HigherUnits

/-!
# Norm, exponential, trace, and openness

This module develops the p-adic analytic input for openness of finite-extension norm ranges.
It proves that the field norm intertwines the spectral exponential with the field trace and that
the trace of a positive spectral ball is an open additive subgroup.
-/

open ValuativeRel IsLocalRing
open scoped NNReal Topology Nat

noncomputable section

namespace LocalFieldBasics

/-- On their common spectral convergence domains, the p-adic exponential commutes with the
algebra map in a finite tower over `ℚ_[p]`. -/
private theorem kExp_algebraMap
    (p : ℕ) [Fact p.Prime]
    {k L : Type*} [Field k] [Field L]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [Algebra k L]
    [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    {y : k} (hy : spectralNorm ℚ_[p] k y ^ (p - 1) * (p : ℝ) < 1) :
    letI := spectralNontriviallyNormedField p k
    letI := spectralNontriviallyNormedField p L
    algebraMap k L (kExp y) = kExp (algebraMap k L y) := by
  letI := spectralNontriviallyNormedField p k
  letI := spectralNontriviallyNormedField p L
  haveI := spectralNormedAlgebra p k
  haveI := spectralNormedAlgebra p L
  haveI : CompleteSpace k := spectralCompleteSpace p k
  haveI : CompleteSpace L := spectralCompleteSpace p L
  have hc := AddMonoidHomClass.continuous_of_bound (algebraMap k L : k →+* L) 1
    (fun z => by
      rw [one_mul]
      exact le_of_eq (spectralNorm.eq_of_tower z).symm)
  have hball := mem_eball_expSeries_radius_of_ultra (K := k) p hy
  have hsum : Summable (fun n : ℕ => ((n ! : k))⁻¹ * y ^ n) := by
    refine (NormedSpace.norm_expSeries_summable_of_mem_ball' y hball).of_norm.congr fun n => ?_
    rw [smul_eq_mul]
  have hmap := Summable.map_tsum hsum (algebraMap k L : k →+* L) hc
  rw [kExp, hmap, kExp]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_inv₀, map_natCast, map_pow]

section NormExpTrace

variable {k L : Type*} [Field k] [Field L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]

/-- The field norm intertwines the spectral exponential and the field trace on their common
p-adic convergence domain. -/
theorem norm_exp_eq_exp_trace (x : L)
    (hx : spectralNorm ℚ_[p] L x ^ (p - 1) * p < 1)
    (htr : spectralNorm ℚ_[p] k (Algebra.trace k L x) ^ (p - 1) * p < 1) :
    letI := spectralNontriviallyNormedField p k
    letI := spectralNontriviallyNormedField p L
    Algebra.norm k (kExp x) = kExp (Algebra.trace k L x) := by
  letI := spectralNontriviallyNormedField p k
  letI := spectralNontriviallyNormedField p L
  haveI := spectralIsUltrametricDist p k
  haveI := spectralIsUltrametricDist p L
  haveI := spectralNormedAlgebra p k
  haveI := spectralNormedAlgebra p L
  haveI : CompleteSpace k := spectralCompleteSpace p k
  haveI : CompleteSpace L := spectralCompleteSpace p L
  classical
  have hexpSum (s : Finset (L ≃ₐ[k] L)) :
      kExp (∑ σ ∈ s, σ x) = ∏ σ ∈ s, kExp (σ x) := by
    induction s using Finset.induction_on with
    | empty => simp [kExp_zero]
    | @insert σ s hσ ih =>
      have hσx : ‖σ x‖ ^ (p - 1) * (p : ℝ) < 1 := by
        change spectralNorm ℚ_[p] L (σ x) ^ (p - 1) * (p : ℝ) < 1
        rw [spectralNorm_algEquiv p σ x]
        exact hx
      have hsumNorm : ‖∑ τ ∈ s, τ x‖ ≤ ‖x‖ := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) ?_
        intro τ _
        exact le_of_eq (spectralNorm_algEquiv p τ x)
      have hsum : ‖∑ τ ∈ s, τ x‖ ^ (p - 1) * (p : ℝ) < 1 := by
        calc
          ‖∑ τ ∈ s, τ x‖ ^ (p - 1) * (p : ℝ) ≤
              ‖x‖ ^ (p - 1) * (p : ℝ) := by gcongr
          _ < 1 := hx
      rw [Finset.sum_insert hσ, Finset.prod_insert hσ, kExp_add p hσx hsum, ih]
  apply (algebraMap k L).injective
  calc
    algebraMap k L (Algebra.norm k (kExp x)) =
        ∏ σ : L ≃ₐ[k] L, σ (kExp x) :=
      Algebra.norm_eq_prod_automorphisms k (kExp x)
    _ = ∏ σ : L ≃ₐ[k] L, kExp (σ x) := by
      refine Finset.prod_congr rfl fun σ _ => ?_
      exact kExp_algEquiv p σ hx
    _ = kExp (∑ σ : L ≃ₐ[k] L, σ x) := (hexpSum Finset.univ).symm
    _ = kExp (algebraMap k L (Algebra.trace k L x)) := by
      rw [trace_eq_sum_automorphisms x]
    _ = algebraMap k L (kExp (Algebra.trace k L x)) :=
      (kExp_algebraMap p htr).symm

end NormExpTrace

section TraceOpenness

variable {k L : Type*}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
variable (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
  [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
  [ValuativeExtension ℚ_[p] k]

/-- The image under the field trace of every positive-radius spectral ball is an open additive
subgroup of the ambient p-adic field. -/
private theorem trace_normBall_isOpen_of_pos (c : ℝ) (hc : 0 < c) :
    IsOpen ((Algebra.trace k L) ''
      (normBallSubmodule p L c hc.le : Set L)) := by
  rw [← spectral_topology_eq p k]
  letI := spectralNontriviallyNormedField p k
  letI := spectralNontriviallyNormedField p L
  haveI := spectralIsUltrametricDist p k
  haveI := spectralIsUltrametricDist p L
  haveI := spectralNormedAlgebra p k
  haveI := spectralNormedAlgebra p L
  have htrace : Algebra.trace k L ≠ 0 := Algebra.trace_ne_zero k L
  obtain ⟨z, hz⟩ : ∃ z : L, (Algebra.trace k L) z ≠ 0 := DFunLike.ne_iff.mp htrace
  let a : L := ((Algebra.trace k L) z)⁻¹ • z
  have haTrace : (Algebra.trace k L) a = 1 := by
    simp [a, hz]
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at haTrace
    exact zero_ne_one haTrace
  let B : AddSubgroup L :=
    (normBallSubmodule p L c hc.le).toAddSubgroup
  let H : AddSubgroup k := B.map (Algebra.trace k L).toAddMonoidHom
  have hcarrier : (H : Set k) =
      (Algebra.trace k L) '' (normBallSubmodule p L c hc.le : Set L) := rfl
  rw [← hcarrier]
  refine @AddSubgroup.isOpen_of_mem_nhds k _
    (spectralNormedField p k).toMetricSpace.toUniformSpace.toTopologicalSpace
    (by infer_instance) H 0 ?_
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds 0 (div_pos hc (norm_pos_iff.mpr ha))) ?_
  intro y hy
  have hyNorm : ‖y‖ < c / ‖a‖ := by
    simpa [Metric.mem_ball, dist_zero_right] using hy
  change ∃ x ∈ B, (Algebra.trace k L) x = y
  refine ⟨algebraMap k L y * a, ?_, ?_⟩
  · change spectralNorm ℚ_[p] L (algebraMap k L y * a) ≤ c
    change ‖algebraMap k L y * a‖ ≤ c
    rw [norm_mul, show ‖algebraMap k L y‖ = ‖y‖ by
      exact (spectralNorm.eq_of_tower y).symm]
    exact ((lt_div_iff₀ (norm_pos_iff.mpr ha)).mp hyNorm).le
  · rw [← Algebra.smul_def, map_smul, haTrace, smul_eq_mul, mul_one]

/-- The trace of a spectral lattice contains an additive neighborhood of zero, and hence is
open in the ambient valuative topology. -/
theorem trace_range_isOpen :
    ∃ (c : ℝ) (hc0 : 0 ≤ c),
      IsOpen ((Algebra.trace k L) ''
        (normBallSubmodule p L c hc0 : Set L)) := by
  exact ⟨1, zero_le_one, trace_normBall_isOpen_of_pos p 1 zero_lt_one⟩

end TraceOpenness

section DeepUnitNorms

variable {k L : Type*}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
variable (p : ℕ)

/-- The image in `kˣ` of every higher-unit subgroup is open. -/
theorem mappedHigherUnitGroup_isOpen_padic [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [ValuativeExtension ℚ_[p] k]
    (n : ℕ) :
    IsOpen (((higherUnitGroup k n).map
      (Units.map (algebraMap 𝒪[k] k).toMonoidHom) : Subgroup kˣ) : Set kˣ) := by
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
  have hrpowpos : 0 < r ^ n := pow_pos hrpos _
  have hrpowle : r ^ n ≤ 1 := pow_le_one₀ hrpos.le hrlt.le
  have hdeep := deepUnits_ball_numeric p k hπ n
  have hball : {x : k | spectralNorm ℚ_[p] k (x - 1) < r ^ n} ∈ 𝓝 (1 : k) := by
    rw [← spectral_topology_eq p k]
    letI := spectralNontriviallyNormedField p k
    letI : TopologicalSpace k :=
      (spectralNormedField p k).toMetricSpace.toUniformSpace.toTopologicalSpace
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (1 : k) hrpowpos) ?_
    intro x hx
    rw [Metric.mem_ball] at hx
    change spectralNorm ℚ_[p] k (x - 1) < r ^ n
    change ‖x - 1‖ < r ^ n
    simpa [dist_eq_norm] using hx
  let H := (higherUnitGroup k n).map
    (Units.map (algebraMap 𝒪[k] k).toMonoidHom)
  change IsOpen (H : Set kˣ)
  refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
  refine Filter.mem_of_superset
    (Units.continuous_val.continuousAt.preimage_mem_nhds hball) ?_
  intro v hv
  change spectralNorm ℚ_[p] k ((v : k) - 1) < r ^ n at hv
  have hdiff1 : spectralNorm ℚ_[p] k ((v : k) - 1) < 1 := hv.trans_le hrpowle
  have hvle : spectralNorm ℚ_[p] k (v : k) ≤ 1 := by
    letI := spectralNontriviallyNormedField p k
    haveI := spectralIsUltrametricDist p k
    change ‖(v : k)‖ ≤ 1
    change ‖(v : k) - 1‖ < 1 at hdiff1
    rw [show (v : k) = ((v : k) - 1) + 1 by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hdiff1.le (by simp))
  have hvge : 1 ≤ spectralNorm ℚ_[p] k (v : k) := by
    letI := spectralNontriviallyNormedField p k
    haveI := spectralIsUltrametricDist p k
    change 1 ≤ ‖(v : k)‖
    change ‖(v : k) - 1‖ < 1 at hdiff1
    by_contra h
    have hvlt : ‖(v : k)‖ < 1 := lt_of_not_ge h
    have hone : ‖(1 : k)‖ < 1 := by
      rw [show (1 : k) = (v : k) + (-((v : k) - 1)) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
      apply max_lt hvlt
      rw [norm_neg]
      exact hdiff1
    rw [norm_one] at hone
    exact (lt_irrefl 1) hone
  have hvnorm : spectralNorm ℚ_[p] k (v : k) = 1 := le_antisymm hvle hvge
  have hinvnorm : spectralNorm ℚ_[p] k ((v⁻¹ : kˣ) : k) = 1 := by
    letI := spectralNontriviallyNormedField p k
    change ‖((v⁻¹ : kˣ) : k)‖ = 1
    change ‖(v : k)‖ = 1 at hvnorm
    rw [Units.val_inv_eq_inv_val, norm_inv, hvnorm, inv_one]
  have hvint : (v : k) ∈ 𝒪[k] := by
    exact (mem_integer_iff_spectralNorm_le_one p k _).mpr hvle
  have hinvint : ((v⁻¹ : kˣ) : k) ∈ 𝒪[k] := by
    exact (mem_integer_iff_spectralNorm_le_one p k _).mpr hinvnorm.le
  let a : 𝒪[k] := ⟨(v : k), hvint⟩
  let b : 𝒪[k] := ⟨((v⁻¹ : kˣ) : k), hinvint⟩
  let u : 𝒪[k]ˣ :=
    { val := a
      inv := b
      val_inv := by
        apply Subtype.ext
        dsimp [a, b]
        exact congrArg Units.val (mul_inv_cancel v)
      inv_val := by
        apply Subtype.ext
        dsimp [a, b]
        exact congrArg Units.val (inv_mul_cancel v) }
  have hu : u ∈ higherUnitGroup k n := by
    apply (hdeep.1 ((u : 𝒪[k]) - 1)).mpr
    change spectralNorm ℚ_[p] k ((((u : 𝒪[k]) - 1 : 𝒪[k]) : k)) ≤ r ^ n
    simpa [u, a] using hv.le
  change v ∈ H
  refine ⟨u, hu, ?_⟩
  apply Units.ext
  rfl

/-- Sufficiently deep principal units of a finite p-adic extension are field norms. -/
theorem deepUnits_subset_norm_range [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    [ValuativeExtension k L] :
    ∃ n : ℕ,
      (higherUnitGroup k n).map
          (Units.map (algebraMap 𝒪[k] k).toMonoidHom) ≤
        (fieldNormUnits (k := k) (L := L)).range := by
  obtain ⟨πL, hπL⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let m := absRamificationIdx (p := p) L + 1
  have hm : m * (p - 1) > absRamificationIdx (p := p) L := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc
      absRamificationIdx (p := p) L < absRamificationIdx (p := p) L + 1 :=
        Nat.lt_succ_self _
      _ ≤ (absRamificationIdx (p := p) L + 1) * (p - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
  let cL := spectralNorm ℚ_[p] L (πL : L) ^ m
  have hcLpos : 0 < cL := by
    dsimp [cL]
    apply pow_pos
    letI := spectralNormedField p L
    exact norm_pos_iff.mpr (by exact_mod_cast hπL.ne_zero)
  have hcLcond : cL ^ (p - 1) * (p : ℝ) < 1 := by
    exact (deepUnits_ball_numeric p L hπL m).2.mpr hm
  have hopen : IsOpen ((Algebra.trace k L) ''
      (normBallSubmodule p L cL hcLpos.le : Set L)) :=
    trace_normBall_isOpen_of_pos p cL hcLpos
  have hzero : (0 : k) ∈ (Algebra.trace k L) ''
      (normBallSubmodule p L cL hcLpos.le : Set L) := by
    refine ⟨0, ?_, map_zero _⟩
    exact (normBallSubmodule p L cL hcLpos.le).zero_mem
  have hopenSpectral := hopen
  rw [← spectral_topology_eq p k] at hopenSpectral
  have heps : ∃ ε > 0, {y : k | spectralNorm ℚ_[p] k y < ε} ⊆
      (Algebra.trace k L) '' (normBallSubmodule p L cL hcLpos.le : Set L) := by
    letI := spectralNontriviallyNormedField p k
    letI : TopologicalSpace k :=
      (spectralNormedField p k).toMetricSpace.toUniformSpace.toTopologicalSpace
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hopenSpectral.mem_nhds hzero)
    refine ⟨ε, hε, fun y hy => hεsub ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    change spectralNorm ℚ_[p] k y < ε
    exact hy
  obtain ⟨ε, hε, hεsub⟩ := heps
  obtain ⟨πk, hπk⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[k]
  let r := spectralNorm ℚ_[p] k (πk : k)
  have hrpos : 0 < r := by
    dsimp [r]
    letI := spectralNormedField p k
    exact norm_pos_iff.mpr (by exact_mod_cast hπk.ne_zero)
  have hrlt : r < 1 := by
    dsimp [r]
    apply (mem_maximalIdeal_iff_spectralNorm_lt_one p k πk).mp
    rw [hπk.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self πk
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε hrlt
  let n := n₀ + (absRamificationIdx (p := p) k + 1)
  have hrpow : r ^ n < ε := by
    rw [show n = n₀ + (absRamificationIdx (p := p) k + 1) by rfl, pow_add]
    calc
      r ^ n₀ * r ^ (absRamificationIdx (p := p) k + 1) ≤ r ^ n₀ * 1 := by
        gcongr
        exact pow_le_one₀ hrpos.le hrlt.le
      _ = r ^ n₀ := mul_one _
      _ < ε := hn₀
  have hncond : n * (p - 1) > absRamificationIdx (p := p) k := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hnle : absRamificationIdx (p := p) k + 1 ≤ n := by
      simp only [n]
      omega
    calc
      absRamificationIdx (p := p) k < absRamificationIdx (p := p) k + 1 :=
        Nat.lt_succ_self _
      _ ≤ n := hnle
      _ ≤ n * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hdeep := deepUnits_ball_numeric p k hπk n
  have hrcond : (r ^ n) ^ (p - 1) * (p : ℝ) < 1 := by
    exact hdeep.2.mpr hncond
  refine ⟨n, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  letI := spectralNontriviallyNormedField p k
  letI := spectralNontriviallyNormedField p L
  haveI := spectralIsUltrametricDist p k
  haveI := spectralIsUltrametricDist p L
  haveI := spectralNormedAlgebra p k
  haveI := spectralNormedAlgebra p L
  haveI : CompleteSpace k := spectralCompleteSpace p k
  haveI : CompleteSpace L := spectralCompleteSpace p L
  let z : k := ((u : 𝒪[k]) : k)
  have hdiff : ‖z - 1‖ ≤ r ^ n := by
    change spectralNorm ℚ_[p] k (z - 1) ≤ r ^ n
    have hmem := hdeep.1 ((u : 𝒪[k]) - 1) |>.mp hu
    change spectralNorm ℚ_[p] k ((((u : 𝒪[k]) - 1 : 𝒪[k]) : k)) ≤ r ^ n at hmem
    simpa [z] using hmem
  have hdiffcond : ‖z - 1‖ ^ (p - 1) * (p : ℝ) < 1 :=
    cond_strict_mono p (norm_nonneg _) hdiff hrcond
  have hlogle : ‖kLog z‖ ≤ ‖z - 1‖ := norm_kLog_le p hdiffcond.le
  have hlogmem : kLog z ∈ (Algebra.trace k L) ''
      (normBallSubmodule p L cL hcLpos.le : Set L) := by
    apply hεsub
    exact lt_of_le_of_lt (hlogle.trans hdiff) hrpow
  obtain ⟨x, hx, htrace⟩ := hlogmem
  have hxle : ‖x‖ ≤ cL := hx
  have hxcond : ‖x‖ ^ (p - 1) * (p : ℝ) < 1 :=
    cond_strict_mono p (norm_nonneg _) hxle hcLcond
  have hlogcond : ‖kLog z‖ ^ (p - 1) * (p : ℝ) < 1 :=
    cond_strict_mono p (norm_nonneg _) hlogle hdiffcond
  have htracecond : ‖(Algebra.trace k L) x‖ ^ (p - 1) * (p : ℝ) < 1 := by
    rw [htrace]
    exact hlogcond
  have hnorm : Algebra.norm k (kExp x) = z := by
    calc
      Algebra.norm k (kExp x) = kExp ((Algebra.trace k L) x) :=
        norm_exp_eq_exp_trace p x hxcond htracecond
      _ = kExp (kLog z) := by rw [htrace]
      _ = z := kExp_kLog p hdiffcond
  have hexp0 : kExp x ≠ 0 := by
    intro hx0
    have hz0 : z = 0 := by
      rw [hx0, Algebra.norm_zero] at hnorm
      exact hnorm.symm
    have hz_ne : z ≠ 0 := by
      dsimp [z]
      exact_mod_cast Units.ne_zero u
    exact hz_ne hz0
  refine ⟨Units.mk0 (kExp x) hexp0, ?_⟩
  apply Units.ext
  change Algebra.norm k (kExp x) = ((u : 𝒪[k]) : k)
  exact hnorm

/-- The range of the field norm of a finite p-adic extension is an open subgroup. -/
theorem fieldNorm_range_isOpen (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional ℚ_[p] L]
    [ValuativeExtension ℚ_[p] k] [ValuativeExtension ℚ_[p] L]
    [ValuativeExtension k L] :
    IsOpen ((fieldNormUnits (k := k) (L := L)).range : Set kˣ) := by
  obtain ⟨n, hn⟩ := deepUnits_subset_norm_range (k := k) (L := L) p
  exact Subgroup.isOpen_mono hn (mappedHigherUnitGroup_isOpen_padic (k := k) p n)

end DeepUnitNorms

end LocalFieldBasics
