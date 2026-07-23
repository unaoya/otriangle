import Otriangle.LCFT
import Otriangle.LFB.Extension.PadicIntExtension
import Mathlib.NumberTheory.Padics.WithVal

/-!
# The canonical `ℚ_[p]`-structure of a pointed mixed-characteristic local field

Every `K : PointedMixedCharLocalField` with residue characteristic `p` receives a canonical
continuous embedding `ℚ_[p] →+* K`, obtained by extending `ℚ → K` along the completion
`ℚ → ℚ_[p]`.  This file derives the instances `Algebra ℚ_[p] K`, `FiniteDimensional ℚ_[p] K`
and `ValuativeExtension ℚ_[p] K` demanded by the vendored `LocalFieldBasics` local class field
theory, together with uniqueness of the embedding and the induced scalar towers.
-/

noncomputable section

open ValuativeRel WithZero

namespace Anabelian
namespace LCFT

open OTriangle

universe u

variable (K : PointedMixedCharLocalField.{u})

/-! ### The valuation of rational numbers in `K`

The residue characteristic `p` of `K` is topologically nilpotent in `K`, while integers prime
to `p` are valuation units.  Multiplicativity then computes the canonical valuation of every
rational number in `K` from its `p`-adic valuation.
-/

/-- The residue characteristic has valuation less than one: it vanishes in the residue field,
hence lies in the maximal ideal of the valuation ring. -/
theorem valuation_residueChar_lt_one : valuation K (K.residueChar : K) < 1 := by
  have hnu : ¬IsUnit ((K.residueChar : 𝒪[K])) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, not_not, map_natCast]
    exact CharP.cast_eq_zero 𝓀[K] K.residueChar
  simpa using Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hnu

/-- The residue characteristic has nonzero valuation in `K`, since `K` has characteristic
zero. -/
theorem valuation_residueChar_ne_zero : valuation K (K.residueChar : K) ≠ 0 := by
  rw [Valuation.ne_zero_iff]
  exact_mod_cast K.residueCharPrime.out.ne_zero

/-- Integers prime to the residue characteristic are valuation units of `K`: their residues
are nonzero, so they are units of the local ring `𝒪[K]`. -/
private theorem valuation_intCast_eq_one {m : ℤ} (hm : ¬(K.residueChar : ℤ) ∣ m) :
    valuation K (m : K) = 1 := by
  have hunit : IsUnit ((m : 𝒪[K])) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_intCast]
    exact fun h => hm ((CharP.intCast_eq_zero_iff 𝓀[K] K.residueChar m).mp h)
  simpa using (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp hunit

/-- The canonical valuation of a nonzero integer in `K` is the valuation of the residue
characteristic raised to its `p`-adic valuation. -/
private theorem valuation_intCast_eq_pow {m : ℤ} (hm : m ≠ 0) :
    valuation K (m : K) =
      valuation K (K.residueChar : K) ^ padicValInt K.residueChar m := by
  have hp := K.residueCharPrime.out
  have hfin : FiniteMultiplicity ((K.residueChar : ℤ)) m :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hm⟩
  obtain ⟨c, hc, hcdvd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  rw [padicValInt.of_ne_one_ne_zero hp.ne_one hm]
  conv_lhs => rw [hc]
  push_cast
  rw [map_mul, map_pow, valuation_intCast_eq_one K hcdvd, mul_one]

/-- The canonical valuation of a nonzero rational number in `K` is the valuation of the residue
characteristic raised to its `p`-adic valuation. -/
theorem valuation_ratCast_eq_zpow {x : ℚ} (hx : x ≠ 0) :
    valuation K (x : K) =
      valuation K (K.residueChar : K) ^ (padicValRat K.residueChar x) := by
  have hden : ((x.den : ℤ)) ≠ 0 := by exact_mod_cast x.den_nz
  rw [Rat.cast_def, map_div₀, valuation_intCast_eq_pow K (Rat.num_ne_zero.mpr hx),
    show ((x.den : K)) = (((x.den : ℤ) : K)) by push_cast; ring,
    valuation_intCast_eq_pow K hden, padicValRat_def, zpow_sub₀ (valuation_residueChar_ne_zero K),
    zpow_natCast, zpow_natCast, padicValInt.of_nat]

/-- Monotone form of `valuation_ratCast_eq_zpow`. -/
private theorem valuation_ratCast_le {x : ℚ} {n : ℤ} (hx : x ≠ 0)
    (h : n ≤ padicValRat K.residueChar x) :
    valuation K (x : K) ≤ valuation K (K.residueChar : K) ^ n := by
  rw [valuation_ratCast_eq_zpow K hx]
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (valuation_residueChar_ne_zero K))
    (valuation_residueChar_lt_one K).le h

/-- In a nonarchimedean local field, the powers of any element of valuation strictly between
`0` and `1` are cofinal among the nonzero values. -/
private theorem exists_pow_lt {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {a : ValueGroupWithZero F} (ha1 : a < 1)
    (γ : (ValueGroupWithZero F)ˣ) : ∃ n : ℕ, a ^ n < γ := by
  obtain ⟨⟨f, hf⟩⟩ := IsRankLeOne.nonempty (R := F)
  have hf1 : f a < 1 := by simpa using hf ha1
  have hfγ : f ↑γ ≠ 0 := fun h => γ.ne_zero (hf.injective (by rw [h, map_zero]))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (f ↑γ : ℝ) by exact_mod_cast pos_iff_ne_zero.mpr hfγ)
    (show ((f a : NNReal) : ℝ) < 1 by exact_mod_cast hf1)
  refine ⟨n, hf.lt_iff_lt.mp ?_⟩
  rw [map_pow]
  exact_mod_cast hn

/-- The valuation ring of `K` is closed. -/
private theorem isClosed_setOf_valuation_le_one :
    IsClosed {y : K | valuation K y ≤ 1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hy
  have hy0 : valuation K y ≠ 0 := (zero_lt_one.trans hy).ne'
  rw [IsValuativeTopology.mem_nhds_iff']
  refine ⟨Units.mk0 _ hy0, fun z hz => ?_⟩
  rw [Set.mem_setOf_eq] at hz
  rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
  rwa [Valuation.map_eq_of_sub_lt _ hz]

/-! ### Construction of the canonical embedding `ℚ_[p] →+* K` -/

/-- The value of the `p`-adic valuation on a nonzero rational. -/
private theorem padicValuation_apply {p : ℕ} [Fact p.Prime] {r : ℚ} (hr : r ≠ 0) :
    Rat.padicValuation p r = exp (-padicValRat p r) := by
  simp [Rat.padicValuation, hr]

/-- The rational-cast homomorphism from `ℚ` with its `p`-adic valuation topology to `K` is
uniformly continuous for the canonical uniformity of `K`. -/
private theorem uniformContinuous_ratCastHom :
    letI := IsTopologicalAddGroup.rightUniformSpace K
    UniformContinuous ((Rat.castHom K).comp
      (WithVal.equiv (Rat.padicValuation K.residueChar)).toRingHom) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  apply uniformContinuous_of_continuousAt_zero
    ((Rat.castHom K).comp (WithVal.equiv (Rat.padicValuation K.residueChar)).toRingHom)
  rw [ContinuousAt, map_zero,
    (IsValuativeTopology.hasBasis_nhds_zero (K : Type u)).tendsto_right_iff]
  rintro γ -
  obtain ⟨n, hn⟩ := exists_pow_lt (valuation_residueChar_lt_one K) γ
  rw [(Valued.hasBasis_nhds_zero
    (WithVal (Rat.padicValuation K.residueChar)) ℤᵐ⁰).eventually_iff]
  refine ⟨Units.mk0
    (Valued.v.restrict ((K.residueChar : WithVal (Rat.padicValuation K.residueChar)) ^ n))
    (by simp [Valuation.restrict_def, K.residueCharPrime.out.ne_zero]), trivial, ?_⟩
  intro x hx
  rw [Set.mem_setOf_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  have hvn : Valued.v ((K.residueChar : WithVal (Rat.padicValuation K.residueChar)) ^ n) =
      exp (-(n : ℤ)) := by
    simp only [← WithVal.val_apply_equiv, map_pow, map_natCast, Rat.padicValuation_self,
      Int.reduceNeg, exp_neg, inv_pow, ← exp_nsmul, nsmul_eq_mul, mul_one]
  rw [hvn] at hx
  set r : ℚ := WithVal.equiv (Rat.padicValuation K.residueChar) x with hr
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
    Function.comp_apply, Rat.coe_castHom, Set.mem_setOf_eq, ← hr]
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp only [hr0, Rat.cast_zero, map_zero]
    exact zero_lt_iff.mpr γ.ne_zero
  · change Rat.padicValuation K.residueChar r < exp (-(n : ℤ)) at hx
    rw [padicValuation_apply hr0, exp_lt_exp, neg_lt_neg_iff] at hx
    calc valuation K (r : K)
        ≤ valuation K (K.residueChar : K) ^ (n : ℤ) := valuation_ratCast_le K hr0 hx.le
      _ = valuation K (K.residueChar : K) ^ n := zpow_natCast _ n
      _ < γ := hn

variable (K : PointedMixedCharLocalField.{u})

/-- The canonical embedding of the `p`-adic numbers into a pointed mixed-characteristic local
field of residue characteristic `p`, obtained by extending the rational-cast homomorphism along
the completion `ℚ → ℚ_[p]`. -/
noncomputable def padicRingHom : ℚ_[K.residueChar] →+* K :=
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  IsDenseInducing.extendRingHom Padic.isUniformInducing_cast_withVal
    Padic.isDenseInducing_cast_withVal.dense (uniformContinuous_ratCastHom K)

/-- The canonical embedding `ℚ_[p] →+* K` is continuous. -/
theorem padicRingHom_continuous : Continuous (padicRingHom K) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  exact (uniformContinuous_uniformly_extend Padic.isUniformInducing_cast_withVal
    Padic.isDenseInducing_cast_withVal.dense (uniformContinuous_ratCastHom K)).continuous

/-- The canonical embedding restricts to the rational-cast homomorphism on `ℚ`. -/
theorem padicRingHom_ratCast (x : ℚ) : padicRingHom K (x : ℚ_[K.residueChar]) = (x : K) :=
  map_ratCast (padicRingHom K) x

/-- Two continuous ring homomorphisms out of `ℚ_[p]` into a Hausdorff topological division ring
agree: both fix the dense subfield `ℚ`. -/
private theorem continuous_ringHom_ext {p : ℕ} [Fact p.Prime] {F : Type*} [DivisionRing F]
    [TopologicalSpace F] [T2Space F] {f g : ℚ_[p] →+* F}
    (hf : Continuous f) (hg : Continuous g) : f = g := by
  have h : Set.EqOn ⇑f ⇑g (Set.range ((↑) : ℚ → ℚ_[p])) := by
    rintro _ ⟨r, rfl⟩
    rw [map_ratCast, map_ratCast]
  have hfg : ⇑f = ⇑g := hf.ext_on (Padic.denseRange_ratCast p) hg h
  exact RingHom.ext fun x => congrFun hfg x

/-- The canonical embedding is the unique continuous ring homomorphism `ℚ_[p] →+* K`. -/
theorem padicRingHom_unique (f : ℚ_[K.residueChar] →+* K) (hf : Continuous f) :
    f = padicRingHom K :=
  continuous_ringHom_ext hf (padicRingHom_continuous K)

/-- The canonical `ℚ_[p]`-algebra structure of `K`.  This is deliberately not an instance:
consumers install it with `letI` where needed. -/
@[implicit_reducible]
noncomputable def padicAlgebra : Algebra ℚ_[K.residueChar] K :=
  (padicRingHom K).toAlgebra

/-! ### Compatibility with the valuations -/

/-- The canonical embedding maps the closed unit ball of `ℚ_[p]` into the valuation ring:
rational points are dense in the (clopen) unit ball, and the valuation ring of `K` is closed. -/
private theorem valuation_padicRingHom_le_one {x : ℚ_[K.residueChar]} (hx : ‖x‖ ≤ 1) :
    valuation K (padicRingHom K x) ≤ 1 := by
  have hp := K.residueCharPrime.out
  have hp1 : (1 : ℝ) < K.residueChar := by exact_mod_cast hp.one_lt
  have hxU : x ∈ Metric.ball (0 : ℚ_[K.residueChar]) K.residueChar := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hx hp1
  have hclosure : x ∈ closure (Metric.ball (0 : ℚ_[K.residueChar]) K.residueChar ∩
      Set.range ((↑) : ℚ → ℚ_[K.residueChar])) :=
    (Padic.denseRange_ratCast K.residueChar).open_subset_closure_inter Metric.isOpen_ball hxU
  have hmaps : Set.MapsTo (padicRingHom K)
      (Metric.ball (0 : ℚ_[K.residueChar]) K.residueChar ∩
        Set.range ((↑) : ℚ → ℚ_[K.residueChar]))
      {y : K | valuation K y ≤ 1} := by
    rintro _ ⟨hball, r, rfl⟩
    rw [Set.mem_setOf_eq, padicRingHom_ratCast]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hnorm : ‖((r : ℚ) : ℚ_[K.residueChar])‖ ≤ 1 := by
        have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((r : ℚ) : ℚ_[K.residueChar]) 0).mpr
          (by simpa using mem_ball_zero_iff.mp hball)
        simpa using this
      have hval : (0 : ℤ) ≤ padicValRat K.residueChar r := by
        rw [Padic.eq_padicNorm] at hnorm
        have hnorm' : padicNorm K.residueChar r ≤ 1 := by exact_mod_cast hnorm
        rw [padicNorm.eq_zpow_of_nonzero hr] at hnorm'
        have hq1 : (1 : ℚ) < K.residueChar := by exact_mod_cast hp.one_lt
        have := (zpow_right_strictMono₀ hq1).le_iff_le.mp
          (hnorm'.trans_eq (zpow_zero _).symm)
        simpa using this
      simpa using valuation_ratCast_le K hr hval
  have := map_mem_closure (padicRingHom_continuous K) hclosure hmaps
  rwa [(isClosed_setOf_valuation_le_one K).closure_eq] at this

/-- Strict form of `valuation_padicRingHom_le_one`, obtained by dividing by `p`. -/
private theorem valuation_padicRingHom_lt_one {x : ℚ_[K.residueChar]} (hx : ‖x‖ < 1) :
    valuation K (padicRingHom K x) < 1 := by
  have hp := K.residueCharPrime.out
  have hple : ‖x‖ ≤ ((K.residueChar : ℝ))⁻¹ := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).mpr (by simpa using hx)
    simpa using this
  have hdiv : ‖x / (K.residueChar : ℚ_[K.residueChar])‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p,
      div_le_one (inv_pos.mpr (by exact_mod_cast hp.pos : (0 : ℝ) < K.residueChar))]
    exact hple
  have h1 : valuation K (padicRingHom K (x / (K.residueChar : ℚ_[K.residueChar]))) ≤ 1 :=
    valuation_padicRingHom_le_one K hdiv
  have hsplit : padicRingHom K x =
      padicRingHom K (x / (K.residueChar : ℚ_[K.residueChar])) * (K.residueChar : K) := by
    rw [← map_natCast (padicRingHom K), ← map_mul, div_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hsplit, map_mul]
  exact lt_of_le_of_lt ((mul_le_mul' h1 le_rfl).trans_eq (one_mul _))
    (valuation_residueChar_lt_one K)

/-- The canonical embedding identifies the closed unit balls of `ℚ_[p]` and `K`. -/
private theorem valuation_padicRingHom_le_one_iff {x : ℚ_[K.residueChar]} :
    valuation K (padicRingHom K x) ≤ 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => ?_, valuation_padicRingHom_le_one K⟩
  by_contra hx
  rw [not_le] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hx
    exact absurd hx (by norm_num)
  have hinv : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have h2 := valuation_padicRingHom_lt_one K hinv
  rw [map_inv₀, map_inv₀] at h2
  have hne : valuation K (padicRingHom K x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact fun h0 => hx0 ((map_eq_zero_iff _ (padicRingHom K).injective).mp h0)
  exact absurd h (not_le.mpr ((inv_lt_one₀ (zero_lt_iff.mpr hne)).mp h2))

/-- The canonical embedding transports the norm comparison of `ℚ_[p]` to the canonical
valuation of `K`. -/
private theorem valuation_padicRingHom_le_iff (a b : ℚ_[K.residueChar]) :
    valuation K (padicRingHom K a) ≤ valuation K (padicRingHom K b) ↔ ‖a‖ ≤ ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [map_zero, map_zero, norm_zero, le_zero_iff, norm_le_zero_iff,
      Valuation.zero_iff, map_eq_zero_iff _ (padicRingHom K).injective]
  · have hfb : valuation K (padicRingHom K b) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h0 => hb ((map_eq_zero_iff _ (padicRingHom K).injective).mp h0)
    have hnb : (0 : ℝ) < ‖b‖ := norm_pos_iff.mpr hb
    rw [← div_le_one₀ (zero_lt_iff.mpr hfb), ← map_div₀ (valuation K), ← map_div₀ (padicRingHom K),
      valuation_padicRingHom_le_one_iff, norm_div, div_le_one hnb]

/-- The canonical `ℚ_[p]`-algebra structure of `K` is a valuative extension. -/
theorem padicValuativeExtension :
    letI := padicAlgebra K
    ValuativeExtension ℚ_[K.residueChar] K := by
  letI := padicAlgebra K
  refine ⟨fun a b => ?_⟩
  rw [Valuation.Compatible.vle_iff_le (v := valuation (K : Type u)),
    Valuation.Compatible.vle_iff_le (v := Padic.mulValuation),
    LocalFieldBasics.mulValuation_le_mulValuation_iff]
  exact valuation_padicRingHom_le_iff K a b

/-- `K` is finite-dimensional over its canonical `ℚ_[p]`-structure, by Riesz's theorem for
locally compact vector spaces. -/
theorem padicFiniteDimensional :
    letI := padicAlgebra K
    FiniteDimensional ℚ_[K.residueChar] K := by
  letI := padicAlgebra K
  haveI : ContinuousSMul ℚ_[K.residueChar] K :=
    continuousSMul_of_algebraMap _ _ (padicRingHom_continuous K)
  exact FiniteDimensional.of_locallyCompactSpace ℚ_[K.residueChar]

/-! ### Towers along finite extensions -/

variable {K}
variable {L : PointedMixedCharLocalField.{u}}

/-- A finite extension of pointed mixed-characteristic local fields preserves the residue
characteristic: the induced residue-field extension transports `CharP`. -/
theorem FiniteExtension.residueChar_eq (E : FiniteExtension K L) :
    K.residueChar = L.residueChar := by
  letI := E.algebra
  haveI := E.valuativeExtension
  haveI : CharP 𝓀[L] K.residueChar :=
    charP_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective K.residueChar
  exact CharP.eq 𝓀[L] this L.residueFieldCharP

/-- The algebra map of a finite extension of pointed mixed-characteristic local fields is
continuous: it is monotone for the valuations, whose values are cofinal by rank one. -/
theorem FiniteExtension.algebraMap_continuous (E : FiniteExtension K L) :
    letI := E.algebra
    Continuous (algebraMap K L) := by
  letI := E.algebra
  haveI := E.valuativeExtension
  refine continuous_of_continuousAt_zero (algebraMap (K : Type u) L) ?_
  rw [ContinuousAt, map_zero,
    (IsValuativeTopology.hasBasis_nhds_zero (L : Type u)).tendsto_right_iff]
  rintro γ -
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation (K : Type u))
  have hϖL1 : valuation L (algebraMap (K : Type u) L ϖ) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff (valuation (K : Type u)) (valuation L) ϖ).mpr hϖ1
  obtain ⟨n, hn⟩ := exists_pow_lt hϖL1 γ
  rw [(IsValuativeTopology.hasBasis_nhds_zero (K : Type u)).eventually_iff]
  have hpn0 : valuation K (ϖ ^ n) ≠ 0 :=
    (valuation (K : Type u)).ne_zero_iff.mpr (pow_ne_zero n hϖ0)
  refine ⟨Units.mk0 _ hpn0, trivial, fun x hx => ?_⟩
  rw [Set.mem_setOf_eq, Units.val_mk0] at hx
  rw [Set.mem_setOf_eq]
  have hlt := (Valuation.HasExtension.val_map_lt_iff
    (valuation (K : Type u)) (valuation L) x (ϖ ^ n)).mpr hx
  rw [map_pow, map_pow] at hlt
  exact hlt.trans hn

/-- Transport of the `p`-adic numbers along an equality of primes. -/
def padicCongr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) : ℚ_[p] →+* ℚ_[q] := by
  subst h
  exact RingHom.id _

/-- `padicCongr` is continuous. -/
theorem padicCongr_continuous {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) :
    Continuous (padicCongr h) := by
  subst h
  exact continuous_id

/-- The canonical embeddings commute with the algebra map of a finite extension, up to the
identification of the residue characteristics. -/
theorem padicRingHom_comp_algebraMap (E : FiniteExtension K L) :
    letI := E.algebra
    (algebraMap (K : Type u) L).comp (padicRingHom K) =
      (padicRingHom L).comp (padicCongr E.residueChar_eq) := by
  letI := E.algebra
  refine continuous_ringHom_ext ?_ ?_
  · exact E.algebraMap_continuous.comp (padicRingHom_continuous K)
  · exact (padicRingHom_continuous L).comp (padicCongr_continuous _)

/-- The canonical `ℚ_[p]`-structures of a finite extension form a scalar tower. -/
theorem padicIsScalarTower (E : FiniteExtension K L) :
    letI := E.algebra
    letI := padicAlgebra K
    letI : Algebra ℚ_[K.residueChar] L :=
      ((padicRingHom L).comp (padicCongr E.residueChar_eq)).toAlgebra
    IsScalarTower ℚ_[K.residueChar] K L := by
  letI := E.algebra
  letI := padicAlgebra K
  letI : Algebra ℚ_[K.residueChar] L :=
    ((padicRingHom L).comp (padicCongr E.residueChar_eq)).toAlgebra
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
  exact (padicRingHom_comp_algebraMap E).symm

end LCFT
end Anabelian
