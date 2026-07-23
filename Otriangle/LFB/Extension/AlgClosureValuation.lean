import Otriangle.LFB.Extension.SpectralExtension
import Otriangle.LFB.LocalField.Units
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Frobenius

/-!
# 代数閉包の付値環 Avs の環論

絶対 Galois 群が作用する舞台 `Avs` の定義、整数環からの代数構造、極大イデアルと
剰余に関する環論をまとめる。作用そのものは
`GaloisAction/DecompositionGroup` 以下で扱う。
-/

namespace LocalFieldBasics

open ValuativeRel IsLocalRing

noncomputable section

variable (p : ℕ) [Fact p.Prime]
variable (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-! ## Avs の定義と membership -/

/-- **Avs**: 代数閉包 `AlgebraicClosure k` 上の spectral 付値環。 -/
def algClosureValuationSubring : ValuationSubring (AlgebraicClosure k) :=
  ((spectralValued p (AlgebraicClosure k)).v).valuationSubring

/-- `Avs` は spectral norm の単位閉球である。 -/
theorem mem_algClosureValuationSubring_iff (x : AlgebraicClosure k) :
    x ∈ algClosureValuationSubring p k ↔ spectralNorm ℚ_[p] (AlgebraicClosure k) x ≤ 1 := by
  unfold algClosureValuationSubring
  rw [Valuation.mem_valuationSubring_iff,
    show (spectralValued p (AlgebraicClosure k)).v x
      = ⟨spectralNorm ℚ_[p] (AlgebraicClosure k) x, spectralNorm_nonneg x⟩ from
      spectralValued_v_eq p (AlgebraicClosure k) x]
  exact ⟨fun h => h, fun h => h⟩

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- `Avs` を `k` に引き戻すと `k` の正準付値環に一致する。 -/
theorem algClosureValuationSubring_comap_eq :
    (algClosureValuationSubring p k).comap (algebraMap k (AlgebraicClosure k))
      = (valuation k).valuationSubring := by
  ext x
  rw [ValuationSubring.mem_comap, mem_algClosureValuationSubring_iff,
    ← spectralNorm.eq_of_tower (K := ℚ_[p]) (L := AlgebraicClosure k) x,
    Valuation.mem_valuationSubring_iff, valuation_le_one_iff_spectralNorm_le_one p k]

/-! ## `𝒪[k]` との代数構造と LiesOver -/

/-- `𝒪[k] → Avs` の環準同型。 -/
def integerToAvs : ↥𝒪[k] →+* ↥(algClosureValuationSubring p k) where
  toFun r := ⟨algebraMap k (AlgebraicClosure k) r.1, by
    rw [mem_algClosureValuationSubring_iff,
      ← spectralNorm.eq_of_tower (K := ℚ_[p]) (L := AlgebraicClosure k) r.1]
    exact (mem_integer_iff_spectralNorm_le_one p k r.1).mp r.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' r s := Subtype.ext (map_mul _ r.1 s.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' r s := Subtype.ext (map_add _ r.1 s.1)

/-- `integerToAvs` が定める `𝒪[k]` から `Avs` への代数構造。 -/
instance algebraIntegerAvs : Algebra ↥𝒪[k] ↥(algClosureValuationSubring p k) :=
  (integerToAvs p k).toAlgebra

/-- `𝒪[k]` から `Avs` への algebra map は、coercion 後に `k` の algebra map と一致する。 -/
@[simp]
theorem coe_algebraMap_integerToAvs (r : ↥𝒪[k]) :
    ((algebraMap ↥𝒪[k] ↥(algClosureValuationSubring p k) r : ↥(algClosureValuationSubring p k))
        : AlgebraicClosure k)
      = algebraMap k (AlgebraicClosure k) r.1 :=
  rfl

variable {k}

/-- Every element of the algebraic-closure valuation ring is integral over the base integer
ring. -/
theorem isIntegral_integer_of_mem_algClosureValuationSubring
    (x : ↥(algClosureValuationSubring p k)) : IsIntegral 𝒪[k] x := by
  let P : Polynomial ℚ_[p] := minpoly ℚ_[p] (x : AlgebraicClosure k)
  have hxalg : IsAlgebraic ℚ_[p] (x : AlgebraicClosure k) :=
    Algebra.IsAlgebraic.isAlgebraic _
  have hPmonic : P.Monic := minpoly.monic hxalg.isIntegral
  have hxnorm : spectralNorm ℚ_[p] (AlgebraicClosure k)
      (x : AlgebraicClosure k) ≤ 1 :=
    (mem_algClosureValuationSubring_iff p k (x : AlgebraicClosure k)).mp x.property
  have hPcoeff : ∀ n : ℕ, ‖P.coeff n‖ ≤ 1 := by
    apply (spectralValue_le_one_iff hPmonic).mp
    simpa only [P, spectralNorm] using hxnorm
  let Pk : Polynomial k := P.map (algebraMap ℚ_[p] k)
  have hPk_lifts : Pk ∈ Polynomial.lifts (algebraMap 𝒪[k] k) := by
    apply (Polynomial.lifts_iff_coeffs_subset_range Pk).mpr
    intro c hc
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [Polynomial.coeff_map]
    let cO : 𝒪[k] := ⟨algebraMap ℚ_[p] k (P.coeff n), by
      apply (mem_integer_iff_spectralNorm_le_one p k _).mpr
      calc
        spectralNorm ℚ_[p] k (algebraMap ℚ_[p] k (P.coeff n)) =
            spectralNorm ℚ_[p] ℚ_[p] (P.coeff n) :=
          (spectralNorm.eq_of_tower (K := ℚ_[p]) (L := k) (P.coeff n)).symm
        _ = ‖P.coeff n‖ := by
          simpa using spectralNorm_extends
            (K := ℚ_[p]) (L := ℚ_[p]) (P.coeff n)
        _ ≤ 1 := hPcoeff n⟩
    exact ⟨cO, rfl⟩
  obtain ⟨q, hq⟩ :=
    (Polynomial.mem_lifts (f := algebraMap 𝒪[k] k) Pk).mp hPk_lifts
  have hPkmonic : Pk.Monic := hPmonic.map (algebraMap ℚ_[p] k)
  have hqmonic : q.Monic := by
    apply Polynomial.monic_of_injective
      (show Function.Injective (algebraMap 𝒪[k] k) from fun _ _ h => Subtype.ext h)
    rw [hq]
    exact hPkmonic
  let fOkL : 𝒪[k] →+* AlgebraicClosure k :=
    (algebraMap k (AlgebraicClosure k)).comp (algebraMap 𝒪[k] k)
  have hroot : Polynomial.eval₂ fOkL (x : AlgebraicClosure k) q = 0 := by
    rw [show fOkL = (algebraMap k (AlgebraicClosure k)).comp
        (algebraMap 𝒪[k] k) by rfl]
    rw [← Polynomial.eval₂_map, hq]
    change Polynomial.eval₂ (algebraMap k (AlgebraicClosure k))
      (x : AlgebraicClosure k) (P.map (algebraMap ℚ_[p] k)) = 0
    rw [Polynomial.eval₂_map]
    rw [← IsScalarTower.algebraMap_eq ℚ_[p] k (AlgebraicClosure k)]
    simpa only [P, Polynomial.aeval_def] using
      (minpoly.aeval ℚ_[p] (x : AlgebraicClosure k))
  refine ⟨q, hqmonic, ?_⟩
  apply Subtype.ext
  change ((algClosureValuationSubring p k).subtype
      (Polynomial.eval₂ (algebraMap 𝒪[k] ↥(algClosureValuationSubring p k)) x q)) = 0
  rw [Polynomial.hom_eval₂]
  rw [show (algClosureValuationSubring p k).subtype.comp
      (algebraMap 𝒪[k] ↥(algClosureValuationSubring p k)) = fOkL by
    ext r
    exact coe_algebraMap_integerToAvs p k r]
  exact hroot

/-- The algebraic-closure valuation ring is integral over the base integer ring, packaged as an
explicit theorem value rather than a global instance. -/
theorem algClosureValuationSubring_isIntegral :
    Algebra.IsIntegral 𝒪[k] ↥(algClosureValuationSubring p k) :=
  ⟨fun x ↦ isIntegral_integer_of_mem_algClosureValuationSubring p x⟩

end Canonical

/-- `𝔪_Avs` は spectral norm の開単位球である。 -/
theorem mem_maximalIdeal_algClosure_iff (a : ↥(algClosureValuationSubring p k)) :
    a ∈ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k) ↔
      spectralNorm ℚ_[p] (AlgebraicClosure k) (a : AlgebraicClosure k) < 1 := by
  rw [show a ∈ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k) ↔
      (spectralValued p (AlgebraicClosure k)).v (a : AlgebraicClosure k) < 1 from
    Valuation.mem_maximalIdeal_iff (v := (spectralValued p (AlgebraicClosure k)).v),
    spectralValued_v_eq p (AlgebraicClosure k) (a : AlgebraicClosure k)]
  exact ⟨fun h => h, fun h => h⟩

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- `𝔪_Avs` の `𝒪[k]` への引き戻しは `𝓂[k]` である。 -/
theorem maximalIdeal_under_eq :
    (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)).under ↥𝒪[k] = 𝓂[k] := by
  ext r
  rw [Ideal.mem_comap, mem_maximalIdeal_algClosure_iff p k, coe_algebraMap_integerToAvs p k r,
    ← spectralNorm.eq_of_tower (K := ℚ_[p]) (L := AlgebraicClosure k) r.1]
  exact (mem_maximalIdeal_iff_spectralNorm_lt_one p k r).symm

/-- `𝒪[k] ⧸ (𝔪_Avs).under 𝒪[k]` の位数は `𝓀[k]` の位数に等しい。 -/
theorem card_quot_under_eq :
    Nat.card (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k])
      = Nat.card 𝓀[k] :=
  Nat.card_congr ((Ideal.quotEquivOfEq (maximalIdeal_under_eq p k)).toEquiv :
    (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)).under ↥𝒪[k]) ≃ 𝓀[k])

end Canonical

/-! ## 冪根と剰余の補題 -/

/-- 1 の正の冪根は `Avs` に属する。 -/
theorem mem_avs_of_pow_eq_one {ζ : AlgebraicClosure k} {m : ℕ} (hm : 0 < m)
    (hζ : ζ ^ m = 1) : ζ ∈ algClosureValuationSubring p k := by
  rw [mem_algClosureValuationSubring_iff]
  have h : spectralNorm ℚ_[p] (AlgebraicClosure k) (ζ ^ m)
      = spectralNorm ℚ_[p] (AlgebraicClosure k) ζ ^ m :=
    isPowMul_spectralNorm ζ hm
  rw [hζ, spectralNorm_one] at h
  exact (pow_le_one_iff_of_nonneg (spectralNorm_nonneg ζ) hm.ne').mp (le_of_eq h.symm)

section Canonical

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension ℚ_[p] k]

/-- `m` が `♯𝓀[k]` と互いに素なら `(m : Avs)` は極大イデアルに属さない。 -/
theorem natCast_notMem_maximalIdeal {m : ℕ} (hm : m.Coprime (Nat.card 𝓀[k])) :
    (m : ↥(algClosureValuationSubring p k))
      ∉ IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k) := by
  intro hmem
  have h0 : ((m : ℕ) : ↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) m]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  cases nonempty_fintype 𝓀[k]
  have e : (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k]) ≃+* 𝓀[k] :=
    Ideal.quotEquivOfEq (maximalIdeal_under_eq p k)
  have hq0 : ((Nat.card 𝓀[k] : ℕ) : ↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) = 0 := by
    have hcard0 : ((Nat.card 𝓀[k] : ℕ) : 𝓀[k]) = 0 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.cast_card_eq_zero 𝓀[k]
    have h := congrArg ((algebraMap (↥𝒪[k] ⧸ (IsLocalRing.maximalIdeal
        ↥(algClosureValuationSubring p k)).under ↥𝒪[k])
      (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))).comp
      e.symm.toRingHom) hcard0
    rwa [map_natCast, map_zero] at h
  haveI : CharP (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))
      (ringChar (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k))) :=
    ringChar.charP _
  have hdm := (CharP.cast_eq_zero_iff _ (ringChar _) m).mp h0
  have hdq := (CharP.cast_eq_zero_iff _ (ringChar _) (Nat.card 𝓀[k])).mp hq0
  have hc1 : ringChar (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) = 1 :=
    Nat.dvd_one.mp (hm ▸ Nat.dvd_gcd hdm hdq)
  haveI : Nontrivial (↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) :=
    inferInstanceAs (Nontrivial
      (IsLocalRing.ResidueField ↥(algClosureValuationSubring p k)))
  have hone : (1 : ↥(algClosureValuationSubring p k) ⧸
      IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) = 0 := by
    have h := (CharP.cast_eq_zero_iff (↥(algClosureValuationSubring p k) ⧸
        IsLocalRing.maximalIdeal ↥(algClosureValuationSubring p k)) (ringChar _) 1).mpr
      (dvd_of_eq hc1)
    rwa [Nat.cast_one] at h
  exact one_ne_zero hone

end Canonical

end

end LocalFieldBasics
