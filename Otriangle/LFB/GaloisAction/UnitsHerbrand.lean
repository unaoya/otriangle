import Otriangle.LFB.GaloisAction.GaloisDeepUnits
import Otriangle.LFB.Extension.ValuativeExtensionTopology
import Otriangle.LFB.Tate.Herbrand
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Higher units in the ramified Herbrand argument

This module develops the arithmetic input for the mixed-characteristic unit branch of the
Herbrand-quotient argument.  It compares sufficiently deep higher units with powers of the
maximal ideal and constructs the finite higher-unit quotient sequence.

## 宇宙

`Rep R G` は係数環と群を別々の宇宙に置けるので、深部単数の表現・短完全列と正規基底の整格子
（`NormalBasisIntegralLatticeData` とその構成まで）は任意宇宙の基礎体で成り立つ。一方
`tateCohomology`/`Rep.herbrandQuotient` は係数環・群・台加群を同一宇宙に強制するため、
`ℤ` 係数の Tate 有限性・Herbrand 商・`Ĥ²` の言明は `Type 0` に留まる。
-/

open scoped NNReal Nat
open ValuativeRel CategoryTheory
open CategoryTheory.Limits
open IsLocalRing Rep Rep.TateLowDegree

namespace LocalFieldBasics

universe u

noncomputable section

/-- The additive integral representation on the `n`-th maximal-ideal power, with scalars
restricted from `𝒪[k]` to `ℤ`. -/
abbrev maximalIdealPowIntRep (k L : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.ofDistribMulAction ℤ (L ≃ₐ[k] L) ↥((maximalIdeal 𝒪[L]) ^ n)

/-- At a sufficiently deep level, the logarithm identifies higher units with the corresponding
power of the maximal ideal as integral Galois representations. -/
theorem deepHigherUnitRepIsoMaximalIdealPow
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    ∃ n : ℕ, n * (p - 1) > absRamificationIdx (p := p) L ∧
      Nonempty (higherUnitRep k L n ≅ maximalIdealPowIntRep k L n) := by
  let e := absRamificationIdx (p := p) L
  let n := e + 1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let c : ℝ := spectralNorm ℚ_[p] L ((π : 𝒪[L]) : L) ^ n
  have hc0 : 0 ≤ c := pow_nonneg (spectralNorm_nonneg _) _
  have hp1 : 1 ≤ p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hn : n * (p - 1) > e := by
    calc
      e < e + 1 := Nat.lt_succ_self e
      _ = (e + 1) * 1 := by simp
      _ ≤ (e + 1) * (p - 1) := Nat.mul_le_mul_left (e + 1) hp1
  have hball := (deepUnits_ball_numeric p L hπ n).1
  have hcp : c ^ (p - 1) * p < 1 :=
    (deepUnits_ball_numeric p L hπ n).2.mpr hn
  let eUnits : ↥(higherUnitGroup L n) ≃* ↥(normBallUnits p L c hc0
      (lt_one_of_cond p hc0 hcp.le)) :=
    { toFun := fun u => ⟨u, by
          rw [mem_normBallUnits_iff]
          exact (hball (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1)).mp u.2⟩
      invFun := fun u => ⟨u, by
          apply (hball (((u : 𝒪[L]ˣ) : 𝒪[L]) - 1)).mpr
          have hu := u.property
          rwa [mem_normBallUnits_iff] at hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let eUnitsRep : higherUnitRep k L n ≅
      Rep.ofMulDistribMulAction (L ≃ₐ[k] L)
        ↥(normBallUnits p L c hc0 (lt_one_of_cond p hc0 hcp.le)) :=
    Rep.mkIso <| Representation.Equiv.mk eUnits.toAdditive.toIntLinearEquiv (by
      intro σ
      ext x
      rfl)
  let eBall : ↥(normBallSubmodule p L c hc0) ≃+ ↥((maximalIdeal 𝒪[L]) ^ n) :=
    { toFun := fun x =>
        let y : 𝒪[L] := ⟨x, (mem_integer_iff_spectralNorm_le_one p L x).mpr
          (le_trans x.2 (lt_one_of_cond p hc0 hcp.le).le)⟩
        ⟨y, (hball y).mpr x.2⟩
      invFun := fun y => ⟨(y : L), (hball y).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eBallRep : Rep.ofDistribMulAction ℤ (L ≃ₐ[k] L)
        ↥(normBallSubmodule p L c hc0) ≅ maximalIdealPowIntRep k L n :=
    Rep.mkIso <| Representation.Equiv.mk eBall.toIntLinearEquiv (by
      intro σ
      ext x
      rfl)
  exact ⟨n, hn, ⟨eUnitsRep ≪≫ deepUnitsRepIsoBall
    (k := k) (L := L) p hc0 (hcp := hcp) ≪≫ eBallRep⟩⟩

/-- Every higher-unit subgroup is open in the compact group of integer units. -/
theorem higherUnitGroup_isOpen
    {L : Type u}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (n : ℕ) : IsOpen (higherUnitGroup L n : Set 𝒪[L]ˣ) := by
  change IsOpen ((fun u : 𝒪[L]ˣ => (u : 𝒪[L]) - 1) ⁻¹'
    (↑((maximalIdeal 𝒪[L]) ^ n) : Set 𝒪[L]))
  exact (IsLocalRing.isOpen_maximalIdeal_pow 𝒪[L] n).preimage (by fun_prop)

/-- The quotient of integer units by any positive-depth higher-unit subgroup is finite. -/
theorem finite_integerUnits_quotient_higherUnit
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (n : ℕ) (_hn : 1 ≤ n) : Finite (𝒪[L]ˣ ⧸ higherUnitGroup L n) :=
  Subgroup.quotient_finite_of_isOpen _ (higherUnitGroup_isOpen n)

/-- The `ℤ`-submodule of integer units underlying the `n`-th higher-unit subgroup. -/
abbrev integerUnitsHigherUnitSubmodule
    {L : Type u}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (n : ℕ) : Submodule ℤ (Additive 𝒪[L]ˣ) :=
  (higherUnitGroup L n).toAddSubgroup.toIntSubmodule

/-- The submodule underlying the `n`-th higher-unit subgroup is Galois-stable. -/
theorem integerUnitsHigherUnitSubmodule_stable
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : ∀ σ, integerUnitsHigherUnitSubmodule (L := L) n ≤
      (integerUnitsHigherUnitSubmodule (L := L) n).comap ((galIntegerUnits k L).ρ σ) := by
  intro σ x hx
  change Additive.toMul ((galIntegerUnits k L).ρ σ x) ∈ higherUnitGroup L n
  let y : ↥(higherUnitGroup L n) := ⟨Additive.toMul x, hx⟩
  exact (σ • y).2

/-- The quotient representation `𝒪[L]ˣ/U⁽ⁿ⁾`. -/
abbrev integerUnitsHigherUnitQuotientRep
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : Rep ℤ (L ≃ₐ[k] L) :=
  Rep.quotient (galIntegerUnits k L) (integerUnitsHigherUnitSubmodule (L := L) n)
    (integerUnitsHigherUnitSubmodule_stable (k := k) (L := L) n)

/-- Inclusion of the `n`-th higher-unit subgroup into integer units as a `ℤ`-linear map. -/
def higherUnitInclUnitsLinearMap
    {L : Type u}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (n : ℕ) : Additive ↥(higherUnitGroup L n) →ₗ[ℤ] Additive 𝒪[L]ˣ :=
  (higherUnitGroup L n).subtype.toAdditive.toIntLinearMap

/-- Galois-equivariant inclusion of the `n`-th higher-unit representation into integer units. -/
def higherUnitInclUnitsRepHom
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : higherUnitRep k L n ⟶ galIntegerUnits k L :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (higherUnitRep k L n).ρ (galIntegerUnits k L).ρ
    (higherUnitInclUnitsLinearMap (L := L) n) (by
      intro σ x
      rfl)

/-- Canonical projection from integer units to the `n`-th higher-unit quotient representation. -/
def integerUnitsHigherUnitProjRepHom
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : galIntegerUnits k L ⟶ integerUnitsHigherUnitQuotientRep (k := k) (L := L) n :=
  Rep.mkQ (galIntegerUnits k L) (integerUnitsHigherUnitSubmodule (L := L) n)
    (integerUnitsHigherUnitSubmodule_stable (k := k) (L := L) n)

/-- The higher-unit inclusion is killed by the canonical quotient projection. -/
theorem integerUnitsHigherUnitCanonical_zero
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : higherUnitInclUnitsRepHom (k := k) (L := L) n ≫
      integerUnitsHigherUnitProjRepHom (k := k) (L := L) n = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.2

/-- The canonical representation-level complex
`0 → U⁽ⁿ⁾ → 𝒪[L]ˣ → 𝒪[L]ˣ/U⁽ⁿ⁾ → 0`. -/
def integerUnitsHigherUnitCanonicalShortComplex
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : ShortComplex (Rep ℤ (L ≃ₐ[k] L)) :=
  ShortComplex.mk (higherUnitInclUnitsRepHom (k := k) (L := L) n)
    (integerUnitsHigherUnitProjRepHom (k := k) (L := L) n)
    (integerUnitsHigherUnitCanonical_zero (k := k) (L := L) n)

/-- Every element in the kernel of the higher-unit quotient projection lifts from `U⁽ⁿ⁾`. -/
theorem integerUnitsHigherUnitCanonicalShortComplex_exact_hyp
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : ∀ x : Additive 𝒪[L]ˣ,
      integerUnitsHigherUnitProjRepHom (k := k) (L := L) n x = 0 →
      ∃ y : Additive ↥(higherUnitGroup L n),
        higherUnitInclUnitsRepHom (k := k) (L := L) n y = x := by
  intro x hx
  have hx' : x ∈ integerUnitsHigherUnitSubmodule (L := L) n :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  exact ⟨Additive.ofMul ⟨Additive.toMul x, hx'⟩, rfl⟩

/-- The canonical higher-unit quotient complex is short exact. -/
theorem integerUnitsHigherUnitCanonicalShortComplex_shortExact
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) : (integerUnitsHigherUnitCanonicalShortComplex
      (k := k) (L := L) n).ShortExact where
  exact := rep_shortComplex_exact
    (integerUnitsHigherUnitCanonicalShortComplex (k := k) (L := L) n)
    (integerUnitsHigherUnitCanonicalShortComplex_exact_hyp (k := k) (L := L) n)
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro x y hxy
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul hxy
  epi_g := by
    rw [Rep.epi_iff_surjective]
    exact Submodule.mkQ_surjective _

/-- Data for the representation-level sequence
`0 → U⁽ⁿ⁾ → 𝒪[L]ˣ → 𝒪[L]ˣ/U⁽ⁿ⁾ → 0`.

The exactness and finiteness fields make explicit the invariants needed by downstream consumers;
without them, arbitrary unrelated maps with zero composite would inhabit this structure. -/
structure IntegerUnitsHigherUnitShortComplexData (k L : Type u)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (n : ℕ) where
  /-- The quotient representation. -/
  quotient : Rep ℤ (L ≃ₐ[k] L)
  /-- Its carrier is the additive form of the group quotient. -/
  carrierEquiv : Additive (𝒪[L]ˣ ⧸ higherUnitGroup L n) ≃+ quotient
  /-- Inclusion of the higher-unit representation. -/
  incl : higherUnitRep k L n ⟶ galIntegerUnits k L
  /-- Quotient projection. -/
  proj : galIntegerUnits k L ⟶ quotient
  /-- Inclusion followed by projection is zero. -/
  zero : incl ≫ proj = 0
  /-- The displayed complex is short exact. -/
  shortExact : (ShortComplex.mk incl proj zero).ShortExact
  /-- The quotient representation has finite carrier. -/
  finite_quotient : Finite quotient

/-- The short complex carried by `IntegerUnitsHigherUnitShortComplexData`. -/
def IntegerUnitsHigherUnitShortComplexData.toShortComplex
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    {n : ℕ} (D : IntegerUnitsHigherUnitShortComplexData k L n) :
    ShortComplex (Rep ℤ (L ≃ₐ[k] L)) :=
  ShortComplex.mk D.incl D.proj D.zero

/-- Construct the finite representation-level higher-unit quotient sequence. -/
theorem integerUnitsHigherUnitShortComplex
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (IntegerUnitsHigherUnitShortComplexData k L n) := by
  letI : Finite (𝒪[L]ˣ ⧸ higherUnitGroup L n) :=
    finite_integerUnits_quotient_higherUnit (k := k) (L := L) p n hn
  exact ⟨{
    quotient := integerUnitsHigherUnitQuotientRep (k := k) (L := L) n
    carrierEquiv := AddEquiv.refl _
    incl := higherUnitInclUnitsRepHom (k := k) (L := L) n
    proj := integerUnitsHigherUnitProjRepHom (k := k) (L := L) n
    zero := integerUnitsHigherUnitCanonical_zero (k := k) (L := L) n
    shortExact := integerUnitsHigherUnitCanonicalShortComplex_shortExact
      (k := k) (L := L) n
    finite_quotient := Finite.of_injective
      (show integerUnitsHigherUnitQuotientRep (k := k) (L := L) n →
        Additive (𝒪[L]ˣ ⧸ higherUnitGroup L n) from fun x => x)
      (fun _ _ h => h) }⟩

/-- Exactness of every packaged higher-unit quotient complex. -/
theorem integerUnitsHigherUnitShortComplex_shortExact
    {k L : Type u}
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (n : ℕ) (_hn : 1 ≤ n) (D : IntegerUnitsHigherUnitShortComplexData k L n) :
    D.toShortComplex.ShortExact :=
  D.shortExact

section PadicHerbrand

variable {k L : Type u}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- A scaled normal-basis generator lying in a prescribed maximal-ideal power. -/
private theorem exists_scaled_normalBasis_generator
    (n : ℕ) :
    ∃ x : Valuation.integer (valuation L),
      x ∈ (maximalIdeal (Valuation.integer (valuation L))) ^ n ∧
      ∃ c : Valuation.integer (valuation k), c ≠ 0 ∧
        (x : L) = (c : k) • (IsGalois.normalBasis k L) 1 := by
  let Ok := Valuation.integer (valuation k)
  let OL := Valuation.integer (valuation L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible OL
  have hπmem : π ∈ maximalIdeal OL := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hπ
    rw [hπ]
    exact Ideal.mem_span_singleton_self π
  have hπ0 : (π : L) ≠ 0 := by
    exact_mod_cast hπ.ne_zero
  let w : L := (IsGalois.normalBasis k L) 1 / (π : L) ^ n
  letI : Algebra.IsAlgebraic Ok k :=
    IsLocalization.isAlgebraic k (nonZeroDivisors Ok)
  letI : Algebra.IsAlgebraic Ok L := Algebra.IsAlgebraic.trans Ok k L
  obtain ⟨c, hc, hcint⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Ok) w).exists_integral_multiple
  obtain ⟨z, hz⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := OL)).mp hcint
  refine ⟨π ^ n * z, ?_, c, hc, ?_⟩
  · simpa [mul_comm] using
      (maximalIdeal OL ^ n).mul_mem_left z (Ideal.pow_mem_pow hπmem n)
  · change ((π ^ n * z : OL) : L) = (c : k) • (IsGalois.normalBasis k L) 1
    have hz' : (z : L) = c • w := hz
    have hcoe : ((π ^ n * z : OL) : L) = (π : L) ^ n * (z : L) := by
      norm_cast
    rw [hcoe, hz']
    simp only [w, Algebra.smul_def, IsScalarTower.algebraMap_apply Ok k L]
    field_simp
    exact mul_comm _ _

/-- injectivity of the scaled normal-basis map. -/
private theorem scaledNormalBasis_leftRegularHom_injective
    (n : ℕ) (x : Valuation.integer (valuation L))
    (hx : x ∈ (maximalIdeal (Valuation.integer (valuation L))) ^ n)
    (c : Valuation.integer (valuation k)) (hc : c ≠ 0)
    (hxc : (x : L) = (c : k) • (IsGalois.normalBasis k L) 1) :
    Function.Injective
      (Rep.leftRegularHom (maximalIdealPowRep (k := k) (L := L) n) ⟨x, hx⟩).hom := by
  let Ok := Valuation.integer (valuation k)
  let xA : ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n) := ⟨x, hx⟩
  have hcK : (c : k) ≠ 0 := by exact_mod_cast hc
  let d : Module.Basis (L ≃ₐ[k] L) k L :=
    (IsGalois.normalBasis k L).unitsSMul (fun _ => Units.mk0 (c : k) hcK)
  have hd : LinearIndependent k (fun σ : L ≃ₐ[k] L => σ • (x : L)) := by
    have hd' := d.linearIndependent
    convert hd' using 1
    funext σ
    have hd_apply : d σ = (c : k) • (IsGalois.normalBasis k L) σ := by
      simp [d, Module.Basis.unitsSMul_apply]
    rw [hd_apply]
    change σ (x : L) = (c : k) • (IsGalois.normalBasis k L) σ
    rw [hxc, IsGalois.normalBasis_apply]
    simp only [Algebra.smul_def]
    rw [map_mul, σ.commutes]
    congr 1
    simpa using (IsGalois.normalBasis_apply σ).symm
  let jOL : ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n) →ₗ[
      Valuation.integer (valuation L)] L :=
    (Algebra.linearMap (Valuation.integer (valuation L)) L).comp
      ((maximalIdeal (Valuation.integer (valuation L))) ^ n).subtype
  let j : ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n) →ₗ[Ok] L :=
    jOL.restrictScalars Ok
  have horbit : LinearIndependent Ok (fun σ : L ≃ₐ[k] L =>
      (maximalIdealPowRep (k := k) (L := L) n).ρ σ xA) := by
    apply LinearIndependent.of_comp j
    have hdk : LinearIndependent Ok (fun σ : L ≃ₐ[k] L => σ • (x : L)) :=
      hd.restrict_scalars' Ok
    convert hdk using 1
    funext σ
    rfl
  intro a b hab
  apply (MonoidAlgebra.coeffLinearEquiv Ok).injective
  apply horbit.finsuppLinearCombination_injective
  exact hab

/-- openness of the scaled normal-basis image inside a maximal-ideal power. -/
private theorem scaledNormalBasis_range_isOpen
    (n : ℕ) (x : Valuation.integer (valuation L))
    (hx : x ∈ (maximalIdeal (Valuation.integer (valuation L))) ^ n)
    (c : Valuation.integer (valuation k)) (hc : c ≠ 0)
    (hxc : (x : L) = (c : k) • (IsGalois.normalBasis k L) 1) :
    IsOpen ((LinearMap.range
      (Rep.leftRegularHom (maximalIdealPowRep (k := k) (L := L) n)
        ⟨x, hx⟩).hom.toLinearMap :
        Submodule (Valuation.integer (valuation k))
          ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n)) :
      Set ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n)) := by
  let Ok := Valuation.integer (valuation k)
  let OL := Valuation.integer (valuation L)
  letI : TopologicalSpace (maximalIdealPowRep (k := k) (L := L) n) :=
    inferInstanceAs (TopologicalSpace ↥((maximalIdeal OL) ^ n))
  let xA : maximalIdealPowRep (k := k) (L := L) n := ⟨x, hx⟩
  let incl := Rep.leftRegularHom
    (maximalIdealPowRep (k := k) (L := L) n) xA
  have hcK : (c : k) ≠ 0 := by exact_mod_cast hc
  let d : Module.Basis (L ≃ₐ[k] L) k L :=
    (IsGalois.normalBasis k L).unitsSMul (fun _ => Units.mk0 (c : k) hcK)
  let jOL : ↥((maximalIdeal OL) ^ n) →ₗ[OL] L :=
    (Algebra.linearMap OL L).comp ((maximalIdeal OL) ^ n).subtype
  let j : (maximalIdealPowRep (k := k) (L := L) n) →ₗ[Ok] L :=
    jOL.restrictScalars Ok
  have hd_apply (σ : L ≃ₐ[k] L) :
      d σ = (c : k) • (IsGalois.normalBasis k L) σ := by
    simp [d, Module.Basis.unitsSMul_apply]
  have hj_orbit (σ : L ≃ₐ[k] L) :
      j ((maximalIdealPowRep (k := k) (L := L) n).ρ σ xA) = d σ := by
    change σ (x : L) = d σ
    rw [hd_apply, hxc, IsGalois.normalBasis_apply]
    simp only [Algebra.smul_def]
    rw [map_mul, σ.commutes]
    congr 1
    simpa using (IsGalois.normalBasis_apply σ).symm
  have hrepr_single (τ : L ≃ₐ[k] L) (r : Ok) (σ : L ≃ₐ[k] L) :
      d.repr (j (incl.hom (MonoidAlgebra.single τ r))) σ =
        ((MonoidAlgebra.single τ r).coeff σ : Ok) := by
    rw [Rep.leftRegularHom_hom_single, j.map_smul]
    change d.repr ((r : k) • j
      ((maximalIdealPowRep (k := k) (L := L) n).ρ τ xA)) σ = _
    rw [d.repr.map_smul, hj_orbit, Module.Basis.repr_self,
      Finsupp.smul_apply]
    by_cases h : τ = σ <;> simp [smul_eq_mul, h]
  have hrepr (a : MonoidAlgebra Ok (L ≃ₐ[k] L)) (σ : L ≃ₐ[k] L) :
      d.repr (j (incl.hom a)) σ = (a.coeff σ : Ok) := by
    induction a using MonoidAlgebra.induction_on with
    | hM τ => exact hrepr_single τ 1 σ
    | hadd a b ha hb =>
        rw [map_add, map_add, map_add, Finsupp.add_apply, ha, hb]
        simp
    | hsmul r a ha =>
        simp only [map_smul]
        change d.repr ((r : k) • j (incl.hom a)) σ = _
        rw [d.repr.map_smul, Finsupp.smul_apply, ha]
        simp [smul_eq_mul]
  have hforward (a : MonoidAlgebra Ok (L ≃ₐ[k] L)) :
      ∀ σ, d.repr (j (incl.hom a)) σ ∈ Ok := by
    intro σ
    rw [hrepr]
    exact (a.coeff σ).property
  have hjinj : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact huv
  have hrange : (LinearMap.range incl.hom.toLinearMap :
      Set (maximalIdealPowRep (k := k) (L := L) n)) =
      j ⁻¹' {z : L | ∀ σ, d.repr z σ ∈ Ok} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact hforward a
    · intro hy
      let coeff : (L ≃ₐ[k] L) → Ok := fun σ => ⟨d.repr (j y) σ, hy σ⟩
      let a : MonoidAlgebra Ok (L ≃ₐ[k] L) :=
        MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm coeff)
      refine ⟨a, ?_⟩
      apply hjinj
      apply d.repr.injective
      ext σ
      calc
        d.repr (j (incl.hom.toLinearMap a)) σ = (a.coeff σ : Ok) := by
          simpa using hrepr a σ
        _ = d.repr (j y) σ := by
          simp [a, coeff]
  change IsOpen (LinearMap.range incl.hom.toLinearMap :
    Set (maximalIdealPowRep (k := k) (L := L) n))
  rw [hrange]
  have hjcont : Continuous j := by
    change Continuous (fun y : ↥((maximalIdeal OL) ^ n) => ((y : OL) : L))
    fun_prop
  exact (basis_integralCoordinateSet_isOpen_of_localField d).preimage hjcont

/-- model of the left-regular action after restricting coefficients to integers. -/
private abbrev restrictedLeftRegularRepresentation
    (R G : Type u) [CommRing R] [Group G] :
    Representation ℤ G (MonoidAlgebra R G) where
  toFun g := ((Representation.leftRegular R G) g).restrictScalars ℤ
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

/-- model of the left-regular representation after restricting coefficients to integers. -/
private abbrev restrictedLeftRegular (R G : Type u) [CommRing R] [Group G] : Rep ℤ G :=
  Rep.of (restrictedLeftRegularRepresentation R G)

/-- The coefficient-restricted regular action is the usual left-regular action pointwise. -/
@[simp] private theorem restrictedLeftRegular_ρ_apply
    {R G : Type u} [CommRing R] [Group G] (g : G) (x : MonoidAlgebra R G) :
    (restrictedLeftRegular R G).ρ g x = (Rep.leftRegular R G).ρ g x := rfl

section RestrictedRegular

/-- The norm-image calculation is unchanged after restricting the coefficient ring to `ℤ`. -/
private theorem restrictedLeftRegular_range_norm_eq_ker_sub
    {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (restrictedLeftRegular R G).norm.hom.toLinearMap =
      LinearMap.ker (Rep.applyAsHom (restrictedLeftRegular R G) g - 𝟙 _).hom.toLinearMap := by
  ext x
  change (∃ y, (restrictedLeftRegular R G).norm.hom y = x) ↔
    (Rep.applyAsHom (restrictedLeftRegular R G) g - 𝟙 _).hom x = 0
  constructor
  · rintro ⟨y, hy⟩
    have hyR : x ∈ LinearMap.range (Rep.leftRegular R G).norm.hom.toLinearMap := by
      refine ⟨y, ?_⟩
      simpa [restrictedLeftRegular, Rep.norm, Representation.norm] using hy
    rw [Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub R g hg]
      at hyR
    simpa [restrictedLeftRegular, Rep.applyAsHom, sub_hom] using hyR
  · intro hx
    have hxR : x ∈ LinearMap.ker
        (Rep.applyAsHom (Rep.leftRegular R G) g - 𝟙 _).hom.toLinearMap := by
      simpa [restrictedLeftRegular, Rep.applyAsHom, sub_hom] using hx
    rw [← Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub R g hg]
      at hxR
    obtain ⟨y, hy⟩ := hxR
    refine ⟨y, ?_⟩
    simpa [restrictedLeftRegular, Rep.norm, Representation.norm] using hy

/-- The generator-minus-one image calculation is unchanged after coefficient restriction. -/
private theorem restrictedLeftRegular_range_sub_eq_ker_norm
    {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (Rep.applyAsHom (restrictedLeftRegular R G) g - 𝟙 _).hom.toLinearMap =
      LinearMap.ker (restrictedLeftRegular R G).norm.hom.toLinearMap := by
  ext x
  change (∃ y, (Rep.applyAsHom (restrictedLeftRegular R G) g - 𝟙 _).hom y = x) ↔
    (restrictedLeftRegular R G).norm.hom x = 0
  constructor
  · rintro ⟨y, hy⟩
    have hyR : x ∈ LinearMap.range
        (Rep.applyAsHom (Rep.leftRegular R G) g - 𝟙 _).hom.toLinearMap := by
      refine ⟨y, ?_⟩
      simpa [restrictedLeftRegular, Rep.applyAsHom, sub_hom] using hy
    rw [Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_norm R g hg]
      at hyR
    simpa [restrictedLeftRegular, Rep.norm, Representation.norm] using hyR
  · intro hx
    have hxR : x ∈ LinearMap.ker (Rep.leftRegular R G).norm.hom.toLinearMap := by
      simpa [restrictedLeftRegular, Rep.norm, Representation.norm] using hx
    rw [← Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_norm R g hg]
      at hxR
    obtain ⟨y, hy⟩ := hxR
    refine ⟨y, ?_⟩
    simpa [restrictedLeftRegular, Rep.applyAsHom, sub_hom] using hy

/-- Degree-zero Tate cohomology of coefficient-restricted left-regular modules vanishes. -/
private theorem restrictedLeftRegular_isZero_tateH0
    {R G : Type} [CommRing R] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsZero (tateCohomology (restrictedLeftRegular R G) 0) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : tateCohomology (restrictedLeftRegular R G) 0, y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateH0π (restrictedLeftRegular R G))).1 inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateH0π_eq_zero_iff
    (restrictedLeftRegular R G) x).2 ?_
  rw [restrictedLeftRegular_range_norm_eq_ker_sub g hg]
  have hxinv : (x : restrictedLeftRegular R G) ∈
      (restrictedLeftRegular R G).ρ.invariants := by
    rw [← Rep.TateLowDegree.tateH0_ker_eq_invariants]
    exact x.2
  change (Rep.applyAsHom (restrictedLeftRegular R G) g - 𝟙 _).hom x = 0
  simpa [Rep.applyAsHom, sub_hom, sub_eq_zero] using hxinv g

/-- Degree-one Tate cohomology of coefficient-restricted left-regular modules vanishes. -/
private theorem restrictedLeftRegular_isZero_tateH1
    {R G : Type} [CommRing R] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsZero (tateCohomology (restrictedLeftRegular R G) 1) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : tateCohomology (restrictedLeftRegular R G) 1, y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ :=
    (ModuleCat.epi_iff_surjective
      (Rep.TateLowDegree.tateπOdd (restrictedLeftRegular R G) g hg 1 odd_one)).1
      inferInstance y
  rw [← hx]
  refine (Rep.TateLowDegree.tateπOdd_eq_zero_iff
    (restrictedLeftRegular R G) g hg 1 odd_one x).2 ?_
  rw [restrictedLeftRegular_range_sub_eq_ker_norm g hg]
  exact x.2

/-- Coefficient-restricted left-regular modules have finite low Tate cohomology. -/
private theorem restrictedLeftRegular_tateFinite01
    {R G : Type} [CommRing R] [Group G] [Fintype G] [IsCyclic G] :
    Rep.TateFinite01 (restrictedLeftRegular R G) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hzero := restrictedLeftRegular_isZero_tateH0 (R := R) g hg
  have hone := restrictedLeftRegular_isZero_tateH1 (R := R) g hg
  letI : Subsingleton ↑(tateCohomology (restrictedLeftRegular R G) 0) :=
    ModuleCat.subsingleton_of_isZero hzero
  letI : Subsingleton ↑(tateCohomology (restrictedLeftRegular R G) 1) :=
    ModuleCat.subsingleton_of_isZero hone
  exact ⟨Finite.of_subsingleton, Finite.of_subsingleton⟩

/-- Coefficient-restricted left-regular modules have Herbrand quotient one. -/
private theorem restrictedLeftRegular_herbrandQuotient_eq_one
    {R G : Type} [CommRing R] [Group G] [Fintype G] [IsCyclic G]
    [Rep.TateFinite01 (restrictedLeftRegular R G)] :
    Rep.herbrandQuotient (restrictedLeftRegular R G) = 1 := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hzero := restrictedLeftRegular_isZero_tateH0 (R := R) g hg
  have hone := restrictedLeftRegular_isZero_tateH1 (R := R) g hg
  letI : Subsingleton ↑(tateCohomology (restrictedLeftRegular R G) 0) :=
    ModuleCat.subsingleton_of_isZero hzero
  letI : Subsingleton ↑(tateCohomology (restrictedLeftRegular R G) 1) :=
    ModuleCat.subsingleton_of_isZero hone
  simp [Rep.herbrandQuotient]

end RestrictedRegular

/-- Restriction of the scalar ring of a representation to `ℤ`. -/
private abbrev restrictRepresentationToInt
    {R G : Type u} [CommRing R] [Group G] (A : Rep R G) :
    Representation ℤ G A where
  toFun g := (A.ρ g).restrictScalars ℤ
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

/-- Restriction of the scalar ring of a representation to `ℤ`. -/
private abbrev restrictRepToInt
    {R G : Type u} [CommRing R] [Group G] (A : Rep R G) : Rep ℤ G :=
  Rep.of (restrictRepresentationToInt A)

/-- Restriction of an equivariant morphism to integer scalars. -/
private def restrictRepHomToInt
    {R G : Type u} [CommRing R] [Group G] {A B : Rep R G} (f : A ⟶ B) :
    restrictRepToInt A ⟶ restrictRepToInt B :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (restrictRepToInt A).ρ (restrictRepToInt B).ρ
    (f.hom.toLinearMap.restrictScalars ℤ) (by
      intro g x
      exact Rep.hom_comm_apply f g x)

/-- Restricting a morphism to integer scalars does not change its underlying function. -/
@[simp] private theorem restrictRepHomToInt_apply
    {R G : Type u} [CommRing R] [Group G] {A B : Rep R G}
    (f : A ⟶ B) (x : A) : restrictRepHomToInt f x = f x := rfl

/-- Restriction of an equivariant isomorphism to integer scalars. -/
private def restrictRepIsoToInt
    {R G : Type u} [CommRing R] [Group G] {A B : Rep R G} (e : A ≅ B) :
    restrictRepToInt A ≅ restrictRepToInt B where
  hom := restrictRepHomToInt e.hom
  inv := restrictRepHomToInt e.inv
  hom_inv_id := by
    ext x
    exact Iso.hom_inv_id_apply e x
  inv_hom_id := by
    ext x
    exact Iso.inv_hom_id_apply e x

/-- Low-degree Tate finiteness transports across a representation isomorphism. -/
private theorem tateFinite01_of_iso
    {G : Type} [Group G] [Fintype G] {A B : Rep ℤ G}
    (e : A ≅ B) [Rep.TateFinite01 A] : Rep.TateFinite01 B := by
  let e0 := (tateCohomologyFunctor (R := ℤ) (G := G) 0).mapIso e
  let e1 := (tateCohomologyFunctor (R := ℤ) (G := G) 1).mapIso e
  constructor
  · letI : Finite ↑(tateCohomology A 0) := Rep.TateFinite01.finite_zero
    exact Finite.of_injective e0.inv
      ((ModuleCat.mono_iff_injective e0.inv).mp inferInstance)
  · letI : Finite ↑(tateCohomology A 1) := Rep.TateFinite01.finite_one
    exact Finite.of_injective e1.inv
      ((ModuleCat.mono_iff_injective e1.inv).mp inferInstance)

/-- The Herbrand quotient is invariant under a representation isomorphism. -/
private theorem herbrandQuotient_eq_of_iso
    {G : Type} [Group G] [Fintype G] {A B : Rep ℤ G}
    (e : A ≅ B) [Rep.TateFinite01 A] [Rep.TateFinite01 B] :
    Rep.herbrandQuotient A = Rep.herbrandQuotient B := by
  let e0 := (tateCohomologyFunctor (R := ℤ) (G := G) 0).mapIso e
  let e1 := (tateCohomologyFunctor (R := ℤ) (G := G) 1).mapIso e
  simp only [Rep.herbrandQuotient]
  rw [Nat.card_congr e0.toLinearEquiv.toEquiv,
    Nat.card_congr e1.toLinearEquiv.toEquiv]

/-- Restriction of a short complex to integer scalars. -/
private def restrictShortComplexToInt
    {R G : Type u} [CommRing R] [Group G] (S : ShortComplex (Rep R G)) :
    ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (restrictRepHomToInt S.f) (restrictRepHomToInt S.g) (by
    ext x
    change S.g (S.f x) = 0
    exact congrArg (fun f : S.X₁ ⟶ S.X₃ => f x) S.zero)

/-- Scalar restriction preserves short exactness. -/
private theorem restrictShortComplexToInt_shortExact
    {R G : Type u} [CommRing R] [Group G] (S : ShortComplex (Rep R G))
    (hS : S.ShortExact) : (restrictShortComplexToInt S).ShortExact := by
  have hSM := hS.map_of_exact (forget₂ (Rep R G) (ModuleCat R))
  have hfun :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact
  exact {
    exact := by
      apply rep_shortComplex_exact
      intro x hx
      change S.g x = 0 at hx
      have hx' : S.g x = 0 := hx
      obtain ⟨y, hy⟩ := (hfun x).mp hx'
      change S.f y = x at hy
      exact ⟨y, by
        change S.f y = x
        exact hy⟩
    mono_f := by
      rw [Rep.mono_iff_injective]
      have hf := (Rep.mono_iff_injective S.f).mp hS.mono_f
      intro x y hxy
      apply hf
      change S.f x = S.f y at hxy
      exact hxy
    epi_g := by
      rw [Rep.epi_iff_surjective]
      have hg := (Rep.epi_iff_surjective S.g).mp hS.epi_g
      intro y
      obtain ⟨x, hx⟩ := hg y
      exact ⟨x, by
        change S.g x = y
        exact hx⟩ }

/-- Restriction of the regular representation agrees with the explicit restricted model. -/
private def restrictLeftRegularIso
    {R G : Type u} [CommRing R] [Group G] :
    restrictRepToInt (Rep.leftRegular R G) ≅ restrictedLeftRegular R G :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl ℤ _) (by
    intro g
    ext x
    rfl)

/-- The existing integral maximal-ideal representation is the scalar restriction of the
`𝒪[k]`-linear representation. -/
private def maximalIdealPowIntIsoRestrict
    (n : ℕ) : maximalIdealPowIntRep k L n ≅
      restrictRepToInt (maximalIdealPowRep (k := k) (L := L) n) :=
  Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.refl ℤ _) (by
    intro σ
    ext x
    rfl)

/-- copy of the Blueprint lattice package. -/
structure NormalBasisIntegralLatticeData {R G : Type u} [CommRing R] [Group G]
    (A : Rep R G) where
  /-- The span of the conjugates of a scaled normal-basis generator. -/
  lattice : Rep R G
  /-- The quotient of the ambient integral lattice by the regular lattice. -/
  quotient : Rep R G
  /-- Inclusion of the regular lattice. -/
  incl : lattice ⟶ A
  /-- Projection to the finite quotient. -/
  proj : A ⟶ quotient
  /-- The inclusion followed by projection is zero. -/
  zero : incl ≫ proj = 0
  /-- The displayed sequence is short exact. -/
  shortExact : (ShortComplex.mk incl proj zero).ShortExact
  /-- The lattice is a rank-one free group-ring module. -/
  regular : Nonempty (lattice ≅ Rep.leftRegular R G)
  /-- The quotient lattice is finite. -/
  finite_quotient : Finite quotient

/-- A finite-index regular lattice gives finite low Tate cohomology after restricting
coefficients to integers. -/
private theorem normalBasisData_tateFinite01
    {R G : Type} [CommRing R] [Group G] [Fintype G] [IsCyclic G]
    {A : Rep R G} (D : NormalBasisIntegralLatticeData A) :
    Rep.TateFinite01 (restrictRepToInt A) := by
  let S0 := ShortComplex.mk D.incl D.proj D.zero
  let S := restrictShortComplexToInt S0
  have hS : S.ShortExact := restrictShortComplexToInt_shortExact S0 D.shortExact
  let eReg : S.X₁ ≅ restrictedLeftRegular R G :=
    restrictRepIsoToInt (Classical.choice D.regular) ≪≫ restrictLeftRegularIso
  letI : Rep.TateFinite01 (restrictedLeftRegular R G) :=
    restrictedLeftRegular_tateFinite01
  letI : Rep.TateFinite01 S.X₁ := tateFinite01_of_iso eReg.symm
  letI : Finite S.X₃ := by
    change Finite D.quotient
    exact D.finite_quotient
  letI : Rep.TateFinite01 S.X₃ := TateCohomology.finite01_of_finite S.X₃
  letI : Rep.TateFinite01 S.X₂ :=
    TateCohomology.finite01_middle_of_shortExact S hS
  change Rep.TateFinite01 S.X₂
  infer_instance

/-- A finite-index regular lattice has Herbrand quotient one after restricting coefficients to
integers. -/
private theorem normalBasisData_herbrandQuotient_eq_one
    {R G : Type} [CommRing R] [Group G] [Fintype G] [IsCyclic G]
    {A : Rep R G} (D : NormalBasisIntegralLatticeData A)
    [Rep.TateFinite01 (restrictRepToInt A)] :
    Rep.herbrandQuotient (restrictRepToInt A) = 1 := by
  let S0 := ShortComplex.mk D.incl D.proj D.zero
  let S := restrictShortComplexToInt S0
  have hS : S.ShortExact := restrictShortComplexToInt_shortExact S0 D.shortExact
  let eReg : S.X₁ ≅ restrictedLeftRegular R G :=
    restrictRepIsoToInt (Classical.choice D.regular) ≪≫ restrictLeftRegularIso
  letI : Rep.TateFinite01 (restrictedLeftRegular R G) :=
    restrictedLeftRegular_tateFinite01
  letI : Rep.TateFinite01 S.X₁ := tateFinite01_of_iso eReg.symm
  letI : Finite S.X₃ := by
    change Finite D.quotient
    exact D.finite_quotient
  letI : Rep.TateFinite01 S.X₃ := TateCohomology.finite01_of_finite S.X₃
  letI : Rep.TateFinite01 S.X₂ := by
    change Rep.TateFinite01 (restrictRepToInt A)
    infer_instance
  have hreg : Rep.herbrandQuotient S.X₁ = 1 := by
    rw [herbrandQuotient_eq_of_iso eReg]
    exact restrictedLeftRegular_herbrandQuotient_eq_one
  have hquot : Rep.herbrandQuotient S.X₃ = 1 :=
    TateCohomology.herbrandQuotient_eq_one_of_finite S.X₃
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact S hS
  have hmiddle : Rep.herbrandQuotient S.X₂ = 1 := by
    rw [hmul, hreg, hquot, mul_one]
  exact hmiddle

/-- The scaled normal-basis construction gives a finite-index additive regular lattice whose
concrete inclusion range is open in the prescribed maximal-ideal power.

Proved by combining a scaled integral normal-basis generator, injectivity of its left-regular
orbit map, openness of the resulting coordinate lattice, and finiteness of the open quotient. -/
theorem exists_normalBasisIntegralLatticeData_openRange_of_localField
    (n : ℕ) :
    ∃ D : NormalBasisIntegralLatticeData
        (maximalIdealPowRep (k := k) (L := L) n),
      IsOpen {y :
          ↥((maximalIdeal (Valuation.integer (valuation L))) ^ n) |
        y ∈ (LinearMap.range D.incl.hom.toLinearMap :
          Submodule (Valuation.integer (valuation k))
            (maximalIdealPowRep (k := k) (L := L) n))} := by
  let Ok := Valuation.integer (valuation k)
  let OL := Valuation.integer (valuation L)
  obtain ⟨x, hx, c, hc, hxc⟩ :=
    exists_scaled_normalBasis_generator (k := k) (L := L) n
  let xA : maximalIdealPowRep (k := k) (L := L) n := ⟨x, hx⟩
  let incl := Rep.leftRegularHom
    (maximalIdealPowRep (k := k) (L := L) n) xA
  let W : Submodule Ok (maximalIdealPowRep (k := k) (L := L) n) :=
    LinearMap.range incl.hom.toLinearMap
  have hstable : ∀ σ, W ≤ W.comap
      ((maximalIdealPowRep (k := k) (L := L) n).ρ σ) := by
    intro σ y hy
    obtain ⟨a, rfl⟩ := hy
    refine ⟨(Rep.leftRegular Ok (L ≃ₐ[k] L)).ρ σ a, ?_⟩
    exact Rep.hom_comm_apply incl σ a
  let Q := Rep.quotient (maximalIdealPowRep (k := k) (L := L) n) W hstable
  let proj : maximalIdealPowRep (k := k) (L := L) n ⟶ Q :=
    Rep.mkQ (maximalIdealPowRep (k := k) (L := L) n) W hstable
  have hzero : incl ≫ proj = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨a, rfl⟩
  let S := ShortComplex.mk incl proj hzero
  have hse : S.ShortExact :=
    { exact := rep_shortComplex_exact S (by
      intro y hy
      have hyW : y ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hy
      obtain ⟨a, ha⟩ := hyW
      exact ⟨a, ha⟩)
      mono_f := by
        rw [Rep.mono_iff_injective]
        exact scaledNormalBasis_leftRegularHom_injective n x hx c hc hxc
      epi_g := by
        rw [Rep.epi_iff_surjective]
        exact Submodule.mkQ_surjective W }
  letI : TopologicalSpace (maximalIdealPowRep (k := k) (L := L) n) := by
    change TopologicalSpace ↥((maximalIdeal OL) ^ n)
    infer_instance
  letI : SeparatelyContinuousAdd (maximalIdealPowRep (k := k) (L := L) n) := by
    change SeparatelyContinuousAdd ↥((maximalIdeal OL) ^ n)
    infer_instance
  have hopen : IsOpen (W : Set (maximalIdealPowRep (k := k) (L := L) n)) :=
    scaledNormalBasis_range_isOpen n x hx c hc hxc
  letI : CompactSpace (maximalIdealPowRep (k := k) (L := L) n) :=
    (isCompact_iff_compactSpace.mp
    (Ideal.isCompact_of_fg (IsNoetherian.noetherian ((maximalIdeal OL) ^ n))))
  letI : Finite
      (maximalIdealPowRep (k := k) (L := L) n ⧸ W.toAddSubgroup) :=
    AddSubgroup.quotient_finite_of_isOpen W.toAddSubgroup hopen
  have hfinite : Finite Q := by
    change Finite
      (maximalIdealPowRep (k := k) (L := L) n ⧸ W.toAddSubgroup)
    infer_instance
  exact ⟨{
    lattice := Rep.leftRegular Ok (L ≃ₐ[k] L)
    quotient := Q
    incl := incl
    proj := proj
    zero := hzero
    shortExact := hse
    regular := ⟨Iso.refl _⟩
    finite_quotient := hfinite }, hopen⟩

/-- The scaled normal-basis construction gives a finite-index additive regular lattice over any
finite Galois extension of nonarchimedean local fields.

Proved by projecting the lattice data from
`exists_normalBasisIntegralLatticeData_openRange_of_localField`. -/
theorem normalBasisIntegralLatticeData_of_localField (n : ℕ) :
    Nonempty (NormalBasisIntegralLatticeData
      (maximalIdealPowRep (k := k) (L := L) n)) := by
  obtain ⟨D, _⟩ :=
    exists_normalBasisIntegralLatticeData_openRange_of_localField (k := k) (L := L) n
  exact ⟨D⟩

/-- Compatibility wrapper for the former `ℚ_p`-parameterized normal-basis lattice API. -/
theorem normalBasisIntegralLatticeData
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] (n : ℕ) :
    Nonempty (NormalBasisIntegralLatticeData
      (maximalIdealPowRep (k := k) (L := L) n)) := by
  exact normalBasisIntegralLatticeData_of_localField (k := k) (L := L) n

/- ここから下は Tate コホモロジー（係数環・群・台加群を同一宇宙に強制する）を経由するので、
基礎体は `Type 0` に留まる。上の格子・正規基底の層は任意宇宙で成り立つ。 -/

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- finite-low-degree consequence for maximal-ideal powers. -/
private theorem tateFinite01_maximalIdealPow
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] (n : ℕ) :
    Rep.TateFinite01 (maximalIdealPowIntRep k L n) := by
  obtain ⟨D⟩ := normalBasisIntegralLatticeData (k := k) (L := L) p n
  have h := normalBasisData_tateFinite01 D
  letI : Rep.TateFinite01
      (restrictRepToInt (maximalIdealPowRep (k := k) (L := L) n)) := h
  exact tateFinite01_of_iso (maximalIdealPowIntIsoRestrict (k := k) (L := L) n).symm

/-- Herbrand quotient calculation for maximal-ideal powers. -/
theorem herbrandQuotient_maximalIdealPow_eq_one
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] (n : ℕ)
    [Rep.TateFinite01 (maximalIdealPowIntRep k L n)] :
    Rep.herbrandQuotient (maximalIdealPowIntRep k L n) = 1 := by
  obtain ⟨D⟩ := normalBasisIntegralLatticeData (k := k) (L := L) p n
  letI : Rep.TateFinite01
      (restrictRepToInt (maximalIdealPowRep (k := k) (L := L) n)) :=
    normalBasisData_tateFinite01 D
  rw [herbrandQuotient_eq_of_iso
    (maximalIdealPowIntIsoRestrict (k := k) (L := L) n)]
  exact normalBasisData_herbrandQuotient_eq_one D

/-- The trivial integral representation has finite Tate cohomology in degrees zero and one. -/
private theorem tateFinite01_trivialInt
    {G : Type} [Group G] [Fintype G] [IsCyclic G] :
    Rep.TateFinite01 (Rep.trivial ℤ G (ULift.{0} ℤ)) := by
  letI : CommGroup G := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let A := Rep.trivial ℤ G (ULift.{0} ℤ)
  have hnorm : Function.Injective A.norm.hom := by
    intro x y hxy
    apply ULift.ext
    have hxy' : (Fintype.card G : ℤ) * x.down =
        (Fintype.card G : ℤ) * y.down := by
      simpa [A, Rep.norm, Representation.norm, mul_comm] using congrArg ULift.down hxy
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne') hxy'
  let T := Rep.FiniteCyclicGroup.subCompNormHom A g
  have hT : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx0 : x = 0 := hnorm (by simpa [T] using hx)
    exact ⟨0, by simp [T, hx0]⟩
  have hzeroHomology : IsZero T.homology := T.exact_iff_isZero_homology.mp hT
  have hzeroOne : IsZero (tateCohomology A 1) :=
    hzeroHomology.of_iso (Rep.TateLowDegree.tateIsoOdd A g hg 1 odd_one)
  haveI : Subsingleton ↑(tateCohomology A 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  constructor
  · letI : Finite (ZMod (Fintype.card G)) := by infer_instance
    exact Finite.of_injective
      Rep.TateLowDegree.tate_zero_trivial_int_iso_zmod.hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · exact Finite.of_subsingleton

/-- finite-low-degree theorem for integral units. -/
theorem tateFinite01_integerUnits
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] : Rep.TateFinite01 (galIntegerUnits k L) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := deepHigherUnitRepIsoMaximalIdealPow (k := k) (L := L) p
  have hnpos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [hn0] at hn
  letI : Rep.TateFinite01 (maximalIdealPowIntRep k L n) :=
    tateFinite01_maximalIdealPow (k := k) (L := L) p n
  letI : Rep.TateFinite01 (higherUnitRep k L n) := tateFinite01_of_iso e.symm
  obtain ⟨D⟩ := integerUnitsHigherUnitShortComplex (k := k) (L := L) p n hnpos
  letI : Finite D.quotient := D.finite_quotient
  letI : Rep.TateFinite01 D.quotient := TateCohomology.finite01_of_finite D.quotient
  let S := D.toShortComplex
  letI : Rep.TateFinite01 S.X₁ := by
    change Rep.TateFinite01 (higherUnitRep k L n)
    infer_instance
  letI : Rep.TateFinite01 S.X₃ := by
    change Rep.TateFinite01 D.quotient
    infer_instance
  have h := TateCohomology.finite01_middle_of_shortExact S D.shortExact
  change Rep.TateFinite01 (galIntegerUnits k L) at h
  exact h

/-- Herbrand quotient theorem for integral units. -/
theorem herbrandQuotient_integerUnits_eq_one
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] [Rep.TateFinite01 (galIntegerUnits k L)] :
    Rep.herbrandQuotient (galIntegerUnits k L) = 1 := by
  obtain ⟨n, hn, ⟨e⟩⟩ := deepHigherUnitRepIsoMaximalIdealPow (k := k) (L := L) p
  have hnpos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [hn0] at hn
  letI : Rep.TateFinite01 (maximalIdealPowIntRep k L n) :=
    tateFinite01_maximalIdealPow (k := k) (L := L) p n
  letI : Rep.TateFinite01 (higherUnitRep k L n) := tateFinite01_of_iso e.symm
  obtain ⟨D⟩ := integerUnitsHigherUnitShortComplex (k := k) (L := L) p n hnpos
  letI : Finite D.quotient := D.finite_quotient
  letI : Rep.TateFinite01 D.quotient := TateCohomology.finite01_of_finite D.quotient
  have hhigher : Rep.herbrandQuotient (higherUnitRep k L n) = 1 := by
    rw [herbrandQuotient_eq_of_iso e]
    exact herbrandQuotient_maximalIdealPow_eq_one (k := k) (L := L) p n
  have hquot : Rep.herbrandQuotient D.quotient = 1 :=
    TateCohomology.herbrandQuotient_eq_one_of_finite D.quotient
  let S := D.toShortComplex
  letI : Rep.TateFinite01 S.X₁ := by
    change Rep.TateFinite01 (higherUnitRep k L n)
    infer_instance
  letI : Rep.TateFinite01 S.X₂ := by
    change Rep.TateFinite01 (galIntegerUnits k L)
    infer_instance
  letI : Rep.TateFinite01 S.X₃ := by
    change Rep.TateFinite01 D.quotient
    infer_instance
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact
    S D.shortExact
  change Rep.herbrandQuotient (galIntegerUnits k L) =
    Rep.herbrandQuotient (higherUnitRep k L n) *
      Rep.herbrandQuotient D.quotient at hmul
  rw [hmul, hhigher, hquot, mul_one]

/-- finite-low-degree theorem for field units. -/
theorem tateFinite01_galUnits
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] : Rep.TateFinite01 (galUnits k L) := by
  letI : Rep.TateFinite01 (galIntegerUnits k L) :=
    tateFinite01_integerUnits (k := k) (L := L) p
  letI : Rep.TateFinite01
      (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) := tateFinite01_trivialInt
  let S := valShortComplex k L
  letI : Rep.TateFinite01 S.X₁ := by
    change Rep.TateFinite01 (galIntegerUnits k L)
    infer_instance
  letI : Rep.TateFinite01 S.X₃ := by
    change Rep.TateFinite01 (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ))
    infer_instance
  have h := TateCohomology.finite01_middle_of_shortExact S
    (valShortComplex_shortExact k L)
  change Rep.TateFinite01 (galUnits k L) at h
  exact h

/-- Herbrand quotient theorem for field units. -/
theorem herbrandQuotient_units_eq_finrank
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] [Rep.TateFinite01 (galUnits k L)] :
    Rep.herbrandQuotient (galUnits k L) = (Module.finrank k L : ℚ) := by
  letI : Rep.TateFinite01 (galIntegerUnits k L) :=
    tateFinite01_integerUnits (k := k) (L := L) p
  letI : Rep.TateFinite01
      (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) := tateFinite01_trivialInt
  have hi : Rep.herbrandQuotient (galIntegerUnits k L) = 1 :=
    herbrandQuotient_integerUnits_eq_one (k := k) (L := L) p
  have hz : Rep.herbrandQuotient
      (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) =
      (Fintype.card (L ≃ₐ[k] L) : ℚ) :=
    TateCohomology.herbrandQuotient_trivialInt_eq_card
  let S := valShortComplex k L
  letI : Rep.TateFinite01 S.X₁ := by
    change Rep.TateFinite01 (galIntegerUnits k L)
    infer_instance
  letI : Rep.TateFinite01 S.X₂ := by
    change Rep.TateFinite01 (galUnits k L)
    infer_instance
  letI : Rep.TateFinite01 S.X₃ := by
    change Rep.TateFinite01 (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ))
    infer_instance
  have hmul := TateCohomology.herbrandQuotient_mul_shortExact S
    (valShortComplex_shortExact k L)
  change Rep.herbrandQuotient (galUnits k L) =
    Rep.herbrandQuotient (galIntegerUnits k L) *
      Rep.herbrandQuotient (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift.{0} ℤ)) at hmul
  rw [hmul, hi, hz, one_mul]
  norm_cast
  simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank k L

/-- equality form of the first local norm-index inequality. -/
theorem local_cyclic_norm_index_eq
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ∧
      Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) =
        Module.finrank k L := by
  letI : Rep.TateFinite01 (galUnits k L) :=
    tateFinite01_galUnits (k := k) (L := L) p
  let Q := kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range
  let e0 := tate_zero_units_iso_normQuotient (k := k) (L := L)
  letI : Finite ↑(tateCohomology (galUnits k L) 0) :=
    Rep.TateFinite01.finite_zero
  letI : Finite (Additive Q) := Finite.of_injective e0.inv
    ((ModuleCat.mono_iff_injective e0.inv).mp inferInstance)
  have hfinite : Finite Q := by
    change Finite (Additive Q)
    infer_instance
  have hzeroOne := tate_one_units_isZero (k := k) (L := L)
  letI : Subsingleton ↑(tateCohomology (galUnits k L) 1) :=
    ModuleCat.subsingleton_of_isZero hzeroOne
  have hcardOne : Nat.card ↑(tateCohomology (galUnits k L) 1) = 1 := Nat.card_unique
  have hh := herbrandQuotient_units_eq_finrank (k := k) (L := L) p
  have hcardQ : Nat.card ↑(tateCohomology (galUnits k L) 0) = Nat.card Q := by
    calc
      _ = Nat.card (Additive (kˣ ⧸
          (Units.map (Algebra.norm k : L →* k)).range)) :=
        Nat.card_congr e0.toLinearEquiv.toEquiv
      _ = Nat.card Q := by rfl
  have hcast : (Nat.card Q : ℚ) = (Module.finrank k L : ℚ) := by
    rw [← hcardQ]
    simp only [Rep.herbrandQuotient] at hh
    rw [hcardOne, Nat.cast_one, div_one] at hh
    exact hh
  refine ⟨hfinite, ?_⟩
  exact_mod_cast hcast

/-- The local norm quotient of a cyclic p-adic extension has cardinality at most the extension
degree. -/
theorem local_cyclic_norm_index_le
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ∧
      Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) ≤
        Module.finrank k L := by
  have h := local_cyclic_norm_index_eq (k := k) (L := L) p
  exact ⟨h.1, h.2.le⟩

/-- For a cyclic p-adic extension, the second Tate cohomology of field units is finite. -/
theorem tate_two_units_finite_cyclic
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Finite ↥(tateCohomology (galUnits k L) 2) := by
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  let e02 : tateCohomology (galUnits k L) 0 ≅
      tateCohomology (galUnits k L) 2 := by
    simpa using Rep.TateLowDegree.tatePeriodicity_int (galUnits k L) g hg 0
  let e0Q := tate_zero_units_iso_normQuotient (k := k) (L := L)
  letI : Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) :=
    (local_cyclic_norm_index_le (k := k) (L := L) p).1
  letI : Finite (Additive (kˣ ⧸
      (Units.map (Algebra.norm k : L →* k)).range)) := by
    change Finite (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range)
    infer_instance
  letI : Finite ↥(tateCohomology (galUnits k L) 0) :=
    Finite.of_injective e0Q.hom ((ModuleCat.mono_iff_injective e0Q.hom).mp inferInstance)
  exact Finite.of_injective e02.inv
    ((ModuleCat.mono_iff_injective e02.inv).mp inferInstance)

/-- For a cyclic p-adic extension, the second Tate cohomology of field units has cardinality at
most the extension degree. -/
theorem tate_two_units_card_le_cyclic
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    [IsCyclic (L ≃ₐ[k] L)] :
    Nat.card ↥(tateCohomology (galUnits k L) 2) ≤ Module.finrank k L := by
  letI : CommGroup (L ≃ₐ[k] L) := IsCyclic.commGroup
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[k] L)
  let e02 : tateCohomology (galUnits k L) 0 ≅
      tateCohomology (galUnits k L) 2 := by
    simpa using Rep.TateLowDegree.tatePeriodicity_int (galUnits k L) g hg 0
  let e0Q := tate_zero_units_iso_normQuotient (k := k) (L := L)
  calc
    Nat.card ↥(tateCohomology (galUnits k L) 2) =
        Nat.card ↥(tateCohomology (galUnits k L) 0) :=
      Nat.card_congr e02.symm.toLinearEquiv.toEquiv
    _ = Nat.card (kˣ ⧸ (Units.map (Algebra.norm k : L →* k)).range) := by
      exact (Nat.card_congr e0Q.toLinearEquiv.toEquiv).trans (by rfl)
    _ ≤ Module.finrank k L :=
      (local_cyclic_norm_index_le (k := k) (L := L) p).2

/-- For an unramified p-adic extension, restriction to any subgroup has cyclic second Tate
cohomology of order the subgroup cardinality. -/
theorem tate_two_units_cyclic_of_subgroup
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (h : IsUnramifiedLocalExt k L)
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H] :
    Nonempty (tateCohomology (Rep.res H.subtype (galUnits k L)) 2 ≅
      ModuleCat.of ℤ (ZMod (Fintype.card H))) := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  letI : ValuativeExtension k K := hExt.2
  letI : Algebra ℚ_[p] K :=
    ((algebraMap k K).comp (algebraMap ℚ_[p] k)).toAlgebra
  letI : IsScalarTower ℚ_[p] k K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap ℚ_[p] L x =
      algebraMap K L (algebraMap k K (algebraMap ℚ_[p] k x))
    rw [← IsScalarTower.algebraMap_apply k K L,
      ← IsScalarTower.algebraMap_apply ℚ_[p] k L]
  have hKL : IsUnramifiedLocalExt K L := fixedField_unramified_top h H
  let eInv := Classical.choice (inv_unramified (k := K) (L := L) p hKL)
  have hcard : Fintype.card H = Module.finrank K L := by
    calc
      Fintype.card H = Nat.card H := by simp
      _ = Nat.card (L ≃ₐ[K] L) :=
        Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← hcard] at eInv
  exact ⟨tateTwo_subgroup_fixedField_iso (k := k) (L := L) H ≪≫ eInv⟩

/-- The quotient-action second Tate cohomology is identified with that of the fixed-field
extension. -/
private noncomputable def tateTwo_quotient_fixedField_iso
    {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    (N : Subgroup (L ≃ₐ[k] L)) [N.Normal]
    [Fintype N] [Fintype ((L ≃ₐ[k] L) ⧸ N)] :
    tateCohomology ((galUnits k L).quotientToInvariants N) 2 ≅
      tateCohomology (galUnits k (IntermediateField.fixedField N)) 2 :=
  (tateCohomologyFunctor (R := ℤ) (G := (L ≃ₐ[k] L) ⧸ N) 2).mapIso
      (galUnits_quotientToInvariantsIso_fixedField N) ≪≫
    (TateCohomology.isoGroupCohomology 2).app
      (Rep.res (IsGalois.normalAutEquivQuotient N).toMonoidHom
        (galUnits k (IntermediateField.fixedField N))) ≪≫
    groupCohomology.mapIso (IsGalois.normalAutEquivQuotient N)
      (LinearEquiv.refl ℤ (Additive (IntermediateField.fixedField N)ˣ))
      (by intro g; rfl) 2 ≪≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnits k (IntermediateField.fixedField N))).symm

/-- The cardinality of a finite group annihilates its second Tate cohomology. -/
private theorem tateH2_card_nsmul_eq_zero
    {G : Type} [Group G] [Fintype G] (A : Rep ℤ G)
    (x : ↥(tateCohomology A 2)) : Fintype.card G • x = 0 := by
  let H : Subgroup G := ⊥
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  letI : Subsingleton H := by infer_instance
  have hzeroOrd : IsZero (groupCohomology (Rep.res H.subtype A) 2) := by
    simpa using isZero_groupCohomology_succ_of_subsingleton
      (Rep.res H.subtype A) 1
  have hzeroTate : IsZero (tateCohomology (Rep.res H.subtype A) 2) :=
    ((TateCohomology.isoGroupCohomology 2).app
      (Rep.res H.subtype A)).isZero_iff.mpr hzeroOrd
  have hres : tateResH2 A H x = 0 := by
    haveI : Subsingleton ↥(tateCohomology (Rep.res H.subtype A) 2) :=
      ModuleCat.subsingleton_of_isZero hzeroTate
    exact Subsingleton.elim _ _
  have hCorRes := tate_res_comp_coresH2_eq_index A H
  have hmul : tateCoresH2 A H (tateResH2 A H x) = H.index • x := by
    have hx := congrArg (fun f => f.hom x) hCorRes
    simpa [Category.assoc] using hx
  rw [hres, map_zero] at hmul
  simpa [H] using hmul.symm

/-- Simultaneous finiteness and cardinality bound for the second Tate cohomology when the Galois
group is a finite p-group. -/
private theorem tate_two_units_finite_and_card_le_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (L ≃ₐ[k] L)) :
    Finite ↥(tateCohomology (galUnits k L) 2) ∧
      Nat.card ↥(tateCohomology (galUnits k L) 2) ≤ Module.finrank k L := by
  classical
  induction hcard : Nat.card (L ≃ₐ[k] L) using Nat.strong_induction_on
      generalizing k L with
  | h n ih =>
      by_cases htriv : Subsingleton (L ≃ₐ[k] L)
      · letI : Subsingleton (L ≃ₐ[k] L) := htriv
        letI : IsCyclic (L ≃ₐ[k] L) := by infer_instance
        exact ⟨tate_two_units_finite_cyclic (k := k) (L := L) q,
          tate_two_units_card_le_cyclic (k := k) (L := L) q⟩
      · letI : Nontrivial (L ≃ₐ[k] L) := not_subsingleton_iff_nontrivial.mp htriv
        obtain ⟨N, _hNcenter, hNnormal, hNcard⟩ :=
          exists_normal_central_subgroup_card_prime hp
        letI : N.Normal := hNnormal
        letI : Fintype N := Fintype.ofFinite N
        letI : Fintype ((L ≃ₐ[k] L) ⧸ N) := Fintype.ofFinite _
        let ePrime : N ≃* Multiplicative (ZMod p) :=
          mulEquivOfPrimeCardEq hNcard (by simp)
        letI : IsCyclic N := (MulEquiv.isCyclic ePrime).mpr inferInstance
        let K := IntermediateField.fixedField N
        letI : ValuativeRel K := fixedFieldValuativeRel N
        letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField N
        have hExt := fixedField_valuativeExtension N
        letI : ValuativeExtension K L := hExt.1
        letI : ValuativeExtension k K := hExt.2
        let algQK : Algebra ℚ_[q] K :=
          Algebra.ofModule smul_mul_assoc mul_smul_comm
        letI : Algebra ℚ_[q] K := algQK
        have coe_algQK (x : ℚ_[q]) :
            ((algebraMap ℚ_[q] K x : K) : L) = algebraMap ℚ_[q] L x := by
          rw [Algebra.algebraMap_eq_smul_one]
          change x • (1 : L) = algebraMap ℚ_[q] L x
          rw [Algebra.smul_def, mul_one]
        let towerQkK : IsScalarTower ℚ_[q] k K :=
          IsScalarTower.of_algebraMap_eq fun x => by
            apply Subtype.ext
            rw [coe_algQK]
            exact IsScalarTower.algebraMap_apply ℚ_[q] k L x
        letI : IsScalarTower ℚ_[q] k K := towerQkK
        letI : IsScalarTower ℚ_[q] K L := IsScalarTower.of_algebraMap_eq fun x => by
          exact (coe_algQK x).symm
        haveI hfdQK : FiniteDimensional ℚ_[q] K := FiniteDimensional.of_injective
          ((IntermediateField.fixedField N).val.toLinearMap.restrictScalars ℚ_[q])
          (IntermediateField.fixedField N).val.injective
        letI hvalQK : ValuativeExtension ℚ_[q] K := by
          let vK := (valuation L).comap
            (IntermediateField.fixedField N).val.toRingHom
          haveI : Valuation.Compatible vK := Valuation.Compatible.ofValuation vK
          constructor
          intro a b
          rw [Valuation.Compatible.vle_iff_le (v := vK),
            Valuation.Compatible.vle_iff_le (v := valuation ℚ_[q])]
          change valuation L ((algebraMap ℚ_[q] K a : K) : L) ≤
              valuation L ((algebraMap ℚ_[q] K b : K) : L) ↔ _
          rw [coe_algQK, coe_algQK]
          rw [← Valuation.Compatible.vle_iff_le (v := valuation L),
            ← Valuation.Compatible.vle_iff_le (v := valuation ℚ_[q])]
          exact ValuativeExtension.vle_iff_vle a b
        letI : IsCyclic (L ≃ₐ[K] L) :=
          (MulEquiv.isCyclic (IntermediateField.subgroupEquivAlgEquiv N)).mp inferInstance
        have hpK : IsPGroup p (K ≃ₐ[k] K) :=
          (hp.to_quotient N).of_equiv (IsGalois.normalAutEquivQuotient N)
        have hindexpos : 0 < N.index := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_pos
        have hquotlt : Nat.card ((L ≃ₐ[k] L) ⧸ N) < n := by
          rw [← Subgroup.index_eq_card, ← hcard, ← N.card_mul_index, hNcard]
          exact lt_mul_of_one_lt_left hindexpos (Fact.out : p.Prime).one_lt
        have hsmall : Nat.card (K ≃ₐ[k] K) < n := by
          calc
            Nat.card (K ≃ₐ[k] K) = Nat.card ((L ≃ₐ[k] L) ⧸ N) :=
              Nat.card_congr (IsGalois.normalAutEquivQuotient N).symm.toEquiv
            _ < n := hquotlt
        have hrec := @ih (Nat.card (K ≃ₐ[k] K)) hsmall k K
          (inferInstance : Field k) (inferInstance : ValuativeRel k)
          (inferInstance : TopologicalSpace k) inferInstance
          K.toField (inferInstance : ValuativeRel K)
          (inferInstance : TopologicalSpace K) inferInstance
          (inferInstance : Algebra k K) (inferInstance : FiniteDimensional k K)
          (inferInstance : IsGalois k K) (inferInstance : ValuativeExtension k K)
          (inferInstance : Algebra ℚ_[q] k) algQK towerQkK hfdQK hvalQK hpK rfl
        have hcycFinite := tate_two_units_finite_cyclic
          (k := K) (L := L) q
        have hcycBound := tate_two_units_card_le_cyclic
          (k := K) (L := L) q
        let eQ := tateTwo_quotient_fixedField_iso (k := k) (L := L) N
        let eN := tateTwo_subgroup_fixedField_iso (k := k) (L := L) N
        letI : Finite ↥(tateCohomology (galUnits k K) 2) := hrec.1
        letI : Finite ↥(tateCohomology ((galUnits k L).quotientToInvariants N) 2) :=
          Finite.of_injective eQ.hom
            ((ModuleCat.mono_iff_injective eQ.hom).mp inferInstance)
        letI : Finite ↥(tateCohomology (galUnits K L) 2) := hcycFinite
        letI : Finite ↥(tateCohomology (Rep.res N.subtype (galUnits k L)) 2) :=
          Finite.of_injective eN.hom
            ((ModuleCat.mono_iff_injective eN.hom).mp inferInstance)
        have hexact : Function.Exact
            (tateInfH2 (galUnits k L) N).hom.toAddHom
            (tateResH2 (galUnits k L) N).hom.toAddHom := by
          change Function.Exact (tateInfH2 (galUnits k L) N)
            (tateResH2 (galUnits k L) N)
          exact (tateH2InfRes_units (k := k) (L := L) N).2
        have hmiddle := finite_middle_and_natCard_le_mul_of_exact
          (A := ↥(tateCohomology ((galUnits k L).quotientToInvariants N) 2))
          (B := ↥(tateCohomology (galUnits k L) 2))
          (C := ↥(tateCohomology (Rep.res N.subtype (galUnits k L)) 2))
          (tateInfH2 (galUnits k L) N).hom.toAddHom
          (tateResH2 (galUnits k L) N).hom.toAddHom
          hexact
        have hcardQ :
            Nat.card ↥(tateCohomology ((galUnits k L).quotientToInvariants N) 2) ≤
              Module.finrank k K := by
          rw [Nat.card_congr eQ.toLinearEquiv.toEquiv]
          exact hrec.2
        have hcardN :
            Nat.card ↥(tateCohomology (Rep.res N.subtype (galUnits k L)) 2) ≤
              Module.finrank K L := by
          rw [Nat.card_congr eN.toLinearEquiv.toEquiv]
          exact hcycBound
        refine ⟨hmiddle.1, hmiddle.2.trans ?_⟩
        calc
          Nat.card ↥(tateCohomology ((galUnits k L).quotientToInvariants N) 2) *
              Nat.card ↥(tateCohomology (Rep.res N.subtype (galUnits k L)) 2) ≤
              Module.finrank k K * Module.finrank K L := Nat.mul_le_mul hcardQ hcardN
          _ = Module.finrank k L := Module.finrank_mul_finrank k K L

/-- The second Tate cohomology of units is finite when the Galois group is a finite p-group. -/
theorem tate_two_units_finite_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (L ≃ₐ[k] L)) :
    Finite ↥(tateCohomology (galUnits k L) 2) :=
  (tate_two_units_finite_and_card_le_pGroup (k := k) (L := L) q hp).1

/-- When the Galois group is a finite p-group, the second Tate cohomology of units has cardinality
at most the extension degree. -/
theorem tate_two_units_card_le_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (L ≃ₐ[k] L)) :
    Nat.card ↥(tateCohomology (galUnits k L) 2) ≤ Module.finrank k L :=
  (tate_two_units_finite_and_card_le_pGroup (k := k) (L := L) q hp).2

/-- The p-group estimate transported to the restriction of field units along a p-subgroup. -/
private theorem tate_two_units_restrict_finite_and_card_le_pGroup
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
    (H : Subgroup (L ≃ₐ[k] L)) [Fintype H]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p H) :
    Finite ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) ∧
      Nat.card ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) ≤
        Nat.card H := by
  let K := IntermediateField.fixedField H
  letI : ValuativeRel K := fixedFieldValuativeRel H
  letI : IsNonarchimedeanLocalField K := fixedField_isNonarchimedeanLocalField H
  have hExt := fixedField_valuativeExtension H
  letI : ValuativeExtension K L := hExt.1
  let algQK : Algebra ℚ_[q] K := Algebra.ofModule smul_mul_assoc mul_smul_comm
  letI : Algebra ℚ_[q] K := algQK
  have coe_algQK (x : ℚ_[q]) :
      ((algebraMap ℚ_[q] K x : K) : L) = algebraMap ℚ_[q] L x := by
    rw [Algebra.algebraMap_eq_smul_one]
    change x • (1 : L) = algebraMap ℚ_[q] L x
    rw [Algebra.smul_def, mul_one]
  letI : IsScalarTower ℚ_[q] K L := IsScalarTower.of_algebraMap_eq fun x => by
    exact (coe_algQK x).symm
  have hpKL : IsPGroup p (L ≃ₐ[K] L) :=
    hp.of_equiv (IntermediateField.subgroupEquivAlgEquiv H)
  have hKL := tate_two_units_finite_and_card_le_pGroup
    (k := K) (L := L) q hpKL
  let eH := tateTwo_subgroup_fixedField_iso (k := k) (L := L) H
  letI : Finite ↥(tateCohomology (galUnits K L) 2) := hKL.1
  have hfinite : Finite ↥(tateCohomology (Rep.res H.subtype (galUnits k L)) 2) :=
    Finite.of_injective eH.hom
      ((ModuleCat.mono_iff_injective eH.hom).mp inferInstance)
  have hcard : Nat.card H = Module.finrank K L := by
    calc
      Nat.card H = Nat.card (L ≃ₐ[K] L) :=
        Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  refine ⟨hfinite, ?_⟩
  rw [Nat.card_congr eH.toLinearEquiv.toEquiv, hcard]
  exact hKL.2

/-- Simultaneous finiteness and cardinality bound for the second Tate cohomology of field units for
an arbitrary finite p-adic Galois extension. -/
private theorem tate_two_units_finite_and_card_le
    (q : ℕ) [Fact q.Prime]
    [Algebra ℚ_[q] k] [Algebra ℚ_[q] L] [IsScalarTower ℚ_[q] k L]
    [FiniteDimensional ℚ_[q] L] [ValuativeExtension ℚ_[q] L] :
    Finite ↥(tateCohomology (galUnits k L) 2) ∧
      Nat.card ↥(tateCohomology (galUnits k L) 2) ≤ Module.finrank k L := by
  let G := L ≃ₐ[k] L
  let n := Nat.card G
  have hnzero : n ≠ 0 := Nat.card_pos.ne'
  let primes := n.primeFactors
  let P (r : primes) : Sylow r.1 G :=
    letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    Classical.choice inferInstance
  letI fintypeP (r : primes) : Fintype (P r) := Fintype.ofFinite _
  let B (r : primes) :=
    ↥(tateCohomology (Rep.res (P r : Subgroup G).subtype (galUnits k L)) 2)
  have hPr (r : primes) :
      Finite (B r) ∧ Nat.card (B r) ≤ Nat.card (P r) := by
    letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    exact tate_two_units_restrict_finite_and_card_le_pGroup
      (k := k) (L := L) q (P r : Subgroup G) (P r).isPGroup'
  letI instFiniteB (r : primes) : Finite (B r) := (hPr r).1
  let Phi : ↥(tateCohomology (galUnits k L) 2) → (∀ r : primes, B r) :=
    fun x r => tateResH2 (galUnits k L) (P r : Subgroup G) x
  have hPhi : Function.Injective Phi := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hne
    have hnsmul : n • (x - y) = 0 := by
      simpa [n, G] using tateH2_card_nsmul_eq_zero (galUnits k L) (x - y)
    have hdvdn : addOrderOf (x - y) ∣ n :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsmul
    have hdne : addOrderOf (x - y) ≠ 1 := by
      intro hd
      exact hne (AddMonoid.addOrderOf_eq_one_iff.mp hd)
    obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd hdne
    have hrn : r ∣ n := hrdvd.trans hdvdn
    let s : primes := ⟨r, hrprime.mem_primeFactors hrn hnzero⟩
    letI : Fact r.Prime := ⟨hrprime⟩
    have hres : tateResH2 (galUnits k L) (P s : Subgroup G) (x - y) = 0 := by
      have hs := congrFun hxy s
      change tateResH2 (galUnits k L) (P s : Subgroup G) x =
        tateResH2 (galUnits k L) (P s : Subgroup G) y at hs
      rw [map_sub, hs, sub_self]
    have hmul : tateCoresH2 (galUnits k L) (P s : Subgroup G)
          (tateResH2 (galUnits k L) (P s : Subgroup G) (x - y)) =
        (P s : Subgroup G).index • (x - y) := by
      have hz := congrArg (fun f => f.hom (x - y))
        (tate_res_comp_coresH2_eq_index (galUnits k L) (P s : Subgroup G))
      simpa [Category.assoc] using hz
    rw [hres, map_zero] at hmul
    have hdvdindex : addOrderOf (x - y) ∣ (P s : Subgroup G).index :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul.symm
    exact (P s).not_dvd_index (hrdvd.trans hdvdindex)
  have hfinite : Finite ↥(tateCohomology (galUnits k L) 2) :=
    Finite.of_injective Phi hPhi
  letI : Finite ↥(tateCohomology (galUnits k L) 2) := hfinite
  have hcardPhi : Nat.card ↥(tateCohomology (galUnits k L) 2) ≤
      Nat.card (∀ r : primes, B r) := Nat.card_le_card_of_injective Phi hPhi
  rw [Nat.card_pi] at hcardPhi
  have hprod : (∏ r : primes, Nat.card (B r)) ≤
      ∏ r : primes, Nat.card (P r) := by
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r _ => (hPr r).2
  have hprodP : (∏ r : primes, Nat.card (P r)) = n := by
    calc
      (∏ r : primes, Nat.card (P r)) =
          ∏ r : primes, r.1 ^ n.factorization r.1 := by
        apply Finset.prod_congr rfl
        intro r _
        letI : Fact r.1.Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
        exact (P r).card_eq_multiplicity
      _ = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
        Finset.prod_attach n.primeFactors (fun r => r ^ n.factorization r)
      _ = n := (Nat.prod_primeFactors_pow_factorization hnzero).symm
  refine ⟨hfinite, hcardPhi.trans (hprod.trans ?_)⟩
  rw [hprodP]
  change Nat.card (L ≃ₐ[k] L) ≤ Module.finrank k L
  exact (IsGalois.card_aut_eq_finrank k L).le

/-- The second Tate cohomology of field units is finite for any finite p-adic Galois extension. -/
theorem tate_two_units_finite
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Finite ↥(tateCohomology (galUnits k L) 2) :=
  (tate_two_units_finite_and_card_le (k := k) (L := L) p).1

/-- For any finite p-adic Galois extension, the second Tate cohomology of field units has
cardinality at most the extension degree. -/
theorem tate_two_units_card_le
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] k L]
    [FiniteDimensional ℚ_[p] L] [ValuativeExtension ℚ_[p] L] :
    Nat.card ↥(tateCohomology (galUnits k L) 2) ≤ Module.finrank k L :=
  (tate_two_units_finite_and_card_le (k := k) (L := L) p).2

end PadicHerbrand


end

end LocalFieldBasics
