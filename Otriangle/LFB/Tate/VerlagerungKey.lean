import Otriangle.LFB.Tate.ResDimensionShift
import Otriangle.LFB.Tate.TateDeltaLowDegree
import Otriangle.LFB.Tate.Nakayama
import Otriangle.LFB.Tate.NakayamaGenerator

/-!
# The Verlagerung key identity in degree minus one

The heart of the transfer wave (T3 route A): on the augmentation ideal `I_G`, the explicit
degree −1 restriction sends the basic cycle `single g − single 1` to the transfer-factor
cycle `∑_q (single κ_q⁻¹ − single 1)` modulo `H`-coinvariant relations, where
`κ_q = tateHm1ResFactor H g q` is the transversal correction factor.

The computation is the factorisation `q.out⁻¹ · g = κ_q⁻¹ · (g⁻¹•q).out⁻¹` term by term:
the difference of the two cycles collects into `∑_q (ρ(κ_q⁻¹) z_q − z_q)` with
`z_q = single (g⁻¹•q).out⁻¹ − single 1 ∈ I_G`, which is a sum of coinvariant relations,
plus a telescoping sum that vanishes under the reindexing `q ↦ g⁻¹•q`.

Passing to `Ĥ⁻¹` this identifies the δ-conjugated restriction with the group-theoretic
transfer (Verlagerung); the comparison with `MonoidHom.transfer` is the next layer.

## Main results

* `LocalFieldBasics.augmentationCycle`, `LocalFieldBasics.transferFactorCycle`: the two cycles.
* `LocalFieldBasics.tateHm1ResAux_augmentationCycle_sub_mem`: the key congruence.
* `LocalFieldBasics.tateHm1ResKer_augmentationCycle_π`: the same identity at the level of
  `tateHm1π` classes (with the two norm-kernel facts `augmentationCycle_norm`,
  `transferFactorCycle_norm`).
* `LocalFieldBasics.transfer_eq_prod_tateHm1ResFactor_inv`: the group-theoretic transfer
  along the `Quotient.out` transversal is exactly the product of the `κ_q⁻¹`.
* `LocalFieldBasics.augmentation_delta_raw_generator_v3`: the connecting map of the
  augmentation sequence sends the raw degree −2 generator (coefficient −1) at `g` to the
  class of `single g − single 1`.
* `LocalFieldBasics.res_augmentation_delta_raw_generator`: the subgroup-side analogue
  along the restricted sequence, for generators `k ∈ H`.
* `LocalFieldBasics.tateMap_raw_minusTwo` / `LocalFieldBasics.raw_minusTwo_neg`:
  transport of raw degree −2 classes along coefficient maps and sign flips (the bridge
  towards the `ULift ℤ` abelianization coordinates of `Nakayama.lean`).
* `LocalFieldBasics.tateHm1Res_delta_transfer`: **the final identification** — in the
  abelianization coordinates of `tateMinusTwoTrivialIsoAbelianization` (transported along
  the `ULift` bridges), the δ-conjugated degree −1 restriction is the group-theoretic
  transfer `MonoidHom.transfer` (Verlagerung).
* `LocalFieldBasics.tateHm1Res_delta_generator`: the assembled diagonal — the explicit
  degree −1 restriction sends the `δ`-image of the degree −2 generator at `g` to the sum
  of the `δ`-images of the transfer factors `κ_q⁻¹`.  In abelianization coordinates this
  says exactly that the dimension-shifted restriction is the Verlagerung.
-/

open CategoryTheory CategoryTheory.Limits Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

universe u

section GenericCoefficients

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]

variable (R) in
/-- 増大イデアルの基本サイクル `single g − single 1`。 -/
def augmentationCycle (g : G) : augmentationIdealRep R G :=
  ⟨MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (1 : R), by
    rw [LinearMap.mem_ker, map_sub, augmentationLinearMap_single,
      augmentationLinearMap_single, sub_self]⟩

variable (R) in
/-- transfer 因子サイクル `∑_q (single κ_q⁻¹ − single 1)`（`κ_q = tateHm1ResFactor`）。 -/
def transferFactorCycle (g : G) : augmentationIdealRep R G :=
  ∑ q : G ⧸ H, augmentationCycle R (((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)

omit [Fintype G] [Fintype ↥H] in
/-- **Ver-key（coinvariants レベル）**: transversal 和で送った基本サイクルと
transfer 因子サイクルの差は H-係数関係式に落ちる。 -/
theorem tateHm1ResAux_augmentationCycle_sub_mem (g : G) :
    tateHm1ResAux (augmentationIdealRep R G) H (augmentationCycle R g) -
        transferFactorCycle R H g ∈
      Representation.Coinvariants.ker
        (Rep.res H.subtype (augmentationIdealRep R G)).ρ := by
  classical
  have hval_aux : ((tateHm1ResAux (augmentationIdealRep R G) H
      (augmentationCycle R g)).1 : MonoidAlgebra R G) =
      ∑ q : G ⧸ H,
        (MonoidAlgebra.single (q.out⁻¹ * g) (1 : R) -
          MonoidAlgebra.single (q.out⁻¹ : G) (1 : R)) := by
    rw [tateHm1ResAux_apply]
    rw [show (((∑ q : G ⧸ H, (augmentationIdealRep R G).ρ q.out⁻¹
        (augmentationCycle R g)).1) : MonoidAlgebra R G) =
        ∑ q : G ⧸ H, (((augmentationIdealRep R G).ρ q.out⁻¹
          (augmentationCycle R g)).1 : MonoidAlgebra R G) from
      map_sum (LinearMap.ker (augmentationLinearMap R G)).subtype _ _]
    refine Finset.sum_congr rfl fun q _ => ?_
    show ((Rep.leftRegular R G).ρ q.out⁻¹)
        (MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (1 : R)) = _
    rw [map_sub]
    show Representation.ofMulAction R G G q.out⁻¹ (MonoidAlgebra.single g 1) -
      Representation.ofMulAction R G G q.out⁻¹ (MonoidAlgebra.single 1 1) = _
    rw [Representation.ofMulAction_single, Representation.ofMulAction_single]
    simp [smul_eq_mul]
  have hval_tfc : ((transferFactorCycle R H g).1 : MonoidAlgebra R G) =
      ∑ q : G ⧸ H,
        (MonoidAlgebra.single ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G))
          (1 : R) - MonoidAlgebra.single 1 (1 : R)) := by
    rw [transferFactorCycle]
    rw [show (((∑ q : G ⧸ H, augmentationCycle R
        ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G))).1) : MonoidAlgebra R G) =
        ∑ q : G ⧸ H, ((augmentationCycle R
          ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G))).1 : MonoidAlgebra R G) from
      map_sum (LinearMap.ker (augmentationLinearMap R G)).subtype _ _]
    rfl
  have heq : tateHm1ResAux (augmentationIdealRep R G) H (augmentationCycle R g) -
      transferFactorCycle R H g =
      ∑ q : G ⧸ H,
        ((Rep.res H.subtype (augmentationIdealRep R G)).ρ
            ((tateHm1ResFactor H g q)⁻¹)
            (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) -
          augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) := by
    apply Subtype.ext
    rw [show ((tateHm1ResAux (augmentationIdealRep R G) H
        (augmentationCycle R g) - transferFactorCycle R H g).1 :
          MonoidAlgebra R G) =
        (tateHm1ResAux (augmentationIdealRep R G) H
          (augmentationCycle R g)).1 - (transferFactorCycle R H g).1 from rfl]
    rw [hval_aux, hval_tfc]
    rw [show (((∑ q : G ⧸ H,
        ((Rep.res H.subtype (augmentationIdealRep R G)).ρ
            ((tateHm1ResFactor H g q)⁻¹)
            (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) -
          augmentationCycle R (((g⁻¹ • q).out⁻¹ : G)))).1) : MonoidAlgebra R G) =
        ∑ q : G ⧸ H,
          (((Rep.res H.subtype (augmentationIdealRep R G)).ρ
              ((tateHm1ResFactor H g q)⁻¹)
              (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) -
            augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))).1 :
              MonoidAlgebra R G) from
      map_sum (LinearMap.ker (augmentationLinearMap R G)).subtype _ _]
    have hterm : ∀ q : G ⧸ H,
        (((Rep.res H.subtype (augmentationIdealRep R G)).ρ
            ((tateHm1ResFactor H g q)⁻¹)
            (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) -
          augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))).1 :
            MonoidAlgebra R G) =
        (MonoidAlgebra.single (q.out⁻¹ * g) (1 : R) -
          MonoidAlgebra.single ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G))
            (1 : R)) -
        (MonoidAlgebra.single ((g⁻¹ • q).out⁻¹ : G) (1 : R) -
          MonoidAlgebra.single 1 (1 : R)) := by
      intro q
      rw [show (((Rep.res H.subtype (augmentationIdealRep R G)).ρ
          ((tateHm1ResFactor H g q)⁻¹)
          (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))) -
        augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))).1 : MonoidAlgebra R G) =
        ((Rep.res H.subtype (augmentationIdealRep R G)).ρ
          ((tateHm1ResFactor H g q)⁻¹)
          (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G)))).1 -
        (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G))).1 from rfl]
      have hact : (((Rep.res H.subtype (augmentationIdealRep R G)).ρ
          ((tateHm1ResFactor H g q)⁻¹)
          (augmentationCycle R (((g⁻¹ • q).out⁻¹ : G)))).1 :
            MonoidAlgebra R G) =
          MonoidAlgebra.single (q.out⁻¹ * g) (1 : R) -
            MonoidAlgebra.single ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G))
              (1 : R) := by
        show ((Rep.leftRegular R G).ρ ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)))
            (MonoidAlgebra.single ((g⁻¹ • q).out⁻¹ : G) (1 : R) -
              MonoidAlgebra.single 1 (1 : R)) = _
        rw [map_sub]
        show Representation.ofMulAction R G G _ (MonoidAlgebra.single _ 1) -
          Representation.ofMulAction R G G _ (MonoidAlgebra.single 1 1) = _
        rw [Representation.ofMulAction_single, Representation.ofMulAction_single]
        rw [smul_eq_mul, smul_eq_mul, mul_one, InvMemClass.coe_inv,
          tateHm1ResFactor_inv_eq]
      rw [hact]
      rfl
    simp_rw [hterm]
    have hre : (∑ q : G ⧸ H, MonoidAlgebra.single ((g⁻¹ • q).out⁻¹ : G) (1 : R)) =
        ∑ q : G ⧸ H, MonoidAlgebra.single (q.out⁻¹ : G) (1 : R) :=
      Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H))
        (fun q : G ⧸ H => MonoidAlgebra.single (q.out⁻¹ : G) (1 : R))
    simp_rw [Finset.sum_sub_distrib]
    rw [hre]
    abel
  rw [heq]
  exact Submodule.sum_mem _ fun q _ =>
    Representation.Coinvariants.sub_mem_ker _ _

/-- coinvariants 関係式はノルムで消える（汎用）。 -/
lemma norm_eq_zero_of_mem_coinvariantsKer {K : Type u} [Group K] [Fintype K]
    (A : Rep R K) {x : A}
    (hx : x ∈ Representation.Coinvariants.ker A.ρ) :
    Representation.norm A.ρ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨⟨k, y⟩, rfl⟩ := hz
      rw [map_sub, Representation.norm_self_apply, sub_self]
  | zero => rw [map_zero]
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

omit [Fintype (G ⧸ H)] [Fintype ↥H] in
/-- 基本サイクルは G-ノルムの核に入る。 -/
lemma augmentationCycle_norm (g : G) :
    Representation.norm (augmentationIdealRep R G).ρ
      (augmentationCycle R g) = 0 := by
  apply Subtype.ext
  rw [show ((Representation.norm (augmentationIdealRep R G).ρ
      (augmentationCycle R g)).1 : MonoidAlgebra R G) =
      Representation.norm (Rep.leftRegular R G).ρ
        ((augmentationCycle R g).1) from by
    rw [Representation.norm, Representation.norm]
    rw [show (((∑ k : G, (augmentationIdealRep R G).ρ k)
        (augmentationCycle R g)).1 : MonoidAlgebra R G) =
        ∑ k : G, (((augmentationIdealRep R G).ρ k
          (augmentationCycle R g)).1 : MonoidAlgebra R G) from by
      rw [LinearMap.coe_sum, Finset.sum_apply]
      exact map_sum (LinearMap.ker (augmentationLinearMap R G)).subtype _ _]
    rw [LinearMap.coe_sum, Finset.sum_apply]
    rfl]
  show Representation.norm (Rep.leftRegular R G).ρ
      (MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (1 : R)) = _
  rw [map_sub]
  have hsingle : ∀ a : G, Representation.norm (Rep.leftRegular R G).ρ
      (MonoidAlgebra.single a (1 : R)) =
      ∑ k : G, MonoidAlgebra.single (k * a) (1 : R) := by
    intro a
    rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    show Representation.ofMulAction R G G k (MonoidAlgebra.single a 1) = _
    rw [Representation.ofMulAction_single, smul_eq_mul]
  rw [hsingle, hsingle]
  rw [show (∑ k : G, MonoidAlgebra.single (k * g) (1 : R)) =
      ∑ k : G, MonoidAlgebra.single (k * 1) (1 : R) from by
    simp_rw [mul_one]
    exact Equiv.sum_comp (Equiv.mulRight g)
      (fun k => MonoidAlgebra.single k (1 : R))]
  rw [sub_self]
  rfl

/-- transfer 因子サイクルは H-ノルムの核に入る。 -/
lemma transferFactorCycle_norm (g : G) :
    Representation.norm (Rep.res H.subtype (augmentationIdealRep R G)).ρ
      (transferFactorCycle R H g) = 0 := by
  have hdiff := tateHm1ResAux_augmentationCycle_sub_mem (R := R) H g
  have h1 : Representation.norm
      (Rep.res H.subtype (augmentationIdealRep R G)).ρ
      (tateHm1ResAux (augmentationIdealRep R G) H (augmentationCycle R g) -
        transferFactorCycle R H g) = 0 :=
    norm_eq_zero_of_mem_coinvariantsKer _ hdiff
  have h2 : Representation.norm
      (Rep.res H.subtype (augmentationIdealRep R G)).ρ
      (tateHm1ResAux (augmentationIdealRep R G) H (augmentationCycle R g)) = 0 := by
    rw [norm_tateHm1ResAux, augmentationCycle_norm]
  rw [map_sub, h2, zero_sub, neg_eq_zero] at h1
  exact h1

/-- **Ver-key（π-レベル）**: 度 −1 の具体 restriction は基本サイクルの類を
transfer 因子サイクルの類に送る。 -/
theorem tateHm1ResKer_augmentationCycle_π (g : G) :
    tateHm1π (Rep.res H.subtype (augmentationIdealRep R G))
      (tateHm1ResKer (augmentationIdealRep R G) H
        ⟨augmentationCycle R g, augmentationCycle_norm g⟩) =
    tateHm1π (Rep.res H.subtype (augmentationIdealRep R G))
      ⟨transferFactorCycle R H g, transferFactorCycle_norm H g⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  refine (tateHm1π_eq_zero_iff _ _).2 ?_
  rw [show LinearMap.range (ModuleCat.Hom.hom
      (shortComplexHm1 (Rep.res H.subtype (augmentationIdealRep R G))).f) =
      Representation.Coinvariants.ker
        (Rep.res H.subtype (augmentationIdealRep R G)).ρ from
    tateHm1_range_eq_coinvariantsKer _]
  exact tateHm1ResAux_augmentationCycle_sub_mem H g

section TransferComparison

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype ↥H] in
/-- `Quotient.out` による標準 left transversal。 -/
def outTransversal : H.LeftTransversal :=
  ⟨Set.range Quotient.out, Subgroup.isComplement_range_left Quotient.out_eq'⟩

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype ↥H] in
/-- 標準 transversal の代表は `Quotient.out`。 -/
lemma outTransversal_repr (q : G ⧸ H) :
    (((outTransversal H).2.leftQuotientEquiv q) : G) = q.out :=
  Subgroup.IsComplement.leftQuotientEquiv_apply Quotient.out_eq' q

omit [Fintype G] [Fintype ↥H] in
/-- **transfer 突合せ**: 群論的 transfer は `tateHm1ResFactor` の逆元の積。 -/
theorem transfer_eq_prod_tateHm1ResFactor_inv {A : Type u} [CommGroup A]
    [H.FiniteIndex] (ϕ : ↥H →* A) (g : G) :
    MonoidHom.transfer ϕ g = ∏ q : G ⧸ H, ϕ ((tateHm1ResFactor H g q)⁻¹) := by
  classical
  rw [MonoidHom.transfer_def ϕ (outTransversal H) g]
  unfold Subgroup.leftTransversals.diff
  rw [show H.fintypeQuotientOfFiniteIndex = (inferInstance : Fintype (G ⧸ H)) from
    Subsingleton.elim _ _]
  refine Finset.prod_congr rfl fun q _ => ?_
  congr 1
  apply Subtype.ext
  show (((outTransversal H).2.leftQuotientEquiv q : G))⁻¹ *
      ((g • outTransversal H).2.leftQuotientEquiv q : G) =
    (((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, outTransversal_repr,
    outTransversal_repr]
  rw [InvMemClass.coe_inv]
  show q.out⁻¹ * (g • (g⁻¹ • q).out) =
    (((g⁻¹ • q).out)⁻¹ * (g⁻¹ * q.out))⁻¹
  rw [smul_eq_mul]
  group

end TransferComparison

end GenericCoefficients

section GenericDeltaEvaluation

/-!
The connecting-morphism evaluations below are stated over an arbitrary commutative coefficient
ring in an arbitrary universe; instantiating `R := ℤ` at `Type 0` recovers the former integral
statements.  The `ULift` bridge into the abelianization coordinates of
`tateMinusTwoTrivialIsoAbelianization` is genuinely integral and follows in its own section.
-/

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]

section DeltaEvaluation

open groupHomology

/-- **δ(-2) の生成元評価**: 増大 SES の接続射は度 −2 の raw 生成元（係数 −1）を
`[single g − single 1]` の類に送る。 -/
theorem augmentation_delta_raw_generator_v3 (g : G) :
    TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-1))) (-1) (by simp)
            (by
              change (inhomogeneousChains (Rep.trivial R G R)).d 1 0
                  ((chainsIso₁ (Rep.trivial R G R)).inv
                    (Finsupp.single g (-1))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
                eq_d₁₀_comp_inv]
              simp))) =
      Rep.TateLowDegree.tateHm1π (augmentationIdealRep R G)
        ⟨augmentationCycle R g, augmentationCycle_norm g⟩ := by
  classical
  let z₃ := (chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (-1))
  let z₂ := (chainsIso₁ (Rep.leftRegular R G)).inv
    (Finsupp.single g (-MonoidAlgebra.single g 1))
  have hz₃ : ConcreteCategory.hom
      ((tateComplex (Rep.trivial R G R)).d (-2) (-1)) z₃ = 0 := by
    change (inhomogeneousChains (Rep.trivial R G R)).d 1 0
        ((chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (-1))) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
    simp
  have hz₂ : ConcreteCategory.hom
      ((tateComplex.map (augmentationShortComplex R G).g).f (-2)) z₂ = z₃ := by
    change (chainsMap (MonoidHom.id G) (augmentationShortComplex R G).g).f 1
        ((chainsIso₁ (Rep.leftRegular R G)).inv
          (Finsupp.single g (-MonoidAlgebra.single g 1))) =
      (chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (-1))
    refine Finsupp.ext fun x => ?_
    by_cases hx : x 0 = g
    · simp [chainsIso₁, augmentationShortComplex, hx]
      show augmentationLinearMap R G (MonoidAlgebra.single g 1) = 1
      rw [augmentationLinearMap_single]
    · simp [chainsIso₁, augmentationShortComplex, hx]
  have hd : ((augmentationCycle R g).1 : MonoidAlgebra R G) =
      -(groupHomology.d₁₀ (Rep.leftRegular R G)
        (Finsupp.single g (MonoidAlgebra.single g 1))) := by
    rw [groupHomology.d₁₀_single]
    rw [show (Rep.leftRegular R G).ρ g⁻¹ (MonoidAlgebra.single g 1) =
        MonoidAlgebra.single 1 (1 : R) from by
      show Representation.ofMulAction R G G g⁻¹ (MonoidAlgebra.single g 1) = _
      rw [Representation.ofMulAction_single]
      simp]
    show MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 1 = _
    abel
  have hz₁ : ConcreteCategory.hom
      ((tateComplex.map (augmentationShortComplex R G).f).f (-1))
        (ConcreteCategory.hom
          (chainsIso₀ (augmentationIdealRep R G)).inv
          (augmentationCycle R g)) =
      ConcreteCategory.hom
        ((tateComplex (Rep.leftRegular R G)).d (-2) (-1)) z₂ := by
    change (chainsMap (MonoidHom.id G) (augmentationShortComplex R G).f).f 0
        ((chainsIso₀ (augmentationIdealRep R G)).inv (augmentationCycle R g)) =
      (inhomogeneousChains (Rep.leftRegular R G)).d 1 0
        ((chainsIso₁ (Rep.leftRegular R G)).inv
          (Finsupp.single g (-MonoidAlgebra.single g 1)))
    refine Finsupp.ext fun x => ?_
    conv_rhs =>
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
    simp [chainsIso₀, augmentationShortComplex]
    rw [show ((augmentationIdealIncl R G).hom (augmentationCycle R g) :
          MonoidAlgebra R G) =
        ((augmentationCycle R g).1 : MonoidAlgebra R G) from rfl, hd]
    simp
  exact Rep.TateLowDegree.tateDeltaHm2Hm1_raw_apply_stable
    (augmentationShortComplex_shortExact R G) z₃ hz₃ z₂ hz₂
      (augmentationCycle R g) hz₁ (augmentationCycle_norm g)

omit [Fintype G] [Fintype (G ⧸ H)] in
/-- H の元の基本サイクルは H-ノルムの核に入る。 -/
lemma augmentationCycle_res_norm (k : ↥H) :
    Representation.norm (Rep.res H.subtype (augmentationIdealRep R G)).ρ
      (augmentationCycle R ((k : G))) = 0 := by
  apply Subtype.ext
  rw [show ((Representation.norm (Rep.res H.subtype (augmentationIdealRep R G)).ρ
      (augmentationCycle R ((k : G)))).1 : MonoidAlgebra R G) =
      ∑ h : ↥H, ((Rep.leftRegular R G).ρ ((h : G)))
        ((augmentationCycle R ((k : G))).1) from by
    rw [Representation.norm]
    rw [show (((∑ h : ↥H, (Rep.res H.subtype (augmentationIdealRep R G)).ρ h)
        (augmentationCycle R ((k : G)))).1 : MonoidAlgebra R G) =
        ∑ h : ↥H, (((Rep.res H.subtype (augmentationIdealRep R G)).ρ h
          (augmentationCycle R ((k : G)))).1 : MonoidAlgebra R G) from by
      rw [LinearMap.coe_sum, Finset.sum_apply]
      exact map_sum (LinearMap.ker (augmentationLinearMap R G)).subtype _ _]
    rfl]
  have hterm : ∀ h : ↥H, ((Rep.leftRegular R G).ρ ((h : G)))
      ((augmentationCycle R ((k : G))).1) =
      MonoidAlgebra.single ((h : G) * (k : G)) (1 : R) -
        MonoidAlgebra.single ((h : G)) (1 : R) := by
    intro h
    show ((Rep.leftRegular R G).ρ ((h : G)))
      (MonoidAlgebra.single ((k : G)) (1 : R) -
        MonoidAlgebra.single 1 (1 : R)) = _
    rw [map_sub]
    show Representation.ofMulAction R G G _ (MonoidAlgebra.single _ 1) -
      Representation.ofMulAction R G G _ (MonoidAlgebra.single 1 1) = _
    rw [Representation.ofMulAction_single, Representation.ofMulAction_single]
    simp [smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  rw [show (∑ h : ↥H, MonoidAlgebra.single ((h : G) * (k : G)) (1 : R)) =
      ∑ h : ↥H, MonoidAlgebra.single ((h : G)) (1 : R) from by
    have := Equiv.sum_comp (Equiv.mulRight k)
      (fun h : ↥H => MonoidAlgebra.single ((h : G)) (1 : R))
    rw [← this]
    rfl]
  rw [sub_self]
  rfl

omit [Fintype G] [Fintype (G ⧸ H)] in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **H 側の δ(-2) 生成元評価**: res された増大 SES の接続射は H の元 `k` の
raw 生成元を `[single k − single 1]` の類に送る。 -/
theorem res_augmentation_delta_raw_generator (k : ↥H) :
    TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
        ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
          ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
            (i := -2)
            ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
              (Finsupp.single k (-1 : R))) (-1) (by simp)
            (by
              change (inhomogeneousChains
                  (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
                  ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
                    (Finsupp.single k (-1 : R))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
                eq_d₁₀_comp_inv]
              rw [ModuleCat.hom_comp, LinearMap.comp_apply]
              rw [show (ModuleCat.Hom.hom (groupHomology.d₁₀
                  (Rep.res H.subtype (Rep.trivial R G R))))
                  (Finsupp.single k (-1 : R)) = 0 from by
                rw [d₁₀_single]
                show (-1 : R) - (-1) = 0
                simp]
              simp))) =
      Rep.TateLowDegree.tateHm1π
        (Rep.res H.subtype (augmentationIdealRep R G))
        ⟨augmentationCycle R ((k : G)), augmentationCycle_res_norm H k⟩ := by
  classical
  let z₃ := (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
    (Finsupp.single k (-1 : R))
  let z₂ := (chainsIso₁ (Rep.res H.subtype (Rep.leftRegular R G))).inv
    (Finsupp.single k (-MonoidAlgebra.single ((k : G)) 1))
  have hz₃ : ConcreteCategory.hom
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1))
        z₃ = 0 := by
    change (inhomogeneousChains (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (-1 : R))) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show (ModuleCat.Hom.hom (groupHomology.d₁₀
        (Rep.res H.subtype (Rep.trivial R G R))))
        (Finsupp.single k (-1 : R)) = 0 from by
      rw [d₁₀_single]
      show (-1 : R) - (-1) = 0
      simp]
    simp
  have hz₂ : ConcreteCategory.hom
      ((tateComplex.map
        ((Rep.resFunctor H.subtype).map (augmentationHom R G))).f (-2))
          z₂ = z₃ := by
    change (chainsMap (MonoidHom.id ↥H)
        ((Rep.resFunctor H.subtype).map (augmentationHom R G))).f 1
        ((chainsIso₁ (Rep.res H.subtype (Rep.leftRegular R G))).inv
          (Finsupp.single k (-MonoidAlgebra.single ((k : G)) 1))) =
      (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k (-1 : R))
    refine Finsupp.ext fun x => ?_
    by_cases hx : x 0 = k
    · simp [chainsIso₁, hx]
      show augmentationLinearMap R G (MonoidAlgebra.single ((k : G)) 1) = 1
      rw [augmentationLinearMap_single]
    · simp [chainsIso₁, hx]
  have hd : ((augmentationCycle R ((k : G))).1 : MonoidAlgebra R G) =
      -(groupHomology.d₁₀ (Rep.res H.subtype (Rep.leftRegular R G))
        (Finsupp.single k (MonoidAlgebra.single ((k : G)) 1))) := by
    rw [groupHomology.d₁₀_single]
    rw [show (Rep.res H.subtype (Rep.leftRegular R G)).ρ k⁻¹
        (MonoidAlgebra.single ((k : G)) 1) =
        MonoidAlgebra.single 1 (1 : R) from by
      show Representation.ofMulAction R G G (((k⁻¹ : ↥H) : G))
        (MonoidAlgebra.single ((k : G)) 1) = _
      rw [Representation.ofMulAction_single]
      simp]
    show MonoidAlgebra.single ((k : G)) (1 : R) - MonoidAlgebra.single 1 1 = _
    abel
  have hz₁ : ConcreteCategory.hom
      ((tateComplex.map
        ((Rep.resFunctor H.subtype).map (augmentationIdealIncl R G))).f (-1))
        (ConcreteCategory.hom
          (chainsIso₀ (Rep.res H.subtype (augmentationIdealRep R G))).inv
          (augmentationCycle R ((k : G)))) =
      ConcreteCategory.hom
        ((tateComplex (Rep.res H.subtype (Rep.leftRegular R G))).d (-2) (-1))
          z₂ := by
    change (chainsMap (MonoidHom.id ↥H)
        ((Rep.resFunctor H.subtype).map (augmentationIdealIncl R G))).f 0
        ((chainsIso₀ (Rep.res H.subtype (augmentationIdealRep R G))).inv
          (augmentationCycle R ((k : G)))) =
      (inhomogeneousChains (Rep.res H.subtype (Rep.leftRegular R G))).d 1 0
        ((chainsIso₁ (Rep.res H.subtype (Rep.leftRegular R G))).inv
          (Finsupp.single k (-MonoidAlgebra.single ((k : G)) 1)))
    refine Finsupp.ext fun x => ?_
    conv_rhs =>
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
    simp [chainsIso₀]
    rw [show ((augmentationIdealIncl R G).hom
          (augmentationCycle R ((k : G))) : MonoidAlgebra R G) =
        ((augmentationCycle R ((k : G))).1 : MonoidAlgebra R G) from rfl, hd]
    simp
  exact Rep.TateLowDegree.tateDeltaHm2Hm1_raw_apply_stable
    (resAugmentationShortComplex_shortExact (H := H) (R := R)) z₃ hz₃ z₂ hz₂
      (augmentationCycle R ((k : G))) hz₁ (augmentationCycle_res_norm H k)

/-- transfer 因子サイクルの類は κ-因子ごとの基本サイクル類の和。 -/
lemma transferFactorCycle_π_sum (g : G) :
    Rep.TateLowDegree.tateHm1π (Rep.res H.subtype (augmentationIdealRep R G))
      ⟨transferFactorCycle R H g, transferFactorCycle_norm H g⟩ =
    ∑ q : G ⧸ H,
      Rep.TateLowDegree.tateHm1π (Rep.res H.subtype (augmentationIdealRep R G))
        ⟨augmentationCycle R ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)),
          augmentationCycle_res_norm H ((tateHm1ResFactor H g q)⁻¹)⟩ := by
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  rw [show ((∑ q : G ⧸ H,
      (⟨augmentationCycle R ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)),
        augmentationCycle_res_norm H ((tateHm1ResFactor H g q)⁻¹)⟩ :
        LinearMap.ker (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexHm1
          (Rep.res H.subtype (augmentationIdealRep R G))).g))).1 :
        ↑(augmentationIdealRep R G)) =
      ∑ q : G ⧸ H, augmentationCycle R
        ((((tateHm1ResFactor H g q)⁻¹ : ↥H) : G)) from
    map_sum (LinearMap.ker (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexHm1
      (Rep.res H.subtype (augmentationIdealRep R G))).g)).subtype _ _]
  rfl

/-- **(♦) raw 対角線**: 度 −1 の具体 restriction は G 側 δ の生成元像を
κ-因子ごとの H 側 δ の生成元像の和に送る。 -/
theorem tateHm1Res_delta_generator (g : G) :
    tateHm1Res (augmentationIdealRep R G) H
      (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-1))) (-1) (by simp)
            (by
              change (inhomogeneousChains (Rep.trivial R G R)).d 1 0
                  ((chainsIso₁ (Rep.trivial R G R)).inv
                    (Finsupp.single g (-1))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
                eq_d₁₀_comp_inv]
              simp)))) =
    ∑ q : G ⧸ H,
      TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
        ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
          ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
            (i := -2)
            ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
              (Finsupp.single ((tateHm1ResFactor H g q)⁻¹) (-1 : R)))
            (-1) (by simp)
            (by
              change (inhomogeneousChains
                  (Rep.res H.subtype (Rep.trivial R G R))).d 1 0
                  ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
                    (Finsupp.single ((tateHm1ResFactor H g q)⁻¹)
                      (-1 : R))) = 0
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
                eq_d₁₀_comp_inv]
              rw [ModuleCat.hom_comp, LinearMap.comp_apply]
              rw [show (ModuleCat.Hom.hom (groupHomology.d₁₀
                  (Rep.res H.subtype (Rep.trivial R G R))))
                  (Finsupp.single ((tateHm1ResFactor H g q)⁻¹)
                    (-1 : R)) = 0 from by
                rw [d₁₀_single]
                show (-1 : R) - (-1) = 0
                simp]
              simp))) := by
  rw [augmentation_delta_raw_generator_v3, tateHm1Res_π,
    tateHm1ResKer_augmentationCycle_π, transferFactorCycle_π_sum]
  exact Finset.sum_congr rfl fun q _ =>
    (res_augmentation_delta_raw_generator H ((tateHm1ResFactor H g q)⁻¹)).symm

/-- Tate 係数写像は raw 度 −2 類を chains 写像で運ぶ（汎用輸送）。 -/
lemma tateMap_raw_minusTwo {M N : Rep R G} (φ : M ⟶ N)
    (z : ↑((forget₂ (ModuleCat R) Ab).obj ((tateComplex M).X (-2))))
    (hz : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex M).d (-2) (-1))) z = 0)
    (hz' : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex N).d (-2) (-1)))
      (((forget₂ (ModuleCat R) Ab).map ((tateComplex.map φ).f (-2))) z) = 0) :
    ConcreteCategory.hom ((tateCohomologyFunctor (-2)).map φ)
      ((tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz)) =
      (tateComplex N).homologyπ (-2)
        ((tateComplex N).cyclesMk (i := -2)
          (((forget₂ (ModuleCat R) Ab).map ((tateComplex.map φ).f (-2))) z)
          (-1) (by simp) hz') := by
  change ConcreteCategory.hom
      (HomologicalComplex.homologyMap (tateComplex.map φ) (-2)) _ = _
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (Preadditive.mono_iff_injective
    ((tateComplex N).iCycles (-2))).1 inferInstance
  have h1 : ((forget₂ (ModuleCat R) Ab).map ((tateComplex N).iCycles (-2)))
      ((ConcreteCategory.hom
        (HomologicalComplex.cyclesMap (tateComplex.map φ) (-2)))
        ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz)) =
      ((forget₂ (ModuleCat R) Ab).map ((tateComplex.map φ).f (-2)))
        (((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
          ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz)) := by
    have := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (tateComplex.map φ) (-2))
      ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz)
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  rw [h1]
  have h2 : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
      ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz) = z :=
    (tateComplex M).i_cyclesMk _ _ _ _
  have h3 : ((forget₂ (ModuleCat R) Ab).map ((tateComplex N).iCycles (-2)))
      ((tateComplex N).cyclesMk (i := -2)
        (((forget₂ (ModuleCat R) Ab).map ((tateComplex.map φ).f (-2))) z)
        (-1) (by simp) hz') =
      ((forget₂ (ModuleCat R) Ab).map ((tateComplex.map φ).f (-2))) z :=
    (tateComplex N).i_cyclesMk _ _ _ _
  rw [h2, h3]

/-- raw 度 −2 類は係数の符号反転で類が反転する。 -/
lemma raw_minusTwo_neg (M : Rep R G)
    (z : ↑((forget₂ (ModuleCat R) Ab).obj ((tateComplex M).X (-2))))
    (hz : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex M).d (-2) (-1))) z = 0)
    (hzneg : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex M).d (-2) (-1))) (-z) = 0) :
    (tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2) (-z) (-1) (by simp) hzneg) =
      -((tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz)) := by
  rw [← map_neg]
  congr 1
  apply (Preadditive.mono_iff_injective
    ((tateComplex M).iCycles (-2))).1 inferInstance
  have hL : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
      ((tateComplex M).cyclesMk (i := -2) (-z) (-1) (by simp) hzneg) = -z :=
    (tateComplex M).i_cyclesMk _ _ _ _
  have hR : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
      ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz) = z :=
    (tateComplex M).i_cyclesMk _ _ _ _
  rw [map_neg, hL, hR]

end DeltaEvaluation

end GenericDeltaEvaluation
section GeneralULiftBridge

/-!
The `ULift` bridge transports the connecting-morphism values into the abelianization coordinates
of `tateMinusTwoTrivialIsoAbelianizationGeneral`.  It is stated for `{R G : Type u}` over a
coefficient ring which, where the abelianization coordinates are involved, is additionally an
`IsIntegerRing`; instantiating `R := ℤ` at `u = 0` recovers the former integral statements.
-/

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

section DeltaEvaluation

open groupHomology

section ULiftBridge

/-- ULift 橋: `trivial (ULift R) → trivial R`（符号なし）。 -/
def trivULiftToIntHom (R : Type u) [CommRing R] (G : Type u) [Group G] :
    Rep.trivial R G (ULift.{u} R) ⟶ Rep.trivial R G R :=
  Rep.ofHom ⟨ULift.moduleEquiv.toLinearMap, by
    intro g
    rfl⟩

variable (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]

/-- H 側 ULift 橋: `trivial R ↥H (ULift R) → res (trivial R G R)`。 -/
def resTrivULiftToIntHom :
    Rep.trivial R ↥H (ULift.{u} R) ⟶
      Rep.res H.subtype (Rep.trivial R G R) :=
  Rep.ofHom ⟨ULift.moduleEquiv.toLinearMap, by
    intro k
    rfl⟩

omit [Fintype (G ⧸ H)] [Fintype H] in
/-- G 側 ULift 橋の chains 評価。 -/
lemma trivULiftToIntHom_chains (g : G) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex.map (trivULiftToIntHom R G)).f (-2)))
      ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (1 : R)) := by
  change (chainsMap (MonoidHom.id G) (trivULiftToIntHom R G)).f 1
      ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
        (Finsupp.single g (ULift.up 1))) =
    (chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (1 : R))
  refine Finsupp.ext fun x => ?_
  simp [chainsIso₁, trivULiftToIntHom]

omit [Fintype G] [Fintype (G ⧸ H)] in
/-- H 側 ULift 橋の chains 評価。 -/
lemma resTrivULiftToIntHom_chains (k : ↥H) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex.map (resTrivULiftToIntHom (R := R) H)).f (-2)))
      ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
      (Finsupp.single k (1 : R)) := by
  change (chainsMap (MonoidHom.id ↥H) (resTrivULiftToIntHom (R := R) H)).f 1
      ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) =
    (chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
      (Finsupp.single k (1 : R))
  refine Finsupp.ext fun x => ?_
  simp [chainsIso₁, resTrivULiftToIntHom]

omit [Fintype (G ⧸ H)] [Fintype H] in
/-- raw 類は chain 表示の等しさで一致する（proof-irrelevance 込みの congr）。 -/
lemma raw_minusTwo_congr (M : Rep R G)
    (z z' : ↑((forget₂ (ModuleCat R) Ab).obj ((tateComplex M).X (-2))))
    (h : z = z')
    (hz : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).d (-2) (-1))) z = 0)
    (hz' : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex M).d (-2) (-1))) z' = 0) :
    (tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2) z (-1) (by simp) hz) =
      (tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2) z' (-1) (by simp) hz') := by
  subst h
  rfl

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype H] in
/-- ULift trivial 係数の raw 生成元は度 −2 サイクル。 -/
lemma trivULift_raw_cycle {K : Type u} [Group K] [Fintype K] (k : K) :
    ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R K (ULift.{u} R))).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R K (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) = 0 := by
  change (inhomogeneousChains (Rep.trivial R K (ULift.{u} R))).d 1 0
      ((chainsIso₁ (Rep.trivial R K (ULift.{u} R))).inv
        (Finsupp.single k (ULift.up 1))) = 0
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eq_d₁₀_comp_inv]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (ModuleCat.Hom.hom (d₁₀ (Rep.trivial R K (ULift.{u} R))))
      (Finsupp.single k (ULift.up 1)) = 0 from by
    rw [d₁₀_single]
    show ULift.up (1 : R) - ULift.up 1 = 0
    simp]
  simp

omit [Fintype (G ⧸ H)] [Fintype H] in
/-- G 側接続: ULift 橋輸送で `isoAb⁻¹[g]` は R 係数 raw 生成元（+1）になる。 -/
lemma trivULift_transport_isoAb_symm [IsIntegerRing R] (g : G)
    (hcyc : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R G R)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (1 : R))) = 0) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (trivULiftToIntHom R G))
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
        (Additive.ofMul (Abelianization.of g))) =
    (tateComplex (Rep.trivial R G R)).homologyπ (-2)
      ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
        ((chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (1 : R)))
        (-1) (by simp) hcyc) := by
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of (R := R) g]
  rw [tateMap_raw_minusTwo (trivULiftToIntHom R G)
    ((chainsIso₁ (Rep.trivial R G (ULift.{u} R))).inv
      (Finsupp.single g (ULift.up 1)))
    (by exact trivULift_raw_cycle g)
    (by rw [trivULiftToIntHom_chains]; exact hcyc)]
  exact raw_minusTwo_congr _ _ _ (trivULiftToIntHom_chains g) _ _

omit [Fintype G] [Fintype (G ⧸ H)] in
/-- H 側接続: ULift 橋輸送で `isoAb_H⁻¹[k]` は res 係数 raw 生成元（+1）になる。 -/
lemma resTrivULift_transport_isoAb_symm [IsIntegerRing R] (k : ↥H)
    (hcyc : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)))
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k (1 : R))) = 0) :
    ConcreteCategory.hom
      ((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom (R := R) H))
      ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
        (Additive.ofMul (Abelianization.of k))) =
    (tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
        (i := -2)
        ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
          (Finsupp.single k (1 : R)))
        (-1) (by simp) hcyc) := by
  rw [tateMinusTwoTrivialIsoAbelianizationGeneral_symm_of (R := R) k]
  rw [tateMap_raw_minusTwo (resTrivULiftToIntHom (R := R) H)
    ((chainsIso₁ (Rep.trivial R ↥H (ULift.{u} R))).inv
      (Finsupp.single k (ULift.up 1)))
    (by exact trivULift_raw_cycle k)
    (by rw [resTrivULiftToIntHom_chains]; exact hcyc)]
  exact raw_minusTwo_congr _ _ _ (resTrivULiftToIntHom_chains H k) _ _

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype H] in
/-- 係数 1 の raw 生成元は係数 −1 の raw 生成元の反数（chain レベルの符号反転）。 -/
lemma raw_single_one_eq_neg {K : Type u} [Group K] [Fintype K] (M : Rep R K)
    (γ : K) (v : ↑M)
    (h1 : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).d (-2) (-1)))
      ((chainsIso₁ M).inv (Finsupp.single γ v)) = 0)
    (h2 : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).d (-2) (-1)))
      ((chainsIso₁ M).inv (Finsupp.single γ (-v))) = 0) :
    (tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2)
          ((chainsIso₁ M).inv (Finsupp.single γ v)) (-1) (by simp) h1) =
      -((tateComplex M).homologyπ (-2)
        ((tateComplex M).cyclesMk (i := -2)
          ((chainsIso₁ M).inv (Finsupp.single γ (-v))) (-1) (by simp) h2)) := by
  rw [← map_neg]
  congr 1
  apply (Preadditive.mono_iff_injective
    ((tateComplex M).iCycles (-2))).1 inferInstance
  have hL : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
      ((tateComplex M).cyclesMk (i := -2)
        ((chainsIso₁ M).inv (Finsupp.single γ v)) (-1) (by simp) h1) =
      (chainsIso₁ M).inv (Finsupp.single γ v) :=
    (tateComplex M).i_cyclesMk _ _ _ _
  have hR : ((forget₂ (ModuleCat R) Ab).map ((tateComplex M).iCycles (-2)))
      ((tateComplex M).cyclesMk (i := -2)
        ((chainsIso₁ M).inv (Finsupp.single γ (-v))) (-1) (by simp) h2) =
      (chainsIso₁ M).inv (Finsupp.single γ (-v)) :=
    (tateComplex M).i_cyclesMk _ _ _ _
  rw [map_neg, hL, hR]
  have hfin : ((chainsIso₁ M).inv (Finsupp.single γ v) :
      ↑((inhomogeneousChains M).X 1)) =
      -((chainsIso₁ M).inv (Finsupp.single γ (-v))) := by
    rw [show (Finsupp.single γ (-v)) = -(Finsupp.single γ v) from
      Finsupp.single_neg _ _, map_neg, neg_neg]
  exact hfin

/-- **Ver 同定（最終形）**: `isoAb` 座標で、δ-共役した度 −1 restriction は
群論的 transfer（Verlagerung）に一致する。 -/
theorem tateHm1Res_delta_transfer [IsIntegerRing R] [H.FiniteIndex] (g : G)
    (hcycG : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R G R)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R G R)).inv (Finsupp.single g (1 : R))) = 0)
    (hcycG' : ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.trivial R G R)).d (-2) (-1)))
      ((chainsIso₁ (Rep.trivial R G R)).inv
        (Finsupp.single g (-(1 : R)))) = 0)
    (hcycH : ∀ k : ↥H, ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)))
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k (1 : R))) = 0)
    (hcycH' : ∀ k : ↥H, ((forget₂ (ModuleCat R) Ab).map
      ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).d (-2) (-1)))
      ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
        (Finsupp.single k (-(1 : R)))) = 0) :
    tateHm1Res (augmentationIdealRep R G) H
      (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2)
        (ConcreteCategory.hom
          ((tateCohomologyFunctor (-2)).map (trivULiftToIntHom R G))
          ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := G)).symm
            (Additive.ofMul (Abelianization.of g))))) =
    TateCohomology.δ
      (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2)
      (ConcreteCategory.hom
        ((tateCohomologyFunctor (-2)).map (resTrivULiftToIntHom (R := R) H))
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
          (Additive.ofMul
            (MonoidHom.transfer (Abelianization.of (G := ↥H)) g)))) := by
  classical
  -- 左辺: 接続 → 符号反転 → neg 押し出し → (♦)
  rw [trivULift_transport_isoAb_symm g hcycG]
  rw [raw_single_one_eq_neg (Rep.trivial R G R) g (1 : R) hcycG hcycG']
  rw [show ConcreteCategory.hom
      (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2))
      (-((tateComplex (Rep.trivial R G R)).homologyπ (-2)
        ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
          ((chainsIso₁ (Rep.trivial R G R)).inv
            (Finsupp.single g (-(1 : R)))) (-1) (by simp) hcycG'))) =
      -(ConcreteCategory.hom
        (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2))
        ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-(1 : R)))) (-1) (by simp) hcycG')))
    from map_neg _ _]
  rw [show ConcreteCategory.hom (tateHm1Res (augmentationIdealRep R G) H)
      (-(ConcreteCategory.hom
        (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2))
        ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
          ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
            ((chainsIso₁ (Rep.trivial R G R)).inv
              (Finsupp.single g (-(1 : R)))) (-1) (by simp) hcycG')))) =
      -(ConcreteCategory.hom (tateHm1Res (augmentationIdealRep R G) H)
        (ConcreteCategory.hom
          (TateCohomology.δ (augmentationShortComplex_shortExact R G) (-2))
          ((tateComplex (Rep.trivial R G R)).homologyπ (-2)
            ((tateComplex (Rep.trivial R G R)).cyclesMk (i := -2)
              ((chainsIso₁ (Rep.trivial R G R)).inv
                (Finsupp.single g (-(1 : R)))) (-1) (by simp) hcycG'))))
    from map_neg _ _]
  rw [tateHm1Res_delta_generator H g]
  -- 右辺: 合成 AddMonoidHom O に束ねて transfer 積公式 → 和 → 項別評価
  set O : Additive (Abelianization ↥H) →+
      ↑(tateCohomology ((augmentationShortComplex R G).map
        (Rep.resFunctor H.subtype)).X₁ (-1)) :=
    ((ConcreteCategory.hom (TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R))
        (-2))).toAddMonoidHom.comp
      (ConcreteCategory.hom ((tateCohomologyFunctor (-2)).map
        (resTrivULiftToIntHom (R := R) H))).toAddMonoidHom).comp
      (tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm.toAddMonoidHom
    with hO
  show _ = O (Additive.ofMul
    (MonoidHom.transfer (Abelianization.of (G := ↥H)) g))
  rw [transfer_eq_prod_tateHm1ResFactor_inv H (Abelianization.of (G := ↥H)) g]
  rw [ofMul_prod, map_sum O _ Finset.univ]
  have hterm : ∀ q : G ⧸ H,
      O (Additive.ofMul (Abelianization.of ((tateHm1ResFactor H g q)⁻¹))) =
      -(ConcreteCategory.hom (TateCohomology.δ
          (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2))
        ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).homologyπ (-2)
          ((tateComplex (Rep.res H.subtype (Rep.trivial R G R))).cyclesMk
            (i := -2)
            ((chainsIso₁ (Rep.res H.subtype (Rep.trivial R G R))).inv
              (Finsupp.single ((tateHm1ResFactor H g q)⁻¹) (-(1 : R))))
            (-1) (by simp) (hcycH' _)))) := by
    intro q
    show ConcreteCategory.hom (TateCohomology.δ
        (resAugmentationShortComplex_shortExact (H := H) (R := R)) (-2))
      (ConcreteCategory.hom ((tateCohomologyFunctor (-2)).map
        (resTrivULiftToIntHom (R := R) H))
        ((tateMinusTwoTrivialIsoAbelianizationGeneral (R := R) (G := ↥H)).symm
          (Additive.ofMul
            (Abelianization.of ((tateHm1ResFactor H g q)⁻¹))))) = _
    rw [resTrivULift_transport_isoAb_symm H ((tateHm1ResFactor H g q)⁻¹)
      (hcycH _)]
    rw [raw_single_one_eq_neg (Rep.res H.subtype (Rep.trivial R G R))
      ((tateHm1ResFactor H g q)⁻¹) (1 : R) (hcycH _) (hcycH' _)]
    exact map_neg _ _
  simp_rw [hterm]
  exact (Finset.sum_neg_distrib _).symm

end ULiftBridge

end DeltaEvaluation

end GeneralULiftBridge

end LocalFieldBasics
