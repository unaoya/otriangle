import Otriangle.LFB.Tate.TateHm1Restriction
import Otriangle.LFB.Tate.AugmentationSequence
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Dimension shift on the subgroup side: acyclicity of the restricted regular representation

For the Verlagerung square (T3 route A) the subgroup-side dimension shift
`Ĥ⁻²(H, R) ≅ Ĥ⁻¹(H, res I_G)` is taken along the **restricted** augmentation sequence
`0 → res I_G → res R[G] → R → 0` — not the `H`-augmentation sequence — so that the
degree −1 comparison with `tateHm1Res` needs no connecting-map naturality between two
different sequences.  The required input is acyclicity of `res_H R[G]` in degrees −1, −2.

This file provides degree −1: the `H`-orbit refinement of the `LeftRegularTateNegative`
computation.  The orbits of the left `H`-action on `G` are right cosets `H·q.out⁻¹`
(enumerated by `cosetInvProdEquiv`), the norm kills each orbit-difference, and vanishing
of the `H`-norm forces every orbit coefficient sum to vanish.

## Main results

* `LocalFieldBasics.resLeftRegular_decomposition`: the `H`-orbit difference decomposition.
* `LocalFieldBasics.resLeftRegularOrbitSum_eq_zero_of_norm`: norm vanishing kills each
  orbit sum.
* `LocalFieldBasics.isZero_tateHm1_resLeftRegular`: `Ĥ⁻¹(H, res_H R[G]) = 0`.
* `LocalFieldBasics.isZero_tateHm2_resLeftRegular`: `Ĥ⁻²(H, res_H R[G]) = 0` via the
  bridge `res_H R[G] ≅ ind_⊥ (trivial ((G⧸H) →₀ R))` and homology Shapiro.
* `LocalFieldBasics.tateResAugmentationDimensionShift`: the subgroup-side dimension
  shift `Ĥ⁻²(H, res R) ≅ Ĥ⁻¹(H, res I_G)` along the restricted augmentation sequence.
-/

open CategoryTheory CategoryTheory.Limits Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
variable (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]

/-- 右剰余類 `H·q.out⁻¹` ごとの係数和。 -/
def resLeftRegularOrbitSum (x : MonoidAlgebra R G) (q : G ⧸ H) : R :=
  ∑ h : H, x.coeff ((h : G) * q.out⁻¹)

/-- `res_H (leftRegular G)` の元の H-軌道差分解:
`x = ∑_{(q,h)} c_{q,h} • (single(h·r_q⁻¹) − single r_q⁻¹) + ∑_q s_q • single r_q⁻¹`。 -/
theorem resLeftRegular_decomposition (x : MonoidAlgebra R G) :
    x = (∑ q : G ⧸ H, ∑ h : H, x.coeff ((h : G) * q.out⁻¹) •
          (MonoidAlgebra.single ((h : G) * q.out⁻¹) (1 : R) -
            MonoidAlgebra.single q.out⁻¹ (1 : R))) +
        ∑ q : G ⧸ H, resLeftRegularOrbitSum H x q •
          MonoidAlgebra.single (q.out⁻¹ : G) (1 : R) := by
  have hx : x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : R) := by
    simp_rw [MonoidAlgebra.smul_single', mul_one]
    rw [← Finsupp.sum_fintype x.coeff (fun g r => MonoidAlgebra.single g r)
      (by simp)]
    exact (MonoidAlgebra.sum_coeff_single x).symm
  calc x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : R) := hx
    _ = ∑ p : (G ⧸ H) × H,
          x.coeff (cosetInvProdEquiv H p) •
            MonoidAlgebra.single (cosetInvProdEquiv H p) (1 : R) :=
        (Equiv.sum_comp (cosetInvProdEquiv (G := G) H)
          (fun g => x.coeff g • MonoidAlgebra.single g (1 : R))).symm
    _ = ∑ q : G ⧸ H, ∑ h : H, x.coeff ((h : G) * q.out⁻¹) •
          MonoidAlgebra.single ((h : G) * q.out⁻¹) (1 : R) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => by
          rw [cosetInvProdEquiv_apply]
    _ = _ := by
        simp only [resLeftRegularOrbitSum]
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        abel

/-- H-ノルムが消えれば各軌道和が消える。 -/
theorem resLeftRegularOrbitSum_eq_zero_of_norm
    (x : MonoidAlgebra R G)
    (hnorm : Representation.norm
      (Rep.res H.subtype (Rep.leftRegular R G)).ρ x = 0)
    (q₀ : G ⧸ H) : resLeftRegularOrbitSum H x q₀ = 0 := by
  classical
  set N := Representation.norm (Rep.res H.subtype (Rep.leftRegular R G)).ρ with hN
  -- 関係式部分は norm で消える
  have hrel : ∀ (h : H) (r : G),
      N (MonoidAlgebra.single ((h : G) * r) (1 : R) -
          MonoidAlgebra.single r (1 : R)) = 0 := by
    intro h r
    have hone : (MonoidAlgebra.single ((h : G) * r) (1 : R)) =
        (Rep.res H.subtype (Rep.leftRegular R G)).ρ h
          (MonoidAlgebra.single r (1 : R)) := by
      show _ = Representation.ofMulAction R G G ((h : G))
        (MonoidAlgebra.single r (1 : R))
      rw [Representation.ofMulAction_single, smul_eq_mul]
    rw [map_sub, hone, Representation.norm_self_apply, sub_self]
  -- N x = ∑_q s_q • N(single r_q⁻¹)
  have hexp : N x = ∑ q : G ⧸ H, resLeftRegularOrbitSum H x q •
      N (MonoidAlgebra.single (q.out⁻¹ : G) (1 : R)) := by
    conv_lhs => rw [resLeftRegular_decomposition H x]
    rw [map_add, map_sum, map_sum]
    have hzero : (∑ q : G ⧸ H, N (∑ h : H, x.coeff ((h : G) * q.out⁻¹) •
        (MonoidAlgebra.single ((h : G) * q.out⁻¹) (1 : R) -
          MonoidAlgebra.single q.out⁻¹ (1 : R)))) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [map_smul, hrel, smul_zero]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun q _ => by rw [map_smul]
  -- N(single r) = ∑_h single (h·r)
  have hNsingle : ∀ r : G, N (MonoidAlgebra.single r (1 : R)) =
      ∑ h : H, MonoidAlgebra.single ((h : G) * r) (1 : R) := by
    intro r
    rw [hN, Representation.norm]
    rw [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    show Representation.ofMulAction R G G ((h : G))
      (MonoidAlgebra.single r (1 : R)) = _
    rw [Representation.ofMulAction_single, smul_eq_mul]
  -- 係数汎関数 at q₀.out⁻¹ を当てる
  have hpt : ∀ {ι : Type u} (t : Finset ι) (f : ι → MonoidAlgebra R G) (a : G),
      (∑ i ∈ t, f i).coeff a = ∑ i ∈ t, (f i).coeff a := by
    intro ι t f a
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hcoeff : (N x).coeff ((q₀.out⁻¹ : G)) = resLeftRegularOrbitSum H x q₀ := by
    rw [hexp, hpt]
    have hterm : ∀ q : G ⧸ H, (resLeftRegularOrbitSum H x q •
        N (MonoidAlgebra.single (q.out⁻¹ : G) (1 : R))).coeff ((q₀.out⁻¹ : G)) =
        resLeftRegularOrbitSum H x q * (if q = q₀ then 1 else 0) := by
      intro q
      rw [MonoidAlgebra.coeff_smul_apply, hNsingle, hpt]
      have hinner : (∑ h : H, (MonoidAlgebra.single ((h : G) * q.out⁻¹)
          (1 : R)).coeff ((q₀.out⁻¹ : G))) = if q = q₀ then 1 else 0 := by
        by_cases hq : q = q₀
        · subst hq
          rw [if_pos rfl]
          have hone : ∀ h : H, (MonoidAlgebra.single ((h : G) * q.out⁻¹)
              (1 : R)).coeff ((q.out⁻¹ : G)) = if h = 1 then 1 else 0 := by
            intro h
            rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
            congr 1
            simp only [eq_iff_iff]
            constructor
            · intro hh
              have h1 : (h : G) * q.out⁻¹ = 1 * q.out⁻¹ := by
                rw [hh, one_mul]
              have := mul_right_cancel h1
              exact Subtype.ext (by simpa using this)
            · rintro rfl
              rw [Subgroup.coe_one, one_mul]
          simp_rw [hone]
          rw [Finset.sum_ite_eq' Finset.univ (1 : H) (fun _ => (1 : R))]
          rw [if_pos (Finset.mem_univ _)]
        · rw [if_neg hq]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro hcontra
          apply hq
          have he : cosetInvProdEquiv H (q, h) = cosetInvProdEquiv H (q₀, 1) := by
            rw [cosetInvProdEquiv_apply, cosetInvProdEquiv_apply,
              Subgroup.coe_one, one_mul]
            exact hcontra
          exact congrArg Prod.fst ((cosetInvProdEquiv H).injective he)
      rw [hinner, smul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun q _ => mul_ite (q = q₀)
      (resLeftRegularOrbitSum H x q) (1 : R) 0)]
    simp_rw [mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ q₀ (fun q => resLeftRegularOrbitSum H x q)]
    rw [if_pos (Finset.mem_univ _)]
  rw [← hcoeff, hnorm]
  rfl

/-- **`Ĥ⁻¹(H, res_H (leftRegular G)) = 0`**（H-軌道版・部分群への制限でも消える）。 -/
theorem isZero_tateHm1_resLeftRegular :
    IsZero (tateCohomology (Rep.res H.subtype (Rep.leftRegular R G)) (-1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : ↑(tateCohomology
      (Rep.res H.subtype (Rep.leftRegular R G)) (-1)), y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    (tateHm1π (Rep.res H.subtype (Rep.leftRegular R G)))).1 inferInstance y
  rw [← hx]
  refine (tateHm1π_eq_zero_iff _ x).2 ?_
  have hnorm : Representation.norm
      (Rep.res H.subtype (Rep.leftRegular R G)).ρ x.1 = 0 := x.2
  have hs : ∀ q : G ⧸ H, resLeftRegularOrbitSum H (x.1 : MonoidAlgebra R G) q = 0 :=
    resLeftRegularOrbitSum_eq_zero_of_norm H _ hnorm
  have hdec := resLeftRegular_decomposition H (x.1 : MonoidAlgebra R G)
  simp_rw [hs, zero_smul, Finset.sum_const_zero, add_zero] at hdec
  rw [show LinearMap.range (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexHm1
        (Rep.res H.subtype (Rep.leftRegular R G))).f) =
      Representation.Coinvariants.ker
        (Rep.res H.subtype (Rep.leftRegular R G)).ρ from
    Rep.TateLowDegree.tateHm1_range_eq_coinvariantsKer _]
  rw [hdec]
  refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun h _ =>
    Submodule.smul_mem _ _ ?_
  refine Representation.Coinvariants.mem_ker_of_eq h
    (MonoidAlgebra.single (q.out⁻¹ : G) (1 : R)) _ ?_
  congr 1
  show Representation.ofMulAction R G G ((h : G))
    (MonoidAlgebra.single (q.out⁻¹ : G) (1 : R)) = _
  rw [Representation.ofMulAction_single, smul_eq_mul]

section ResIndBridge

variable (R)
omit [Fintype G] [Fintype (G ⧸ H)] [Fintype ↥H]

/-- H-係数の反対射込み包含 `single k ↦ single (k⁻¹ : G)`。 -/
abbrev resIndAntipode : MonoidAlgebra R ↥H →ₗ[R] MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainLinearMap R R (fun k : ↥H => ((k : G))⁻¹)

/-- 剰余類デルタの代表実現 `δ_q ↦ single q.out⁻¹`。 -/
abbrev resIndCosetRealize : ((G ⧸ H) →₀ R) →ₗ[R] MonoidAlgebra R G :=
  Finsupp.lift (MonoidAlgebra R G) R (G ⧸ H)
    (fun q => MonoidAlgebra.single (q.out⁻¹ : G) (1 : R))

/-- 橋の順方向 `single (h·q.out⁻¹) ↦ ⟦single h⁻¹ ⊗ δ_q⟧`。 -/
def resLeftRegularToInd :
    MonoidAlgebra R G →ₗ[R]
      Representation.IndV ((⊥ : Subgroup ↥H).subtype)
        (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ :=
  (Finsupp.lift _ R G (fun g =>
    Representation.IndV.mk ((⊥ : Subgroup ↥H).subtype)
      (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ
      (((cosetInvProdEquiv H).symm g).2)⁻¹
      (Finsupp.single (((cosetInvProdEquiv H).symm g).1) (1 : R)))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (R := R)).toLinearMap

/-- 橋の逆方向 `⟦single k ⊗ δ_q⟧ ↦ single (k⁻¹·q.out⁻¹)`（積の bilinear 化）。 -/
def resLeftRegularFromInd :
    Representation.IndV ((⊥ : Subgroup ↥H).subtype)
      (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ →ₗ[R]
      MonoidAlgebra R G :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      (((LinearMap.mul R (MonoidAlgebra R G)) ∘ₗ
          resIndAntipode R H).compl₂ (resIndCosetRealize R H)))
    (by
      intro x
      rw [Subsingleton.elim x 1, map_one]
      ext y
      simp)

/-- 順方向橋の単項評価。 -/
lemma resLeftRegularToInd_single (q : G ⧸ H) (h : ↥H) (r : R) :
    resLeftRegularToInd R H (MonoidAlgebra.single ((h : G) * q.out⁻¹) r) =
      Representation.IndV.mk ((⊥ : Subgroup ↥H).subtype)
        (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ
        h⁻¹ (Finsupp.single q r) := by
  have hsymm : (cosetInvProdEquiv H).symm ((h : G) * q.out⁻¹) = (q, h) := by
    rw [← cosetInvProdEquiv_apply, Equiv.symm_apply_apply]
  show (Finsupp.lift _ R G _) ((MonoidAlgebra.single ((h : G) * q.out⁻¹) r).coeff) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
  rw [hsymm]
  show r • Representation.IndV.mk _ _ h⁻¹ (Finsupp.single q 1) = _
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- 逆方向橋の生成元評価。 -/
lemma resLeftRegularFromInd_mk (k : ↥H) (q : G ⧸ H) (r : R) :
    resLeftRegularFromInd R H
      (Representation.IndV.mk ((⊥ : Subgroup ↥H).subtype)
        (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ
        k (Finsupp.single q r)) =
      MonoidAlgebra.single (((k : G))⁻¹ * q.out⁻¹) r := by
  show Representation.Coinvariants.lift _ _ _
      (Representation.Coinvariants.mk _
        ((MonoidAlgebra.single k (1 : R) : MonoidAlgebra R ↥H) ⊗ₜ[R]
          Finsupp.single q r)) = _
  rw [Representation.Coinvariants.lift_mk]
  show (MonoidAlgebra.mapDomainLinearMap R R (fun k : ↥H => ((k : G))⁻¹))
      (MonoidAlgebra.single k 1) *
      (resIndCosetRealize R H) (Finsupp.single q r) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]
  rw [show (resIndCosetRealize R H) (Finsupp.single q r) =
      r • MonoidAlgebra.single (q.out⁻¹ : G) (1 : R) from by
    rw [resIndCosetRealize, Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]]
  rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.smul_single', mul_one]

/-- 橋の表現同値 `res_H (leftRegular G) ≃ ind_⊥ (trivial (G⧸H →₀ R))`。 -/
def resLeftRegularIndEquiv :
    Representation.Equiv (Rep.res H.subtype (Rep.leftRegular R G)).ρ
      ((Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ.ind
        ((⊥ : Subgroup ↥H).subtype)) where
  toIntertwiningMap := ⟨resLeftRegularToInd R H, by
    intro σ
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    obtain ⟨⟨q, h⟩, rfl⟩ := (cosetInvProdEquiv H).surjective g
    rw [cosetInvProdEquiv_apply]
    show resLeftRegularToInd R H
        (Representation.ofMulAction R G G ((σ : G))
          (MonoidAlgebra.single ((h : G) * q.out⁻¹) 1)) = _
    rw [Representation.ofMulAction_single, smul_eq_mul, ← mul_assoc]
    rw [show ((σ : G) * (h : G) : G) = ((σ * h : ↥H) : G) from rfl]
    rw [resLeftRegularToInd_single]
    show _ = ((Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)).ρ.ind
        (⊥ : Subgroup ↥H).subtype) σ
        (resLeftRegularToInd R H (MonoidAlgebra.single ((h : G) * q.out⁻¹) 1))
    rw [resLeftRegularToInd_single, Representation.ind_mk, mul_inv_rev]⟩
  invFun := resLeftRegularFromInd R H
  left_inv x := by
    have hcomp : resLeftRegularFromInd R H ∘ₗ resLeftRegularToInd R H =
        LinearMap.id := by
      refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
      obtain ⟨⟨q, h⟩, rfl⟩ := (cosetInvProdEquiv H).surjective g
      rw [cosetInvProdEquiv_apply]
      show resLeftRegularFromInd R H
          (resLeftRegularToInd R H
            (MonoidAlgebra.single ((h : G) * q.out⁻¹) 1)) = _
      rw [resLeftRegularToInd_single, resLeftRegularFromInd_mk]
      rw [show (((h⁻¹ : ↥H) : G))⁻¹ = (h : G) from by simp]
      rfl
    have := LinearMap.ext_iff.1 hcomp x
    simpa using this
  right_inv y := by
    have hcomp : resLeftRegularToInd R H ∘ₗ resLeftRegularFromInd R H =
        LinearMap.id := by
      refine Representation.IndV.hom_ext _ _ fun k => ?_
      refine Finsupp.lhom_ext fun q r => ?_
      show resLeftRegularToInd R H
          (resLeftRegularFromInd R H (Representation.IndV.mk _ _ k
            (Finsupp.single q r))) =
        Representation.IndV.mk _ _ k (Finsupp.single q r)
      rw [resLeftRegularFromInd_mk]
      rw [show (((k : G))⁻¹ : G) = (((k⁻¹ : ↥H) : G)) from rfl]
      rw [resLeftRegularToInd_single, inv_inv]
    have := LinearMap.ext_iff.1 hcomp y
    simpa using this

/-- 橋: `res_H (leftRegular G) ≅ ind_⊥ (trivial (G⧸H →₀ R))`。 -/
def resLeftRegularIndIso :
    Rep.res H.subtype (Rep.leftRegular R G) ≅
      Rep.ind ((⊥ : Subgroup ↥H).subtype)
        (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)) :=
  Rep.mkIso (resLeftRegularIndEquiv R H)

/-- **`Ĥ⁻²(H, res_H (leftRegular G)) = 0`** — homology Shapiro 経由。 -/
theorem isZero_tateHm2_resLeftRegular [Fintype G] [Fintype ↥H] :
    IsZero (tateCohomology (Rep.res H.subtype (Rep.leftRegular R G)) (-2)) := by
  letI := Classical.decEq ↥H
  have h0 : IsZero (groupHomology
      (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R)) 1) :=
    isZero_groupHomology_succ_of_subsingleton _ 0
  have h1 : IsZero (groupHomology
      (Rep.ind ((⊥ : Subgroup ↥H).subtype)
        (Rep.trivial R (⊥ : Subgroup ↥H) ((G ⧸ H) →₀ R))) 1) :=
    h0.of_iso (groupHomology.indIso (⊥ : Subgroup ↥H) _ 1)
  have h2 : IsZero (groupHomology
      (Rep.res H.subtype (Rep.leftRegular R G)) 1) :=
    h1.of_iso ((groupHomology.functor R ↥H 1).mapIso (resLeftRegularIndIso R H))
  exact h2.of_iso ((TateCohomology.isoGroupHomology (-2) 1 (by norm_num)).app _)

/-- res された増大短複体 `0 → res I_G → res R[G] → res R → 0` も短完全。 -/
theorem resAugmentationShortComplex_shortExact :
    ((augmentationShortComplex R G).map (Rep.resFunctor H.subtype)).ShortExact where
  exact := rep_shortComplex_exact _ (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  mono_f := by
    rw [Rep.mono_iff_injective]
    exact fun a b hab => Subtype.ext hab
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro r
    exact ⟨MonoidAlgebra.single 1 r, augmentationLinearMap_single R G 1 r⟩


end ResIndBridge

variable (R) in
/-- **H 側の次元シフト** `Ĥ⁻²(H, res R) ≅ Ĥ⁻¹(H, res I_G)`（同一 SES の res 版）。 -/
def tateResAugmentationDimensionShift :
    tateCohomology ((Rep.resFunctor H.subtype).obj (Rep.trivial R G R)) (-2) ≅
      tateCohomology ((Rep.resFunctor H.subtype).obj (augmentationIdealRep R G)) (-1) :=
  (TateCohomology.iso_delta_of_shortExact
    (resAugmentationShortComplex_shortExact R H) (-2)
    (isZero_tateHm2_resLeftRegular R H) (by
      rw [show (-2 : ℤ) + 1 = -1 by norm_num]
      exact isZero_tateHm1_resLeftRegular H)).trans
    (eqToIso (by rw [show (-2 : ℤ) + 1 = -1 by norm_num]; rfl))

end LocalFieldBasics
