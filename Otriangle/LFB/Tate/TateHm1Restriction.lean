import Otriangle.LFB.Tate.TateLowDegree
import Otriangle.LFB.Tate.NakayamaCorestriction

/-!
# Explicit restriction in Tate degree minus one

The restriction map `res⁻¹ : Ĥ⁻¹(G, A) → Ĥ⁻¹(H, A)` for a subgroup `H ≤ G` of a finite
group, given on norm-kernel representatives by the transversal sum `x ↦ ∑_q ρ(r_q⁻¹) x`
(coset representatives `r_q = q.out`).  Well-definedness is the pair of computations:

* the transversal sum converts the `H`-norm into the `G`-norm (`norm_tateHm1ResAux`), and
* it sends coinvariant relations to `H`-relations via the factorisation
  `q.out⁻¹ g = κ_q⁻¹ · (g⁻¹•q).out⁻¹` with `κ_q ∈ H` (`tateHm1ResAux_mem_coinvariantsKer`).

This is the degree at which the Verlagerung comparison of the transfer wave (T3 route A)
becomes an explicit formula; the defining coordinate identity is `tateHm1Res_π`.

## Main results

* `LocalFieldBasics.tateHm1Res`: the explicit restriction `Ĥ⁻¹(G, A) ⟶ Ĥ⁻¹(H, A)`.
* `LocalFieldBasics.tateHm1Res_π`: commutation with the quotient coordinates `tateHm1π`.
-/

open CategoryTheory CategoryTheory.Limits Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]
variable (A : Rep R G) (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]

/-- 剰余類逆代表と部分群の積分解 `(q, h) ↦ h * q.out⁻¹`。 -/
def cosetInvProdEquiv : (G ⧸ H) × H ≃ G :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv H)).trans
    (quotientProdSubgroupEquiv H)).trans (Equiv.inv G)

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype ↥H] in
/-- `cosetInvProdEquiv` の評価式。 -/
lemma cosetInvProdEquiv_apply (q : G ⧸ H) (h : H) :
    cosetInvProdEquiv H (q, h) = (h : G) * q.out⁻¹ := by
  show ((q.out * ((h : G))⁻¹)⁻¹ : G) = (h : G) * q.out⁻¹
  group

/-- 度 −1 restriction の transversal 和 `x ↦ ∑_q ρ(r_q⁻¹) x`。 -/
def tateHm1ResAux : A →ₗ[R] A :=
  ∑ q : G ⧸ H, (A.ρ q.out⁻¹ : Module.End R A)

omit [Fintype G] [Fintype ↥H] in
/-- transversal 和の評価式。 -/
lemma tateHm1ResAux_apply (x : A) :
    tateHm1ResAux A H x = ∑ q : G ⧸ H, A.ρ q.out⁻¹ x := by
  simp [tateHm1ResAux]

/-- transversal 和は H-ノルムを G-ノルムに変える。 -/
lemma norm_tateHm1ResAux (x : A) :
    Representation.norm (Rep.res H.subtype A).ρ (tateHm1ResAux A H x) =
      Representation.norm A.ρ x := by
  have hres : Representation.norm (Rep.res H.subtype A).ρ (tateHm1ResAux A H x) =
      ∑ h : H, A.ρ (h : G) (tateHm1ResAux A H x) := by
    rw [Representation.norm]
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    rfl
  rw [hres]
  have hterm : ∀ h : H, A.ρ (h : G) (tateHm1ResAux A H x) =
      ∑ q : G ⧸ H, A.ρ ((h : G) * q.out⁻¹) x := by
    intro h
    rw [tateHm1ResAux_apply, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← Module.End.mul_apply, ← map_mul]
  simp_rw [hterm]
  have hpair : (∑ p : (G ⧸ H) × H, A.ρ ((p.2 : G) * p.1.out⁻¹) x) =
      ∑ q : G ⧸ H, ∑ h : H, A.ρ ((h : G) * q.out⁻¹) x :=
    Fintype.sum_prod_type _
  rw [Finset.sum_comm, ← hpair]
  have := Equiv.sum_comp (cosetInvProdEquiv (G := G) H) (fun g => A.ρ g x)
  rw [show (∑ p : (G ⧸ H) × H, A.ρ ((p.2 : G) * p.1.out⁻¹) x) =
      ∑ p : (G ⧸ H) × H, A.ρ (cosetInvProdEquiv H p) x from
    Finset.sum_congr rfl fun p _ => by rw [cosetInvProdEquiv_apply]]
  rw [this, Representation.norm]
  simp only [LinearMap.coe_sum, Finset.sum_apply]

/-- `κ_q = (g⁻¹•q).out⁻¹ * g⁻¹ * q.out ∈ H`（transversal 補正因子）。 -/
def tateHm1ResFactor (g : G) (q : G ⧸ H) : H :=
  ⟨((g⁻¹ • q).out)⁻¹ * (g⁻¹ * q.out), by
    rw [← QuotientGroup.eq]
    have h1 : (QuotientGroup.mk ((g⁻¹ • q).out) : G ⧸ H) = g⁻¹ • q :=
      QuotientGroup.out_eq' _
    have h2 : (QuotientGroup.mk (g⁻¹ * q.out) : G ⧸ H) = g⁻¹ • q := by
      have : (QuotientGroup.mk (g⁻¹ * q.out) : G ⧸ H) =
          g⁻¹ • (QuotientGroup.mk q.out : G ⧸ H) := rfl
      rw [this, QuotientGroup.out_eq']
    rw [h1, h2]⟩

omit [Fintype G] [Fintype (G ⧸ H)] [Fintype ↥H] in
/-- 補正因子の定義的関係 `κ_q⁻¹ · (g⁻¹•q).out⁻¹ = q.out⁻¹ · g`。 -/
lemma tateHm1ResFactor_inv_eq (g : G) (q : G ⧸ H) :
    ((tateHm1ResFactor H g q : H) : G)⁻¹ * ((g⁻¹ • q).out)⁻¹ = q.out⁻¹ * g := by
  show (((g⁻¹ • q).out)⁻¹ * (g⁻¹ * q.out))⁻¹ * ((g⁻¹ • q).out)⁻¹ = q.out⁻¹ * g
  group

omit [Fintype G] [Fintype ↥H] in
/-- transversal 和は coinvariants kernel を H-側 coinvariants kernel に送る。 -/
lemma tateHm1ResAux_mem_coinvariantsKer {x : A}
    (hx : x ∈ Representation.Coinvariants.ker A.ρ) :
    tateHm1ResAux A H x ∈
      Representation.Coinvariants.ker (Rep.res H.subtype A).ρ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨⟨g, y⟩, rfl⟩ := hz
      -- aux (ρ g y − y) = ∑_q [ρ_H(κ_q⁻¹) w_q − w_q]（w_q = ρ((g⁻¹•q).out⁻¹) y）
      have key : tateHm1ResAux A H (A.ρ g y - y) =
          ∑ q : G ⧸ H,
            ((Rep.res H.subtype A).ρ ((tateHm1ResFactor H g q))⁻¹
                (A.ρ ((g⁻¹ • q).out)⁻¹ y) -
              A.ρ ((g⁻¹ • q).out)⁻¹ y) := by
        rw [map_sub, tateHm1ResAux_apply, tateHm1ResAux_apply]
        have h1 : (∑ q : G ⧸ H, A.ρ q.out⁻¹ (A.ρ g y)) =
            ∑ q : G ⧸ H,
              (Rep.res H.subtype A).ρ ((tateHm1ResFactor H g q))⁻¹
                (A.ρ ((g⁻¹ • q).out)⁻¹ y) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          show A.ρ q.out⁻¹ (A.ρ g y) =
            A.ρ (((tateHm1ResFactor H g q : H) : G)⁻¹)
              (A.ρ ((g⁻¹ • q).out)⁻¹ y)
          rw [← Module.End.mul_apply, ← map_mul,
            ← Module.End.mul_apply, ← map_mul,
            tateHm1ResFactor_inv_eq]
        have h2 : (∑ q : G ⧸ H, A.ρ q.out⁻¹ y) =
            ∑ q : G ⧸ H, A.ρ ((g⁻¹ • q).out)⁻¹ y := by
          exact (Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H))
            (fun q : G ⧸ H => A.ρ q.out⁻¹ y)).symm
        rw [h1, h2, ← Finset.sum_sub_distrib]
      rw [key]
      exact Submodule.sum_mem _ fun q _ =>
        Representation.Coinvariants.sub_mem_ker _ _
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  | smul r u _ hu =>
      rw [map_smul]
      exact Submodule.smul_mem _ r hu

/-- `ker N_G → ker N_H` のレベルでの restriction。 -/
def tateHm1ResKer :
    LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 A).g) →ₗ[R]
      LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 (Rep.res H.subtype A)).g) :=
  (tateHm1ResAux A H).restrict (fun x hx => by
    show Representation.norm (Rep.res H.subtype A).ρ (tateHm1ResAux A H x) = 0
    rw [norm_tateHm1ResAux]
    exact hx)

/-- `tateHm1ResKer` は境界（aug 像）を境界に送る（mapQ の包含条件）。 -/
lemma tateHm1ResKer_range_le :
    LinearMap.range (shortComplexHm1 A).moduleCatToCycles ≤
      Submodule.comap (tateHm1ResKer A H)
        (LinearMap.range
          (shortComplexHm1 (Rep.res H.subtype A)).moduleCatToCycles) := by
  rintro z ⟨w, rfl⟩
  have hz : ((shortComplexHm1 A).moduleCatToCycles w).1 ∈
      Representation.Coinvariants.ker A.ρ := by
    rw [← tateHm1_range_eq_coinvariantsKer A]
    exact ⟨w, rfl⟩
  have hres : (tateHm1ResKer A H
      ((shortComplexHm1 A).moduleCatToCycles w)).1 ∈
      LinearMap.range (ModuleCat.Hom.hom
        (shortComplexHm1 (Rep.res H.subtype A)).f) := by
    rw [tateHm1_range_eq_coinvariantsKer]
    exact tateHm1ResAux_mem_coinvariantsKer A H hz
  obtain ⟨w', hw'⟩ := hres
  exact ⟨w', Subtype.ext hw'⟩

/-- **度 −1 の具体 restriction** `Ĥ⁻¹(G, A) → Ĥ⁻¹(H, A)`。 -/
def tateHm1Res :
    tateCohomology A (-1) ⟶ tateCohomology (Rep.res H.subtype A) (-1) :=
  (tateHm1Iso A).hom ≫
    ModuleCat.ofHom (Submodule.mapQ _ _ (tateHm1ResKer A H)
      (tateHm1ResKer_range_le A H)) ≫
    (tateHm1Iso (Rep.res H.subtype A)).inv

/-- 補助: `tateHm1Iso.hom ∘ tateHm1π = mkQ`（商座標の同定）。 -/
lemma tateHm1Iso_hom_π {K : Type u} [Group K] [Fintype K] (M : Rep R K)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 M).g)) :
    (tateHm1Iso M).hom (tateHm1π M x) =
      Submodule.Quotient.mk
        (p := LinearMap.range (shortComplexHm1 M).moduleCatToCycles)
        ⟨x.1, x.2⟩ := by
  let y : (shortComplexHm1 M).moduleCatLeftHomologyData.K := ⟨x.1, x.2⟩
  change ModuleCat.Hom.hom ((shortComplexHm1 M).moduleCatCyclesIso.inv ≫
    (shortComplexHm1 M).homologyπ ≫ (tateHm1IsoHomology M).inv ≫
      (tateHm1Iso M).hom) y = _
  rw [show (tateHm1IsoHomology M).inv ≫ (tateHm1Iso M).hom =
      (shortComplexHm1 M).moduleCatHomologyIso.hom from by
    rw [tateHm1Iso, Iso.trans_hom, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]]
  rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (LinearMap.range (shortComplexHm1 M).moduleCatToCycles).mkQ y = _
  rw [Submodule.mkQ_apply]

/-- 定義座標: `tateHm1Res` は `tateHm1π` と可換。 -/
lemma tateHm1Res_π
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 A).g)) :
    tateHm1Res A H (tateHm1π A x) =
      tateHm1π (Rep.res H.subtype A) (tateHm1ResKer A H x) := by
  have h1 := tateHm1Iso_hom_π A x
  have h2 := tateHm1Iso_hom_π (Rep.res H.subtype A) (tateHm1ResKer A H x)
  have happ : tateHm1Res A H (tateHm1π A x) =
      (tateHm1Iso (Rep.res H.subtype A)).inv
        (Submodule.mapQ _ _ (tateHm1ResKer A H) (tateHm1ResKer_range_le A H)
          ((tateHm1Iso A).hom (tateHm1π A x))) := rfl
  rw [happ, h1, Submodule.mapQ_apply]
  rw [show tateHm1ResKer A H ⟨x.1, x.2⟩ = tateHm1ResKer A H x from rfl]
  rw [show (Submodule.Quotient.mk
      (p := LinearMap.range
        (shortComplexHm1 (Rep.res H.subtype A)).moduleCatToCycles)
      (tateHm1ResKer A H x)) =
    Submodule.Quotient.mk
      (p := LinearMap.range
        (shortComplexHm1 (Rep.res H.subtype A)).moduleCatToCycles)
      ⟨(tateHm1ResKer A H x).1, (tateHm1ResKer A H x).2⟩ from rfl]
  rw [← h2, Iso.hom_inv_id_apply]

end LocalFieldBasics
