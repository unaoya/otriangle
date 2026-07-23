import Otriangle.LFB.Tate.TateHm1Restriction
import Otriangle.LFB.Tate.TateDeltaLowDegree

/-!
# Restriction and the low-degree Tate connecting morphism

This file constructs restriction in Tate degree zero in the explicit
invariant-modulo-norm coordinates and proves that it commutes with the connecting morphism from
degree minus one.  The subgroup lift in the naturality proof is the transversal sum underlying
`tateHm1Res`; its norm is identified with the ambient norm by `norm_tateHm1ResAux`.

## Main results

* `LocalFieldBasics.tateH0Res`: restriction in Tate degree zero.
* `LocalFieldBasics.tateH0Res_π`: its formula on the quotient coordinates `tateH0π`.
* `LocalFieldBasics.tateHm1Res_delta_naturality`: the restriction--connecting square in degrees
  minus one and zero.
-/

open CategoryTheory CategoryTheory.Limits Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G]
variable (A : Rep R G) (H : Subgroup G) [Fintype (G ⧸ H)]

/-- The transversal restriction sum commutes with a morphism of representations. -/
lemma tateHm1ResAux_naturality {B : Rep R G} (f : A ⟶ B) (x : A) :
    f.hom (tateHm1ResAux A H x) = tateHm1ResAux B H (f.hom x) := by
  rw [tateHm1ResAux_apply, tateHm1ResAux_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ => Rep.hom_comm_apply f q.out⁻¹ x

variable [Fintype G] [Fintype H]

/-- Restrict a degree-zero Tate cycle from `G`-invariants to `H`-invariants. -/
def tateH0ResKer :
    LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 A).g) →ₗ[R]
      LinearMap.ker
        (ModuleCat.Hom.hom (shortComplexH0 (Rep.res H.subtype A)).g) where
  toFun x := ⟨x.1, by
    rw [tateH0_ker_eq_invariants]
    intro h
    have hx : x.1 ∈ A.ρ.invariants := by
      rw [← tateH0_ker_eq_invariants]
      exact x.2
    exact hx (h : G)⟩
  map_add' x y := rfl
  map_smul' r x := rfl

/-- The degree-zero cycle restriction sends ambient norm boundaries to subgroup norm boundaries. -/
private lemma tateH0ResKer_range_le :
    LinearMap.range (shortComplexH0 A).moduleCatToCycles ≤
      Submodule.comap (tateH0ResKer A H)
        (LinearMap.range
          (shortComplexH0 (Rep.res H.subtype A)).moduleCatToCycles) := by
  rintro z ⟨w, rfl⟩
  refine ⟨tateHm1ResAux A H w, ?_⟩
  apply Subtype.ext
  change Representation.norm (Rep.res H.subtype A).ρ (tateHm1ResAux A H w) =
    Representation.norm A.ρ w
  exact norm_tateHm1ResAux A H w

/-- Restriction in Tate cohomology degree zero, in invariant-modulo-norm coordinates. -/
def tateH0Res :
    tateCohomology A 0 ⟶ tateCohomology (Rep.res H.subtype A) 0 :=
  (tateH0Iso A).hom ≫
    ModuleCat.ofHom (Submodule.mapQ _ _ (tateH0ResKer A H)
      (tateH0ResKer_range_le A H)) ≫
    (tateH0Iso (Rep.res H.subtype A)).inv

/-- The degree-zero Tate isomorphism sends a coordinate class to its native quotient class. -/
private lemma tateH0Iso_hom_π {K : Type u} [Group K] [Fintype K] (M : Rep R K)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 M).g)) :
    (tateH0Iso M).hom (tateH0π M x) =
      Submodule.Quotient.mk
        (p := LinearMap.range (shortComplexH0 M).moduleCatToCycles)
        ⟨x.1, x.2⟩ := by
  let y : (shortComplexH0 M).moduleCatLeftHomologyData.K := ⟨x.1, x.2⟩
  change ModuleCat.Hom.hom ((shortComplexH0 M).moduleCatCyclesIso.inv ≫
    (shortComplexH0 M).homologyπ ≫ (tateH0IsoHomology M).inv ≫
      (tateH0Iso M).hom) y = _
  rw [show (tateH0IsoHomology M).inv ≫ (tateH0Iso M).hom =
      (shortComplexH0 M).moduleCatHomologyIso.hom from by
    rw [tateH0Iso, Iso.trans_hom, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]]
  rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (LinearMap.range (shortComplexH0 M).moduleCatToCycles).mkQ y = _
  rw [Submodule.mkQ_apply]

/-- Degree-zero restriction commutes with the quotient coordinate `tateH0π`. -/
lemma tateH0Res_π
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 A).g)) :
    tateH0Res A H (tateH0π A x) =
      tateH0π (Rep.res H.subtype A) (tateH0ResKer A H x) := by
  have h1 := tateH0Iso_hom_π A x
  have h2 := tateH0Iso_hom_π (Rep.res H.subtype A) (tateH0ResKer A H x)
  have happ : tateH0Res A H (tateH0π A x) =
      (tateH0Iso (Rep.res H.subtype A)).inv
        (Submodule.mapQ _ _ (tateH0ResKer A H) (tateH0ResKer_range_le A H)
          ((tateH0Iso A).hom (tateH0π A x))) := rfl
  rw [happ, h1, Submodule.mapQ_apply]
  rw [show tateH0ResKer A H ⟨x.1, x.2⟩ = tateH0ResKer A H x from rfl]
  rw [show (Submodule.Quotient.mk
      (p := LinearMap.range
        (shortComplexH0 (Rep.res H.subtype A)).moduleCatToCycles)
      (tateH0ResKer A H x)) =
    Submodule.Quotient.mk
      (p := LinearMap.range
        (shortComplexH0 (Rep.res H.subtype A)).moduleCatToCycles)
      ⟨(tateH0ResKer A H x).1, (tateH0ResKer A H x).2⟩ from rfl]
  rw [← h2, Iso.hom_inv_id_apply]

/-- A morphism of representations carries norm-zero coordinates in degree minus one to
norm-zero coordinates. -/
private def tateHm1MapKer {A B : Rep R G} (f : A ⟶ B) :
    LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 A).g) →ₗ[R]
      LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 B).g) :=
  f.hom.toLinearMap.restrict fun x hx => by
    show (Rep.norm B).hom (f.hom x) = 0
    rw [show (Rep.norm B).hom (f.hom x) = f.hom ((Rep.norm A).hom x) from
      congrArg (fun q : A ⟶ B => q.hom x) (Rep.norm_comm f)]
    have hx' : (Rep.norm A).hom x = 0 := hx
    rw [hx', map_zero]

/-- The morphism of explicit three-term complexes in degrees one, zero, and zero induced by a
morphism of representations. -/
private def shortComplexHm1Map {A B : Rep R G} (f : A ⟶ B) :
    shortComplexHm1 A ⟶ shortComplexHm1 B where
  τ₁ := groupHomology.chainsMap₁ (MonoidHom.id G) f
  τ₂ := f.toModuleCatHom
  τ₃ := f.toModuleCatHom
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    induction z using Finsupp.induction with
    | zero => simp
    | single_add g x z hg hx ih =>
        rw [map_add, map_add, ih]
        congr 1
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        have hs : groupHomology.chainsMap₁ (MonoidHom.id G) f
            (Finsupp.single g x) = Finsupp.single g (f.hom x) := by
          apply Finsupp.ext
          intro a
          simp [groupHomology.chainsMap₁]
        rw [hs, groupHomology.d₁₀_single, groupHomology.d₁₀_single]
        change B.ρ g⁻¹ (f.hom x) - f.hom x =
          f.hom (A.ρ g⁻¹ x - x)
        rw [map_sub, Rep.hom_comm_apply]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun q : A ⟶ B => q.hom x) (Rep.norm_comm f)

/-- The low-degree identification of degree-minus-one Tate cohomology with explicit homology is
natural in the representation. -/
private theorem tateHm1IsoHomology_naturality {A B : Rep R G} (f : A ⟶ B) :
    (tateCohomologyFunctor (-1)).map f ≫ (tateHm1IsoHomology B).hom =
      (tateHm1IsoHomology A).hom ≫
        ShortComplex.homologyMap (shortComplexHm1Map f) := by
  let hi : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  let hk : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  change HomologicalComplex.homologyMap (tateComplex.map f) (-1) ≫
      (tateHm1IsoHomology B).hom =
    (tateHm1IsoHomology A).hom ≫
      ShortComplex.homologyMap (shortComplexHm1Map f)
  change ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat R)
          (ComplexShape.up ℤ) (-1)).map (tateComplex.map f)) ≫
      ShortComplex.homologyMap
        ((tateComplex B).isoSc' (-2) (-1) 0 hi hk ≪≫
          scHm1Iso B).hom =
    ShortComplex.homologyMap
        ((tateComplex A).isoSc' (-2) (-1) 0 hi hk ≪≫
          scHm1Iso A).hom ≫
      ShortComplex.homologyMap (shortComplexHm1Map f)
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  have hsc :
      (HomologicalComplex.shortComplexFunctor (ModuleCat R)
          (ComplexShape.up ℤ) (-1)).map (tateComplex.map f) ≫
          ((tateComplex B).isoSc' (-2) (-1) 0 hi hk ≪≫
            scHm1Iso B).hom =
        ((tateComplex A).isoSc' (-2) (-1) 0 hi hk ≪≫
            scHm1Iso A).hom ≫ shortComplexHm1Map f := by
    let Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat R)
      (ComplexShape.up ℤ) (-2) (-1) 0).map (tateComplex.map f)
    have hsmall : Fsc ≫ (scHm1Iso B).hom =
        (scHm1Iso A).hom ≫ shortComplexHm1Map f := by
      apply ShortComplex.hom_ext
      · change (groupHomology.chainsMap (MonoidHom.id G) f).f 1 ≫
            (groupHomology.chainsIso₁ B).hom =
          (groupHomology.chainsIso₁ A).hom ≫
            groupHomology.chainsMap₁ (MonoidHom.id G) f
        exact groupHomology.chainsMap_f_1_comp_chainsIso₁
          (MonoidHom.id G) f
      · change (groupHomology.chainsMap (MonoidHom.id G) f).f 0 ≫
            (groupHomology.chainsIso₀ B).hom =
          (groupHomology.chainsIso₀ A).hom ≫ f.toModuleCatHom
        exact groupHomology.chainsMap_f_0_comp_chainsIso₀
          (MonoidHom.id G) f
      · change (groupCohomology.cochainsMap (MonoidHom.id G) f).f 0 ≫
            (groupCohomology.cochainsIso₀ B).hom =
          (groupCohomology.cochainsIso₀ A).hom ≫ f.toModuleCatHom
        exact groupCohomology.cochainsMap_f_0_comp_cochainsIso₀
          (MonoidHom.id G) f
    have hnat :
        (HomologicalComplex.shortComplexFunctor (ModuleCat R)
            (ComplexShape.up ℤ) (-1)).map (tateComplex.map f) ≫
            ((tateComplex B).isoSc' (-2) (-1) 0 hi hk).hom =
          ((tateComplex A).isoSc' (-2) (-1) 0 hi hk).hom ≫ Fsc := by
      simpa only [Fsc, HomologicalComplex.isoSc', Iso.app_hom] using
        (HomologicalComplex.natIsoSc' (ModuleCat R)
          (ComplexShape.up ℤ) (-2) (-1) 0 hi hk).hom.naturality
            (tateComplex.map f)
    simp only [Iso.trans_hom]
    calc
      _ = (((HomologicalComplex.shortComplexFunctor (ModuleCat R)
              (ComplexShape.up ℤ) (-1)).map (tateComplex.map f) ≫
            ((tateComplex B).isoSc' (-2) (-1) 0 hi hk).hom) ≫
          (scHm1Iso B).hom) := by rw [Category.assoc]
      _ = ((((tateComplex A).isoSc' (-2) (-1) 0 hi hk).hom ≫
            Fsc) ≫ (scHm1Iso B).hom) := by rw [hnat]
      _ = ((tateComplex A).isoSc' (-2) (-1) 0 hi hk).hom ≫
          (Fsc ≫ (scHm1Iso B).hom) := Category.assoc _ _ _
      _ = ((tateComplex A).isoSc' (-2) (-1) 0 hi hk).hom ≫
          ((scHm1Iso A).hom ≫ shortComplexHm1Map f) := by rw [hsmall]
      _ = _ := by rw [Category.assoc]
  rw [hsc]

/-- Mapping a degree-minus-one quotient coordinate is represented by applying the morphism to its
norm-zero representative. -/
private theorem tateHm1π_naturality {A B : Rep R G} (f : A ⟶ B)
    (x : LinearMap.ker (ModuleCat.Hom.hom (shortComplexHm1 A).g)) :
    ((tateCohomologyFunctor (-1)).map f) (tateHm1π A x) =
      tateHm1π B (tateHm1MapKer f x) := by
  apply (ModuleCat.mono_iff_injective (tateHm1IsoHomology B).hom).1 inferInstance
  have hnat := ConcreteCategory.congr_hom
    (tateHm1IsoHomology_naturality f) (tateHm1π A x)
  simp only [ConcreteCategory.comp_apply] at hnat
  simp only [tateHm1π, ConcreteCategory.comp_apply] at hnat ⊢
  rw [Iso.inv_hom_id_apply] at hnat
  rw [Iso.inv_hom_id_apply]
  rw [hnat]
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality]
  simp only [ConcreteCategory.comp_apply]
  apply congrArg (fun z ↦ (shortComplexHm1 B).homologyπ z)
  apply (ModuleCat.mono_iff_injective (shortComplexHm1 B).iCycles).1 inferInstance
  have hi := ConcreteCategory.congr_hom
    (ShortComplex.cyclesMap_i (shortComplexHm1Map f))
    ((shortComplexHm1 A).moduleCatCyclesIso.inv x)
  simp only [ConcreteCategory.comp_apply] at hi
  have hA := ConcreteCategory.congr_hom
    (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := shortComplexHm1 A)) x
  have hB := ConcreteCategory.congr_hom
    (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := shortComplexHm1 B))
      (tateHm1MapKer f x)
  simp only [ConcreteCategory.comp_apply] at hA hB
  calc
    _ = (shortComplexHm1Map f).τ₂
        ((shortComplexHm1 A).iCycles
          ((shortComplexHm1 A).moduleCatCyclesIso.inv x)) := hi
    _ = (shortComplexHm1Map f).τ₂
        ((shortComplexHm1 A).moduleCatLeftHomologyData.i x) :=
      congrArg (fun z ↦ (shortComplexHm1Map f).τ₂ z) hA
    _ = (shortComplexHm1 B).moduleCatLeftHomologyData.i (tateHm1MapKer f x) := rfl
    _ = (shortComplexHm1 B).iCycles
        ((shortComplexHm1 B).moduleCatCyclesIso.inv (tateHm1MapKer f x)) := hB.symm

/-- Restriction in Tate cohomology degree minus one is natural in the representation. -/
theorem tateHm1Res_naturality {A B : Rep R G} (f : A ⟶ B)
    (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H] :
    (tateCohomologyFunctor (-1)).map f ≫ tateHm1Res B H =
      tateHm1Res A H ≫
        (tateCohomologyFunctor (-1)).map ((Rep.resFunctor H.subtype).map f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (tateHm1π A)).1 inferInstance y
  change tateHm1Res B H
      (((tateCohomologyFunctor (-1)).map f) (tateHm1π A x)) =
    ((tateCohomologyFunctor (-1)).map ((Rep.resFunctor H.subtype).map f))
      (tateHm1Res A H (tateHm1π A x))
  rw [tateHm1π_naturality, tateHm1Res_π, tateHm1Res_π,
    tateHm1π_naturality]
  congr 1
  apply Subtype.ext
  exact (tateHm1ResAux_naturality A H f x.1).symm

/-- Restriction in degree minus one commutes with the connecting morphism into degree zero. -/
theorem tateHm1Res_delta_naturality
    (H : Subgroup G) [Fintype (G ⧸ H)] [Fintype H]
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact) :
    tateHm1Res S.X₃ H ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) (-1) =
      TateCohomology.δ hS (-1) ≫ tateH0Res S.X₁ H := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x3, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (tateHm1π S.X₃)).1 inferInstance y
  obtain ⟨x2, hx2⟩ := (Rep.epi_iff_surjective S.g).1 hS.epi_g x3.1
  have hnormker : S.g.hom ((Rep.norm S.X₂).hom x2) = 0 := by
    calc
      S.g.hom ((Rep.norm S.X₂).hom x2) =
          (Rep.norm S.X₃).hom (S.g.hom x2) :=
        congrArg (fun q : S.X₂ ⟶ S.X₃ => q.hom x2) (Rep.norm_comm S.g).symm
      _ = (Rep.norm S.X₃).hom x3.1 := by rw [hx2]
      _ = 0 := x3.2
  have hrange : LinearMap.range S.f.hom.toLinearMap =
      LinearMap.ker S.g.hom.toLinearMap :=
    (hS.exact.map (forget₂ (Rep R G) (ModuleCat R))).moduleCat_range_eq_ker
  have hmem : (Rep.norm S.X₂).hom x2 ∈
      LinearMap.ker S.g.hom.toLinearMap := hnormker
  rw [← hrange] at hmem
  obtain ⟨x1, hx1⟩ := hmem
  have hx1' : S.f.hom x1 = (Rep.norm S.X₂).hom x2 := hx1
  have hx1cycle : ModuleCat.Hom.hom (shortComplexH0 S.X₁).g x1 = 0 := by
    show x1 ∈ LinearMap.ker (ModuleCat.Hom.hom (shortComplexH0 S.X₁).g)
    rw [tateH0_ker_eq_invariants]
    intro g
    apply (Rep.mono_iff_injective S.f).1 hS.mono_f
    rw [Rep.hom_comm_apply, hx1']
    exact Representation.self_norm_apply S.X₂.ρ g x2
  let x1G : LinearMap.ker
      (ModuleCat.Hom.hom (shortComplexH0 S.X₁).g) := ⟨x1, hx1cycle⟩
  have hdeltaG : TateCohomology.δ hS (-1) (tateHm1π S.X₃ x3) =
      tateH0π S.X₁ x1G := by
    exact Rep.TateLowDegree.tateDeltaHm1H0_apply_stable hS x3 x2 hx2
      x1 hx1 hx1cycle
  let x2H : Rep.res H.subtype S.X₂ := tateHm1ResAux S.X₂ H x2
  have hx2H : ConcreteCategory.hom
      ((S.map (Rep.resFunctor H.subtype)).g) x2H =
        (tateHm1ResKer S.X₃ H x3).1 := by
    change S.g.hom (tateHm1ResAux S.X₂ H x2) =
      tateHm1ResAux S.X₃ H x3.1
    rw [tateHm1ResAux_naturality, hx2]
  have hx1H : ConcreteCategory.hom
      ((S.map (Rep.resFunctor H.subtype)).f) x1 =
        ConcreteCategory.hom (Rep.norm (Rep.res H.subtype S.X₂)) x2H := by
    change S.f.hom x1 =
      Representation.norm (Rep.res H.subtype S.X₂).ρ
        (tateHm1ResAux S.X₂ H x2)
    calc
      S.f.hom x1 = (Rep.norm S.X₂).hom x2 := hx1'
      _ = Representation.norm (Rep.res H.subtype S.X₂).ρ
          (tateHm1ResAux S.X₂ H x2) :=
        (norm_tateHm1ResAux S.X₂ H x2).symm
  have hx1cycleH : ModuleCat.Hom.hom
      (shortComplexH0 (Rep.res H.subtype S.X₁)).g x1 = 0 :=
    (tateH0ResKer S.X₁ H x1G).2
  have hdeltaH :
      TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) (-1)
          (tateHm1π (Rep.res H.subtype S.X₃)
            (tateHm1ResKer S.X₃ H x3)) =
        tateH0π (Rep.res H.subtype S.X₁) (tateH0ResKer S.X₁ H x1G) := by
    exact Rep.TateLowDegree.tateDeltaHm1H0_apply_stable
      ((Rep.shortExact_res H.subtype).2 hS)
      (tateHm1ResKer S.X₃ H x3) x2H hx2H x1 hx1H hx1cycleH
  change TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) (-1)
      (tateHm1Res S.X₃ H (tateHm1π S.X₃ x3)) =
    tateH0Res S.X₁ H
      (TateCohomology.δ hS (-1) (tateHm1π S.X₃ x3))
  rw [tateHm1Res_π, hdeltaH, hdeltaG, tateH0Res_π]

end LocalFieldBasics
