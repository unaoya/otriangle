import Otriangle.LFB.Tate.TateLowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Transport of Tate cohomology

This file transports integral Tate cohomology across an isomorphism of finite groups together
with an equivariant linear equivalence of coefficient modules. Positive and negative degrees use
the corresponding group-cohomology and group-homology transport. Degrees zero and minus one are
transported directly through the explicit low-degree short complexes.

## Main results

* `tateIsoOfMulEquiv`: Tate cohomology is invariant under compatible group and coefficient
  equivalences in every integral degree.
* `tateIsoResTop`: restriction to the top subgroup has the same Tate cohomology as the ambient
  representation.
-/

open CategoryTheory Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

variable {G : Type} [Group G] [Fintype G]

/-- Change the canonical integral module structure on the coefficient equivalence to the module
structures stored in the two representations. -/
private noncomputable def tateTransportRepLinearEquiv {G' : Type} [Group G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eM : A.V ≃ₗ[ℤ] B.V) :
    @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
      A.V B.V A.hV1.toAddCommMonoid B.hV1.toAddCommMonoid A.hV2 B.hV2 :=
  @AddEquiv.toIntLinearEquiv A.V B.V A.hV1 B.hV1 A.hV2 B.hV2 eM.toAddEquiv

/-- Transport degree-zero inhomogeneous cochains by precomposition with the group equivalence and
application of the coefficient equivalence. -/
private noncomputable def tateTransportCochainsLinearEquiv {G' : Type} [Group G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G') (eM : A.V ≃ₗ[ℤ] B.V) :
    @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
      (G → A.V) (G' → B.V)
      (@Pi.addCommGroup G (fun _ => A.V) (fun _ => A.hV1)).toAddCommMonoid
      (@Pi.addCommGroup G' (fun _ => B.V) (fun _ => B.hV1)).toAddCommMonoid
      (@Pi.Function.module G ℤ A.V _ A.hV1.toAddCommMonoid A.hV2)
      (@Pi.Function.module G' ℤ B.V _ B.hV1.toAddCommMonoid B.hV2) := by
  let eM' := tateTransportRepLinearEquiv A B eM
  let f := @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ)
    (G → A.V) (G' → B.V)
    (@Pi.addCommGroup G (fun _ => A.V) (fun _ => A.hV1)).toAddCommMonoid
    (@Pi.addCommGroup G' (fun _ => B.V) (fun _ => B.hV1)).toAddCommMonoid
    (@Pi.Function.module G ℤ A.V _ A.hV1.toAddCommMonoid A.hV2)
    (@Pi.Function.module G' ℤ B.V _ B.hV1.toAddCommMonoid B.hV2)
    { toFun := fun h g' => eM.toEquiv (h (eG.symm g'))
      map_add' := by
        intro h k
        funext x
        exact eM.map_add _ _ }
    (by
      intro r h
      funext x
      exact eM'.map_smul r _)
  exact @LinearEquiv.mk ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
    (G → A.V) (G' → B.V)
    (@Pi.addCommGroup G (fun _ => A.V) (fun _ => A.hV1)).toAddCommMonoid
    (@Pi.addCommGroup G' (fun _ => B.V) (fun _ => B.hV1)).toAddCommMonoid
    (@Pi.Function.module G ℤ A.V _ A.hV1.toAddCommMonoid A.hV2)
    (@Pi.Function.module G' ℤ B.V _ B.hV1.toAddCommMonoid B.hV2)
    f (fun h g => eM.symm.toEquiv (h (eG g)))
    (by intro h; funext g; dsimp [f]; simp)
    (by intro h; funext g; dsimp [f]; simp)

/-- Transport the explicit degree-zero norm--difference short complex through compatible group
and coefficient equivalences. -/
private noncomputable def tateH0ShortComplexIsoOfMulEquiv
    {G' : Type} [Group G'] [Fintype G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x)) :
    shortComplexH0 A ≅ shortComplexH0 B := by
  let eM' := tateTransportRepLinearEquiv A B eM
  let eCarrier : (shortComplexH0 A).X₁ ≅ (shortComplexH0 B).X₁ :=
    eM'.toModuleIso
  let eCochains : (shortComplexH0 A).X₃ ≅ (shortComplexH0 B).X₃ :=
    (tateTransportCochainsLinearEquiv A B eG eM).toModuleIso
  let eShort : shortComplexH0 A ≅ shortComplexH0 B :=
    ShortComplex.isoMk eCarrier eCarrier eCochains (by
      apply ModuleCat.hom_ext
      apply DFunLike.ext _ _
      intro x
      dsimp [eCarrier, eM', tateTransportRepLinearEquiv]
      simp only [Representation.norm, LinearMap.sum_apply]
      change (∑ g : G', B.ρ g (eM x)) = eM (∑ g : G, A.ρ g x)
      rw [map_sum]
      calc
        (∑ g : G', B.ρ g (eM x)) = ∑ g : G, B.ρ (eG g) (eM x) :=
          (Equiv.sum_comp eG.toEquiv fun g => B.ρ g (eM x)).symm
        _ = ∑ g : G, eM (A.ρ g x) := by
          apply Finset.sum_congr rfl
          intro g _
          exact (he g x).symm
      ) (by
      apply ModuleCat.hom_ext
      apply DFunLike.ext _ _
      intro x
      funext g'
      dsimp [eCarrier, eCochains, eM', tateTransportRepLinearEquiv]
      change B.ρ g' (eM x) - eM x = eM (A.ρ (eG.symm g') x - x)
      rw [map_sub, he]
      simp)
  exact eShort

/-- Transport Tate cohomology in degree zero through the explicit norm--difference short
complex. -/
private noncomputable def tateH0IsoOfMulEquiv {G' : Type} [Group G'] [Fintype G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x)) :
    tateCohomology A 0 ≅ tateCohomology B 0 :=
  tateH0IsoHomology A ≪≫
    ShortComplex.homologyMapIso (tateH0ShortComplexIsoOfMulEquiv A B eG eM he) ≪≫
    (tateH0IsoHomology B).symm

/-- Transport Tate cohomology in degree minus one through the explicit augmentation--norm short
complex. -/
private noncomputable def tateHm1IsoOfMulEquiv {G' : Type} [Group G'] [Fintype G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x)) :
    tateCohomology A (-1) ≅ tateCohomology B (-1) := by
  letI : Module ℤ A.V := A.hV2
  letI : Module ℤ B.V := B.hV2
  let eM' := tateTransportRepLinearEquiv A B eM
  let eCarrier : (shortComplexHm1 A).X₂ ≅ (shortComplexHm1 B).X₂ :=
    eM'.toModuleIso
  let eChains : (shortComplexHm1 A).X₁ ≅ (shortComplexHm1 B).X₁ :=
    (Finsupp.lcongr eG.toEquiv eM').toModuleIso
  let eShort : shortComplexHm1 A ≅ shortComplexHm1 B :=
    ShortComplex.isoMk eChains eCarrier eCarrier (by
      apply ModuleCat.hom_ext
      apply DFunLike.ext _ _
      intro x
      induction x using Finsupp.induction with
      | zero => simp
      | single_add g x f hg hx ih =>
          simp only [map_add, ih]
          dsimp [eChains, eCarrier, eM', tateTransportRepLinearEquiv]
          simp [groupHomology.d₁₀, Finsupp.lcongr_single, he]
      ) (by
      apply ModuleCat.hom_ext
      apply DFunLike.ext _ _
      intro x
      dsimp [eCarrier, eM', tateTransportRepLinearEquiv]
      simp only [Representation.norm, LinearMap.sum_apply]
      change (∑ g : G', B.ρ g (eM x)) = eM (∑ g : G, A.ρ g x)
      rw [map_sum]
      calc
        (∑ g : G', B.ρ g (eM x)) = ∑ g : G, B.ρ (eG g) (eM x) :=
          (Equiv.sum_comp eG.toEquiv fun g => B.ρ g (eM x)).symm
        _ = ∑ g : G, eM (A.ρ g x) := by
          apply Finset.sum_congr rfl
          intro g _
          exact (he g x).symm)
  exact tateHm1IsoHomology A ≪≫ ShortComplex.homologyMapIso eShort ≪≫
    (tateHm1IsoHomology B).symm

/-- A multiplicative equivalence of finite groups and an intertwining linear equivalence of
coefficients induce an isomorphism on Tate cohomology in every integral degree. -/
noncomputable def tateIsoOfMulEquiv {G' : Type} [Group G'] [Fintype G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x)) (n : ℤ) :
    tateCohomology A n ≅ tateCohomology B n := by
  let eM' : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _
      A.V B.V A.hV1.toAddCommMonoid B.hV1.toAddCommMonoid A.hV2 B.hV2 :=
    @AddEquiv.toIntLinearEquiv A.V B.V A.hV1 B.hV1 A.hV2 B.hV2 eM.toAddEquiv
  cases n with
  | ofNat n =>
      cases n with
      | zero => exact tateH0IsoOfMulEquiv A B eG eM he
      | succ n =>
          letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
          exact
            (TateCohomology.isoGroupCohomology (G := G) (n + 1)).app A ≪≫
              groupCohomology.mapIso eG eM' (by
                intro g
                exact DFunLike.ext _ _ fun x => he g x) (n + 1) ≪≫
              ((TateCohomology.isoGroupCohomology (G := G') (n + 1)).app B).symm
  | negSucc n =>
      cases n with
      | zero => exact tateHm1IsoOfMulEquiv A B eG eM he
      | succ n =>
          letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
          exact
            (TateCohomology.isoGroupHomology (G := G) (-(n + 2)) (n + 1)
                (by omega)).app A ≪≫
              groupHomology.mapIso eG eM' (by
                intro g
                exact DFunLike.ext _ _ fun x => he g x) (n + 1) ≪≫
              ((TateCohomology.isoGroupHomology (G := G') (-(n + 2)) (n + 1)
                (by omega)).app B).symm

/-- Transport through a group and coefficient equivalence carries a degree-zero Tate class
represented by `x` to the class represented by the coefficientwise image `y`.

Proved by combining `tateH0IsoHomology`, naturality of the homology projection
`ShortComplex.homologyπ_naturality`, and the carrier identification `hxy`. -/
theorem tateIsoOfMulEquiv_zero_tateH0π
    {G' : Type} [Group G'] [Fintype G']
    (A : Rep ℤ G) (B : Rep ℤ G') (eG : G ≃* G')
    (eM : A.V ≃ₗ[ℤ] B.V)
    (he : ∀ g x, eM (A.ρ g x) = B.ρ (eG g) (eM x))
    (x : (shortComplexH0 A).moduleCatLeftHomologyData.K)
    (y : (shortComplexH0 B).moduleCatLeftHomologyData.K)
    (hxy : eM x.1 = y.1) :
    (tateIsoOfMulEquiv A B eG eM he 0).hom (tateH0π A x) =
      tateH0π B y := by
  let SA := shortComplexH0 A
  let SB := shortComplexH0 B
  let eShort := tateH0ShortComplexIsoOfMulEquiv A B eG eM he
  have hzero : tateIsoOfMulEquiv A B eG eM he 0 =
      (tateH0IsoHomology A ≪≫ ShortComplex.homologyMapIso eShort ≪≫
        (tateH0IsoHomology B).symm) := by
    rfl
  rw [hzero]
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  change (tateH0IsoHomology B).inv
      (ShortComplex.homologyMap eShort.hom
        (SA.homologyπ (SA.moduleCatCyclesIso.inv x))) =
    (tateH0IsoHomology B).inv
      (SB.homologyπ (SB.moduleCatCyclesIso.inv y))
  apply congrArg (fun z => (tateH0IsoHomology B).inv z)
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  apply congrArg (fun z => SB.homologyπ z)
  apply (Preadditive.mono_iff_injective SB.iCycles).1 inferInstance
  calc
    SB.iCycles (ShortComplex.cyclesMap eShort.hom
        (SA.moduleCatCyclesIso.inv x)) =
        eShort.hom.τ₂ (SA.iCycles (SA.moduleCatCyclesIso.inv x)) := by
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom
          (ShortComplex.cyclesMap_i eShort.hom)
          (SA.moduleCatCyclesIso.inv x)
    _ = eShort.hom.τ₂ (SA.moduleCatLeftHomologyData.i x) := by
      congr 1
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom
          (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := SA)) x
    _ = eM x.1 := by rfl
    _ = SB.moduleCatLeftHomologyData.i y := hxy
    _ = SB.iCycles (SB.moduleCatCyclesIso.inv y) := by
      symm
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom
          (ShortComplex.moduleCatCyclesIso_inv_iCycles (S := SB)) y

/-- Restriction along the inclusion of the top subgroup preserves Tate cohomology. -/
noncomputable def tateIsoResTop [Fintype (⊤ : Subgroup G)]
    (A : Rep ℤ G) (n : ℤ) :
    tateCohomology (Rep.res (⊤ : Subgroup G).subtype A) n ≅
      tateCohomology A n :=
  tateIsoOfMulEquiv (Rep.res (⊤ : Subgroup G).subtype A) A
    Subgroup.topEquiv (LinearEquiv.refl ℤ A.V) (by intro g x; rfl) n

end LocalFieldBasics
