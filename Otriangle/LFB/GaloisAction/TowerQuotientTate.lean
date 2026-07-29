import Otriangle.LFB.GaloisAction.TowerQuotientUnits
import Otriangle.LFB.GaloisAction.InvGeneral

/-!
# Cohomology of quotient representations in finite Galois towers

This module transports the quotient group and invariant-unit representation attached to a finite
Galois tower into ordinary degree-two group cohomology and Tate cohomology.  It also identifies
ordinary inflation in those quotient coordinates with the concrete cohomology map induced by
restriction of automorphisms and extension of units.

## Main definitions

* `LocalFieldBasics.towerQuotientGroupCohomologyIso`: ordinary degree-two cohomology in quotient
  coordinates is ordinary cohomology of the middle-field unit representation.
* `LocalFieldBasics.towerQuotientGroupCohomologyIso_inv_inf`: after this coordinate change,
  ordinary inflation is the concrete tower map.
* `LocalFieldBasics.towerQuotientTateIso`: the corresponding degree-two Tate cohomology
  coordinate change.
-/

open CategoryTheory Rep Rep.TateLowDegree

noncomputable section

universe u

namespace LocalFieldBasics

/-- The finite structure on a quotient of a finite group used by the tower quotient coordinates. -/
noncomputable local instance towerQuotientFintype
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) : Fintype (G ⧸ N) :=
  N.fintypeQuotientOfFiniteIndex

/-- An ordinary group-cohomology map with literal functor-object source and target. -/
private noncomputable def c2MapLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    (f : G →* H) (φ : Rep.res f A ⟶ B) (n : ℕ) :
    (groupCohomology.functor R H n).obj A ⟶
      (groupCohomology.functor R G n).obj B := by
  change groupCohomology A n ⟶ groupCohomology B n
  exact groupCohomology.map f φ n

/-- Literal functoriality for composition of ordinary group-cohomology maps. -/
private theorem c2MapLiteral_comp
    {R G H K : Type u} [CommRing R] [Group G] [Group H] [Group K]
    {A : Rep R K} {B : Rep R H} {C : Rep R G}
    (f : H →* K) (g : G →* H)
    (φ : Rep.res f A ⟶ B) (ψ : Rep.res g B ⟶ C) (n : ℕ) :
    c2MapLiteral (f.comp g) ((Rep.resFunctor g).map φ ≫ ψ) n =
      c2MapLiteral f φ n ≫ c2MapLiteral g ψ n := by
  change groupCohomology.map (f.comp g)
      ((Rep.resFunctor g).map φ ≫ ψ) n =
    groupCohomology.map f φ n ≫ groupCohomology.map g ψ n
  exact groupCohomology.map_comp f g φ ψ n

/-- Literal congruence for ordinary group-cohomology maps. -/
private theorem c2MapLiteral_congr
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    {f g : G →* H} {φ : Rep.res f A ⟶ B} {ψ : Rep.res g A ⟶ B}
    (hfg : f = g) (hφψ : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℕ) :
    c2MapLiteral f φ n = c2MapLiteral g ψ n := by
  change groupCohomology.map f φ n = groupCohomology.map g ψ n
  exact groupCohomology.map_congr hfg hφψ n

/-- A group-cohomology map isomorphism with literal functor-object endpoints. -/
private noncomputable def c2MapIsoLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R H} {B : Rep R G}
    (e : G ≃* H) (e' : B.V ≃ₗ[R] A.V)
    (he : ∀ g, e'.toLinearMap ∘ₗ B.ρ g =
      A.ρ (e g) ∘ₗ e'.toLinearMap) (n : ℕ) :
    (groupCohomology.functor R G n).obj B ≅
      (groupCohomology.functor R H n).obj A := by
  change groupCohomology B n ≅ groupCohomology A n
  exact groupCohomology.mapIso e e' he n

/-- The canonical cohomology isomorphism for restriction along a group equivalence. -/
private noncomputable def c2ResEquivIsoLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    (e : G ≃* H) (A : Rep R H) (n : ℕ) :
    (groupCohomology.functor R G n).obj (Rep.res e.toMonoidHom A) ≅
      (groupCohomology.functor R H n).obj A :=
  c2MapIsoLiteral e
    (LinearEquiv.refl R (Rep.res e.toMonoidHom A).V)
    (by intro g; rfl) n

/-- The inverse restricted-representation isomorphism is the literal identity-coefficient map. -/
private theorem c2ResEquivIsoLiteral_inv
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    (e : G ≃* H) (A : Rep R H) (n : ℕ) :
    (c2ResEquivIsoLiteral e A n).inv =
      c2MapLiteral e.toMonoidHom
        (𝟙 (Rep.res e.toMonoidHom A)) n := by
  change (groupCohomology.mapIso e
      (LinearEquiv.refl R (Rep.res e.toMonoidHom A).V)
      (by intro g; rfl) n).inv =
    groupCohomology.map e.toMonoidHom
      (𝟙 (Rep.res e.toMonoidHom A)) n
  rw [groupCohomology.mapIso_inv]
  apply groupCohomology.map_congr rfl
  apply LinearMap.ext
  intro x
  rfl

/-- Ordinary inflation with literal quotient and ambient functor-object endpoints. -/
private noncomputable def c2InfLiteral
    {R G : Type u} [CommRing R] [Group G]
    (A : Rep R G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    (groupCohomology.functor R (G ⧸ N) n).obj
        (A.quotientToInvariants N) ⟶
      (groupCohomology.functor R G n).obj A := by
  change groupCohomology (A.quotientToInvariants N) n ⟶
    groupCohomology A n
  exact (groupCohomology.infNatTrans R N n).app A

/-- A representation-functor map is the literal map for the identity group homomorphism. -/
private theorem c2FunctorMap_eq_literal
    {R G : Type u} [CommRing R] [Group G]
    {A B : Rep R G} (φ : A ⟶ B) (n : ℕ) :
    (groupCohomology.functor R G n).map φ =
      c2MapLiteral (MonoidHom.id G) φ n := by
  rfl

/-- Ordinary inflation is the literal map induced by the quotient homomorphism. -/
private theorem c2InfLiteral_eq_map
    {R G : Type u} [CommRing R] [Group G]
    (A : Rep R G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    c2InfLiteral A N n =
      c2MapLiteral (QuotientGroup.mk' N)
        (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by
  rfl

/-- Ordinary degree-two cohomology of invariant top-field units, expressed in middle-field
coordinates. -/
noncomputable def towerQuotientGroupCohomologyIso
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    groupCohomology
        ((galUnits K M).quotientToInvariants (towerAutHom i).ker) 2 ≅
      groupCohomology (galUnits K E) 2 :=
  (groupCohomology.functor ℤ
      ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) 2).mapIso
        (towerQuotientUnitsRepIso i) ≪≫
    c2ResEquivIsoLiteral
      (towerAutQuotientEquiv i) (galUnits K E) 2

/-- In middle-field coordinates, ordinary quotient inflation is the concrete map induced by
restriction of automorphisms and extension of units. -/
theorem towerQuotientGroupCohomologyIso_inv_inf
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    (towerQuotientGroupCohomologyIso i).inv ≫
        (groupCohomology.infNatTrans ℤ (towerAutHom i).ker 2).app
          (galUnits K M) =
      groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2 := by
  simp only [towerQuotientGroupCohomologyIso, Iso.trans_inv,
    Functor.mapIso_inv, Category.assoc]
  rw [c2ResEquivIsoLiteral_inv]
  rw [c2FunctorMap_eq_literal]
  change c2MapLiteral (towerAutQuotientEquiv i).toMonoidHom
      (𝟙 (Rep.res (towerAutQuotientEquiv i).toMonoidHom (galUnits K E))) 2 ≫
    c2MapLiteral (MonoidHom.id
        ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker))
      (towerQuotientUnitsRepIso i).inv 2 ≫
    c2InfLiteral (galUnits K M) (towerAutHom i).ker 2 =
      groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2
  rw [c2InfLiteral_eq_map]
  rw [← c2MapLiteral_comp, ← c2MapLiteral_comp]
  apply c2MapLiteral_congr
  · apply MonoidHom.ext
    intro g
    rfl
  · apply LinearMap.ext
    intro x
    rfl

attribute [irreducible] towerQuotientGroupCohomologyIso

/-- Degree-two Tate cohomology of invariant top-field units, expressed in middle-field
coordinates. -/
noncomputable def towerQuotientTateIso
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    tateCohomology
        ((galUnits K M).quotientToInvariants (towerAutHom i).ker) 2 ≅
      tateCohomology (galUnits K E) 2 :=
  (TateCohomology.isoGroupCohomology 2).app
      ((galUnits K M).quotientToInvariants (towerAutHom i).ker) ≪≫
    towerQuotientGroupCohomologyIso i ≪≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnits K E)).symm

attribute [irreducible] towerQuotientTateIso

/-- Re-express an ordinary cohomology morphism with literal functor-object endpoints. -/
private noncomputable def c2HomLiteral
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R G} {B : Rep R H} {n : ℕ}
    (f : groupCohomology A n ⟶ groupCohomology B n) :
    (groupCohomology.functor R G n).obj A ⟶
      (groupCohomology.functor R H n).obj B := by
  change groupCohomology A n ⟶ groupCohomology B n
  exact f

/-- A morphism equality acts pointwise in literal ordinary-cohomology objects. -/
private theorem c2HomEq_apply_literal
    {R G H : Type u} [CommRing R] [Group G] [Group H]
    {A : Rep R G} {B : Rep R H} {n : ℕ}
    {f g : groupCohomology A n ⟶ groupCohomology B n}
    (h : f = g)
    (x : ↑((groupCohomology.functor R G n).obj A)) :
    c2HomLiteral f x = c2HomLiteral g x := by
  exact ConcreteCategory.congr_hom (congrArg c2HomLiteral h) x

/-- The tower ordinary comparison, evaluated after fixing literal cohomology objects. -/
private theorem towerQuotientGroupCohomologyIso_inv_inf_apply_literal
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : ↑((groupCohomology.functor ℤ (E ≃ₐ[K] E) 2).obj
      (galUnits K E))) :
    c2HomLiteral
        ((towerQuotientGroupCohomologyIso i).inv ≫
          (groupCohomology.infNatTrans ℤ (towerAutHom i).ker 2).app
            (galUnits K M)) x =
      c2HomLiteral
        (groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2) x := by
  exact c2HomEq_apply_literal
    (towerQuotientGroupCohomologyIso_inv_inf i) x

/-- Applying ordinary comparison after Tate inflation cancels the target comparison inverse. -/
private theorem c2bTateInfH2_toGroup
    {G : Type} [Group G] [Fintype G] (A : Rep ℤ G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (x : ↑(tateCohomology (A.quotientToInvariants N) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app A).hom
        (tateInfH2 A N x) =
      (groupCohomology.infNatTrans ℤ N 2).app A
        (((TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app A).hom
      (((TateCohomology.isoGroupCohomology 2).app A).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app A).inv_hom_id_apply _

/-- The inverse quotient Tate coordinates cancel their quotient comparison component. -/
private theorem c2bTowerQuotientTateIso_inv_toGroup
    {K E M : Type} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : ↑(tateCohomology (galUnits K E) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        ((galUnits K M).quotientToInvariants (towerAutHom i).ker)).hom
        ((towerQuotientTateIso i).inv x) =
      (towerQuotientGroupCohomologyIso i).inv
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits K E)).hom x) := by
  unfold towerQuotientTateIso
  change ((TateCohomology.isoGroupCohomology 2).app
      ((galUnits K M).quotientToInvariants (towerAutHom i).ker)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        ((galUnits K M).quotientToInvariants (towerAutHom i).ker)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying ordinary comparison after concrete tower inflation cancels the target comparison
inverse. -/
private theorem c2bUnramifiedTateInf_toGroup
    {K E M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    (i : E →ₐ[K] M)
    (x : ↑(tateCohomology (galUnits K E) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnits K M)).hom
        (unramifiedTateInf i x) =
      groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnits K E)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnits K M)).hom
      (((TateCohomology.isoGroupCohomology 2).app (galUnits K M)).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app
    (galUnits K M)).inv_hom_id_apply _

/-- The positive-degree Tate comparison is injective on points. -/
private theorem c2bTateComparisonHom_injective
    {G : Type} [Group G] [Fintype G] (A : Rep ℤ G) :
    Function.Injective
      ((TateCohomology.isoGroupCohomology 2).app A).hom := by
  intro x y hxy
  have h := congrArg
    (fun z => ((TateCohomology.isoGroupCohomology 2).app A).inv z) hxy
  simpa only [Iso.hom_inv_id_apply] using h

/-- Quotient-model inflation is tower inflation in middle-field unit coordinates. -/
theorem towerQuotientTateInf_eq_unramifiedTateInf
    {K E M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    (i : E →ₐ[K] M) :
    ((towerQuotientTateIso i).inv ≫
        tateInfH2 (galUnits K M) (towerAutHom i).ker).hom.toAddMonoidHom =
      unramifiedTateInf i := by
  apply AddMonoidHom.ext
  intro x
  apply c2bTateComparisonHom_injective (galUnits K M)
  change ((TateCohomology.isoGroupCohomology 2).app
      (galUnits K M)).hom
      (tateInfH2 (galUnits K M) (towerAutHom i).ker
        ((towerQuotientTateIso i).inv x)) =
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnits K M)).hom
      (unramifiedTateInf i x)
  rw [c2bTateInfH2_toGroup]
  rw [c2bTowerQuotientTateIso_inv_toGroup i x]
  rw [c2bUnramifiedTateInf_toGroup i x]
  change c2HomLiteral
      ((towerQuotientGroupCohomologyIso i).inv ≫
        (groupCohomology.infNatTrans ℤ (towerAutHom i).ker 2).app
          (galUnits K M))
      (((TateCohomology.isoGroupCohomology 2).app
        (galUnits K E)).hom x) =
    c2HomLiteral
      (groupCohomology.map (towerAutHom i) (towerUnitsHom i) 2)
      (((TateCohomology.isoGroupCohomology 2).app
        (galUnits K E)).hom x)
  exact towerQuotientGroupCohomologyIso_inv_inf_apply_literal i _


/-! ## Tower quotient coordinates over an arbitrary integer coefficient ring

`groupCohomology` and `tateCohomology` force the coefficient ring, the group and the carrier into
one universe, so the statements above are pinned to a base field in `Type 0`.  The companions
below carry the same coordinates over an arbitrary `IsIntegerCoeffRing`. -/

section OfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- Ordinary degree-two cohomology of invariant top-field units over an integer coefficient ring,
expressed in middle-field coordinates. -/
noncomputable def towerQuotientGroupCohomologyIsoOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    groupCohomology
        ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker) 2 ≅
      groupCohomology (galUnitsOfCoeff R K E) 2 :=
  (groupCohomology.functor R
      ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker) 2).mapIso
        (towerQuotientUnitsRepIsoOfCoeff R i) ≪≫
    c2ResEquivIsoLiteral
      (towerAutQuotientEquiv i) (galUnitsOfCoeff R K E) 2

/-- In middle-field coordinates, ordinary quotient inflation over an integer coefficient ring is
the concrete map induced by restriction of automorphisms and extension of units. -/
theorem towerQuotientGroupCohomologyIsoOfCoeff_inv_inf
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    (towerQuotientGroupCohomologyIsoOfCoeff R i).inv ≫
        (groupCohomology.infNatTrans R (towerAutHom i).ker 2).app
          (galUnitsOfCoeff R K M) =
      groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2 := by
  simp only [towerQuotientGroupCohomologyIsoOfCoeff, Iso.trans_inv,
    Functor.mapIso_inv, Category.assoc]
  rw [c2ResEquivIsoLiteral_inv]
  rw [c2FunctorMap_eq_literal]
  change c2MapLiteral (towerAutQuotientEquiv i).toMonoidHom
      (𝟙 (Rep.res (towerAutQuotientEquiv i).toMonoidHom
        (galUnitsOfCoeff R K E))) 2 ≫
    c2MapLiteral (MonoidHom.id
        ((M ≃ₐ[K] M) ⧸ (towerAutHom i).ker))
      (towerQuotientUnitsRepIsoOfCoeff R i).inv 2 ≫
    c2InfLiteral (galUnitsOfCoeff R K M) (towerAutHom i).ker 2 =
      groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2
  rw [c2InfLiteral_eq_map]
  rw [← c2MapLiteral_comp, ← c2MapLiteral_comp]
  apply c2MapLiteral_congr
  · apply MonoidHom.ext
    intro g
    rfl
  · apply LinearMap.ext
    intro x
    rfl

attribute [irreducible] towerQuotientGroupCohomologyIsoOfCoeff

/-- Degree-two Tate cohomology of invariant top-field units over an integer coefficient ring,
expressed in middle-field coordinates. -/
noncomputable def towerQuotientTateIsoOfCoeff
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M) :
    tateCohomology
        ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker) 2 ≅
      tateCohomology (galUnitsOfCoeff R K E) 2 :=
  (TateCohomology.isoGroupCohomology 2).app
      ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker) ≪≫
    towerQuotientGroupCohomologyIsoOfCoeff R i ≪≫
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R K E)).symm

attribute [irreducible] towerQuotientTateIsoOfCoeff

/-- The tower ordinary comparison over an integer coefficient ring, evaluated after fixing
literal cohomology objects. -/
private theorem towerQuotientGroupCohomologyIsoOfCoeff_inv_inf_apply_literal
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : ↑((groupCohomology.functor R (E ≃ₐ[K] E) 2).obj
      (galUnitsOfCoeff R K E))) :
    c2HomLiteral
        ((towerQuotientGroupCohomologyIsoOfCoeff R i).inv ≫
          (groupCohomology.infNatTrans R (towerAutHom i).ker 2).app
            (galUnitsOfCoeff R K M)) x =
      c2HomLiteral
        (groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2) x := by
  exact c2HomEq_apply_literal
    (towerQuotientGroupCohomologyIsoOfCoeff_inv_inf R i) x

omit [IsIntegerCoeffRing R] in
/-- Applying ordinary comparison after Tate inflation cancels the target comparison inverse,
over an integer coefficient ring. -/
private theorem c2bTateInfH2OfCoeff_toGroup
    {G : Type u} [Group G] [Fintype G] (A : Rep R G)
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (x : ↑(tateCohomology (A.quotientToInvariants N) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app A).hom
        (tateInfH2 A N x) =
      (groupCohomology.infNatTrans R N 2).app A
        (((TateCohomology.isoGroupCohomology 2).app
          (A.quotientToInvariants N)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app A).hom
      (((TateCohomology.isoGroupCohomology 2).app A).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app A).inv_hom_id_apply _

/-- The inverse quotient Tate coordinates over an integer coefficient ring cancel their quotient
comparison component. -/
private theorem c2bTowerQuotientTateIsoOfCoeff_inv_toGroup
    {K E M : Type u} [Field K] [Field E] [Field M]
    [Algebra K E] [Algebra K M]
    [FiniteDimensional K E] [FiniteDimensional K M]
    [IsGalois K E] [IsGalois K M]
    (i : E →ₐ[K] M)
    (x : ↑(tateCohomology (galUnitsOfCoeff R K E) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app
        ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker)).hom
        ((towerQuotientTateIsoOfCoeff R i).inv x) =
      (towerQuotientGroupCohomologyIsoOfCoeff R i).inv
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R K E)).hom x) := by
  unfold towerQuotientTateIsoOfCoeff
  change ((TateCohomology.isoGroupCohomology 2).app
      ((galUnitsOfCoeff R K M).quotientToInvariants (towerAutHom i).ker)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        ((galUnitsOfCoeff R K M).quotientToInvariants
          (towerAutHom i).ker)).inv _) = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- Applying ordinary comparison after concrete tower inflation over an integer coefficient ring
cancels the target comparison inverse. -/
private theorem c2bUnramifiedTateInfOfCoeff_toGroup
    {K E M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    (i : E →ₐ[K] M)
    (x : ↑(tateCohomology (galUnitsOfCoeff R K E) 2)) :
    ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R K M)).hom
        (unramifiedTateInfOfCoeff R i x) =
      groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2
        (((TateCohomology.isoGroupCohomology 2).app
          (galUnitsOfCoeff R K E)).hom x) := by
  change ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R K M)).hom
      (((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff R K M)).inv _) = _
  exact ((TateCohomology.isoGroupCohomology 2).app
    (galUnitsOfCoeff R K M)).inv_hom_id_apply _

omit [IsIntegerCoeffRing R] in
/-- The positive-degree Tate comparison is injective on points, over an integer coefficient
ring. -/
private theorem c2bTateComparisonHomOfCoeff_injective
    {G : Type u} [Group G] [Fintype G] (A : Rep R G) :
    Function.Injective
      ((TateCohomology.isoGroupCohomology 2).app A).hom := by
  intro x y hxy
  have h := congrArg
    (fun z => ((TateCohomology.isoGroupCohomology 2).app A).inv z) hxy
  simpa only [Iso.hom_inv_id_apply] using h

/-- Quotient-model inflation is tower inflation in middle-field unit coordinates, over an integer
coefficient ring. -/
theorem towerQuotientTateInfOfCoeff_eq_unramifiedTateInfOfCoeff
    {K E M : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    [ValuativeExtension K E]
    [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [ValuativeExtension K M]
    (i : E →ₐ[K] M) :
    ((towerQuotientTateIsoOfCoeff R i).inv ≫
        tateInfH2 (galUnitsOfCoeff R K M)
          (towerAutHom i).ker).hom.toAddMonoidHom =
      unramifiedTateInfOfCoeff R i := by
  apply AddMonoidHom.ext
  intro x
  apply c2bTateComparisonHomOfCoeff_injective R (galUnitsOfCoeff R K M)
  change ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R K M)).hom
      (tateInfH2 (galUnitsOfCoeff R K M) (towerAutHom i).ker
        ((towerQuotientTateIsoOfCoeff R i).inv x)) =
    ((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R K M)).hom
      (unramifiedTateInfOfCoeff R i x)
  rw [c2bTateInfH2OfCoeff_toGroup]
  rw [c2bTowerQuotientTateIsoOfCoeff_inv_toGroup R i x]
  rw [c2bUnramifiedTateInfOfCoeff_toGroup R i x]
  change c2HomLiteral
      ((towerQuotientGroupCohomologyIsoOfCoeff R i).inv ≫
        (groupCohomology.infNatTrans R (towerAutHom i).ker 2).app
          (galUnitsOfCoeff R K M))
      (((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff R K E)).hom x) =
    c2HomLiteral
      (groupCohomology.map (towerAutHom i) (towerUnitsHomOfCoeff R i) 2)
      (((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff R K E)).hom x)
  exact towerQuotientGroupCohomologyIsoOfCoeff_inv_inf_apply_literal R i _

end OfCoeff

end LocalFieldBasics
