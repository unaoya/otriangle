import Otriangle.LFB.GaloisAction.GaloisLocalExtension
import Otriangle.LFB.GaloisAction.UnramifiedUniformizer

/-!
# Degree-one Tate cohomology of integer units in an unramified extension

For an unramified finite Galois extension of nonarchimedean local fields, the valuation sequence
splits equivariantly: a base-field unit of normalized order one yields a section of the valuation
map after scalar extension.  Applying degree-zero Tate cohomology makes the valuation map a split
epimorphism, so its connecting morphism vanishes.  Exactness and Tate Hilbert 90 then give the
vanishing of degree-one Tate cohomology of the integer units.

This argument is characteristic-independent and uses neither principal-unit norm surjectivity nor
analytic logarithm/exponential methods.
-/

open ValuativeRel CategoryTheory
open scoped ValuativeRel

noncomputable section

namespace LocalFieldBasics

variable {k L : Type}
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [ValuativeExtension k L]

/-- For an unramified finite Galois extension, degree-one Tate cohomology of the integer units
vanishes. -/
theorem isZero_tate_integerUnits_one_of_unramified
    (h : IsUnramifiedLocalExt k L) :
    Limits.IsZero (tateCohomology (galIntegerUnits k L) 1) := by
  change Limits.IsZero (tateCohomology (valShortComplex k L).X₁ 1)
  obtain ⟨u, hu⟩ := ordHom_surjective (L := k) (Multiplicative.ofAdd (1 : ℤ))
  let uL : Lˣ := Units.map (algebraMap k L).toMonoidHom u
  have huL : ordHom L uL = Multiplicative.ofAdd (1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    rw [show uL = Units.map (algebraMap k L).toMonoidHom u from rfl,
      ordHom_map_eq_ramificationIdx u, ramificationIdx'_eq_one_of_unramified h, hu]
    simp
  let sA : ULift ℤ →+ Additive Lˣ :=
    { toFun := fun n => Additive.ofMul (uL ^ n.down)
      map_zero' := by simp
      map_add' := by
        intro a b
        apply Additive.toMul.injective
        exact zpow_add uL a.down b.down }
  let s : Rep.trivial ℤ (L ≃ₐ[k] L) (ULift ℤ) ⟶ galUnits k L :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
      (Rep.trivial ℤ (L ≃ₐ[k] L) (ULift ℤ)).ρ (galUnits k L).ρ
      sA.toIntLinearMap
      (by
        intro g n
        rw [Rep.trivial_ρ]
        simp only [LinearMap.id_apply]
        let a : (galUnits k L) := Additive.ofMul uL
        change n.down • a = (galUnits k L).ρ g (n.down • a)
        rw [map_zsmul]
        have ha : (galUnits k L).ρ g a = a := by
          dsimp [a]
          apply Additive.toMul.injective
          apply Units.ext
          change ((g • uL : Lˣ) : L) = (uL : L)
          rw [coe_galSMulUnits]
          simp [uL]
        rw [ha])
  have hs : s ≫ valOrdHom k L = 𝟙 _ := by
    ext n
    change Multiplicative.toAdd (ordHom L (uL ^ n.down)) = n.down
    rw [map_zpow, huL]
    simp
  let f := (tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[k] L) 0).map (valOrdHom k L)
  let sf := (tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[k] L) 0).map s
  have hsf : sf ≫ f = 𝟙 _ := by
    dsimp [sf, f]
    rw [← Functor.map_comp, hs]
    exact (tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[k] L) 0).map_id _
  letI : IsSplitEpi f := ⟨⟨sf, hsf⟩⟩
  have hδ : TateCohomology.δ (valShortComplex_shortExact k L) 0 = 0 := by
    apply (TateCohomology.exact₃ (valShortComplex_shortExact k L) 0).epi_f_iff.mp
    change Epi f
    infer_instance
  have hg :
      (tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[k] L) 1).map (valInclHom k L) = 0 :=
    (tate_one_units_isZero (k := k) (L := L)).eq_of_tgt _ _
  simpa using
    (TateCohomology.exact₁ (valShortComplex_shortExact k L) 0).isZero_X₂ hδ hg

end LocalFieldBasics
