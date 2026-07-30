import Otriangle.LFB.GaloisAction.FiniteArtin
import Otriangle.LFB.GaloisAction.FieldNormOrder
import Otriangle.LFB.GaloisAction.UnramifiedCarryClass
import Otriangle.LFB.GaloisAction.UnramifiedFundamentalClassComparison
import Otriangle.LFB.Tate.NakayamaDimensionShift
import Otriangle.LFB.Tate.NakayamaRepresentative

/-!
# The finite Artin map on an unramified layer

This module computes the Frobenius-normalized cyclic coordinate of the finite local Artin map on
an unramified abelian extension.  The coordinate is the base-field order reduced modulo the
extension degree, with the sign convention already carried by `ordHom`.
-/

open CategoryTheory Rep Rep.TateLowDegree
open ValuativeRel

noncomputable section

namespace LocalFieldBasics

/-- On a finite unramified abelian extension, the Frobenius coordinate of the finite Artin map is
the base-field order reduced modulo the extension degree. -/
theorem finiteArtinHom_unramifiedGalZMod
    {K E : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (hE : IsUnramifiedLocalExt K E) (x : Kˣ) :
    unramifiedGalZMod hE
        (finiteArtinHom (K := K) (E := E) p x) =
      Multiplicative.ofAdd
        (((Multiplicative.toAdd (ordHom K x) : ℤ) :
          ZMod (Module.finrank K E))) := by
  letI : FiniteDimensional ℚ_[p] E := FiniteDimensional.trans ℚ_[p] K E
  letI : NeZero (Module.finrank K E) := ⟨Module.finrank_pos.ne'⟩
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let g : E ≃ₐ[K] E := finiteArtinHom (K := K) (E := E) p x
  let yE : Additive Eˣ :=
    nakayamaCocycleSum (galUnits K E) (unramifiedCarryCocycle p hE) g
  let hy : LinearMap.ker
      (ModuleCat.Hom.hom (Rep.TateLowDegree.shortComplexH0 (galUnits K E)).g) :=
    ⟨yE, by
      rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact nakayamaCocycleSum_mem_invariants
        (galUnits K E) (unramifiedCarryCocycle p hE) g⟩
  have hnormOrd (v : Eˣ) :
      Multiplicative.toAdd
          (ordHom K (fieldNormUnits (k := K) (L := E) v)) =
        (Module.finrank K E : ℤ) *
          Multiplicative.toAdd (ordHom E v) := by
    have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext K E
    rw [ramificationIdx'_eq_one_of_unramified hE, one_mul] at hfund
    rw [ordHom_fieldNormUnits, hfund]
  let ordMod : Kˣ →* Multiplicative (ZMod (Module.finrank K E)) :=
    { toFun := fun u => Multiplicative.ofAdd
        (((Multiplicative.toAdd (ordHom K u) : ℤ) :
          ZMod (Module.finrank K E)))
      map_one' := by simp
      map_mul' := by
        intro u v
        apply Multiplicative.toAdd.injective
        simp }
  let H : Subgroup Kˣ :=
    (Units.map (Algebra.norm K : E →* K)).range
  have hnormKer : H ≤ ordMod.ker := by
    rintro u ⟨v, rfl⟩
    change Multiplicative.ofAdd
        (((Multiplicative.toAdd
          (ordHom K (fieldNormUnits (k := K) (L := E) v)) : ℤ) :
            ZMod (Module.finrank K E))) = 1
    apply Multiplicative.toAdd.injective
    change (((Multiplicative.toAdd
      (ordHom K (fieldNormUnits (k := K) (L := E) v)) : ℤ) :
        ZMod (Module.finrank K E))) = 0
    rw [hnormOrd]
    simp
  let qOrd : (Kˣ ⧸ H) →* Multiplicative (ZMod (Module.finrank K E)) :=
    QuotientGroup.lift H ordMod hnormKer
  have hqOrd_mk (u : Kˣ) :
      qOrd ((QuotientGroup.mk' H) u) =
        Multiplicative.ofAdd
          (((Multiplicative.toAdd (ordHom K u) : ℤ) :
            ZMod (Module.finrank K E))) := by
    exact QuotientGroup.lift_mk' H hnormKer u
  let aG : tateCohomology
      (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2) :=
    tateMinusTwoTrivialIsoAbelianization.symm
      (Additive.ofMul (Abelianization.of g))
  have hexplicit :
      explicitUnramifiedFundamentalClass p hE =
        ((TateCohomology.isoGroupCohomology 2).app (galUnits K E)).inv
          (groupCohomology.H2π (galUnits K E)
            (unramifiedCarryCocycle p hE)) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app (galUnits K E)).hom).mp
        inferInstance
    rw [((TateCohomology.isoGroupCohomology 2).app
      (galUnits K E)).inv_hom_id_apply]
    exact explicitUnramifiedFundamentalClass_toGroupCohomology p hE
  have hCarryH0 :
      nakayamaDimensionShift (galUnits K E)
          (fundamentalClassGeneral (k := K) (L := E) p) aG =
        Rep.TateLowDegree.tateH0π (galUnits K E) hy := by
    rw [← explicitUnramifiedFundamentalClass_eq_fundamentalClassGeneral p hE]
    rw [← nakayamaMap_eq_dimensionShift]
    rw [hexplicit]
    rw [nakayamaMap_apply_of_representative]
    dsimp only [aG]
    rw [tateMinusTwoTrivialIsoAbelianization.apply_symm_apply]
    rfl
  let q : Kˣ ⧸ H := (QuotientGroup.mk' H) x
  let eQ0 : Additive (Kˣ ⧸ H) ≃+
      ↑(tateCohomology (galUnits K E) 0) :=
    (tate_zero_units_iso_normQuotient
      (k := K) (L := E)).symm.toLinearEquiv.toAddEquiv
  let eNak : ↑(tateCohomology (galUnits K E) 0) ≃+
      ↑(tateCohomology
        (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2)) :=
    (tateNakayamaLocalGeneralIso
      (k := K) (L := E) p).symm.toLinearEquiv.toAddEquiv
  let eAb : ↑(tateCohomology
      (Rep.trivial ℤ (E ≃ₐ[K] E) (ULift.{0} ℤ)) (-2)) ≃+
      Additive (Abelianization (E ≃ₐ[K] E)) :=
    tateMinusTwoTrivialIsoAbelianization
  let eComm : Additive (Abelianization (E ≃ₐ[K] E)) ≃+
      Additive (E ≃ₐ[K] E) :=
    MulEquiv.toAdditive (Abelianization.equivOfComm.symm)
  have he :
      finiteArtinQuotientAddEquiv (K := K) (E := E) p
          (Additive.ofMul q) = Additive.ofMul g := by
    apply Additive.toMul.injective
    dsimp only [g, q, H]
    exact (finiteArtinHom_apply (K := K) (E := E) p x).symm
  change eComm (eAb (eNak (eQ0 (Additive.ofMul q)))) =
    Additive.ofMul g at he
  have he1 := congrArg eComm.symm he
  have he1raw :
      eAb (eNak (eQ0 (Additive.ofMul q))) =
        eComm.symm (Additive.ofMul g) := by
    simpa only [eComm.symm_apply_apply] using he1
  have heComm :
      eComm.symm (Additive.ofMul g) =
        Additive.ofMul (Abelianization.of g) := by
    simp [eComm]
  have he1' :
      eAb (eNak (eQ0 (Additive.ofMul q))) =
        Additive.ofMul (Abelianization.of g) := by
    exact he1raw.trans heComm
  have he2 := congrArg eAb.symm he1'
  have he2' : eNak (eQ0 (Additive.ofMul q)) = aG := by
    simpa [eAb, aG] using he2
  have hFiniteH0 :
      eQ0 (Additive.ofMul q) =
        nakayamaDimensionShift (galUnits K E)
          (fundamentalClassGeneral (k := K) (L := E) p) aG := by
    calc
      _ = (tateNakayamaLocalGeneralIso (k := K) (L := E) p).hom
          (eNak (eQ0 (Additive.ofMul q))) := by
            change _ = (tateNakayamaLocalGeneralIso
              (k := K) (L := E) p).hom
                ((tateNakayamaLocalGeneralIso
                  (k := K) (L := E) p).inv (eQ0 (Additive.ofMul q)))
            rw [((tateNakayamaLocalGeneralIso
              (k := K) (L := E) p)).inv_hom_id_apply]
      _ = (tateNakayamaLocalGeneralIso (k := K) (L := E) p).hom aG := by
            exact congrArg
              (tateNakayamaLocalGeneralIso (k := K) (L := E) p).hom he2'
      _ = _ := by rw [tateNakayamaLocalGeneralIso_hom]
  have hH0 :
      eQ0 (Additive.ofMul q) =
        Rep.TateLowDegree.tateH0π (galUnits K E) hy :=
    hFiniteH0.trans hCarryH0
  obtain ⟨u, hu, hcoord⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_rep
      (k := K) (L := E) hy
  have hquot : q = (QuotientGroup.mk' H) u := by
    apply Additive.ofMul.injective
    calc
      Additive.ofMul q =
          (tate_zero_units_iso_normQuotient
            (k := K) (L := E)).hom (eQ0 (Additive.ofMul q)) := by
              change _ = (tate_zero_units_iso_normQuotient
                (k := K) (L := E)).hom
                  ((tate_zero_units_iso_normQuotient
                    (k := K) (L := E)).inv (Additive.ofMul q))
              exact ((tate_zero_units_iso_normQuotient
                (k := K) (L := E)).inv_hom_id_apply _).symm
      _ = (tate_zero_units_iso_normQuotient
            (k := K) (L := E)).hom
          (Rep.TateLowDegree.tateH0π (galUnits K E) hy) :=
        congrArg (tate_zero_units_iso_normQuotient
          (k := K) (L := E)).hom hH0
      _ = Additive.ofMul ((QuotientGroup.mk' H) u) := by
        simpa only [H] using hcoord
  have hyVal :
      Multiplicative.toAdd (ordHom E yE.toMul) =
        ((unramifiedExponentCocycle hE g).val : ℤ) := by
    have hv := congrArg ULift.down
      (unramifiedCarry_nakayamaCocycleSum_val p hE g)
    change Multiplicative.toAdd
        (ordHom E (Additive.toMul
          (nakayamaCocycleSum (galUnits K E)
            (unramifiedCarryCocycle p hE) g))) =
      ((unramifiedExponentCocycle hE g).val : ℤ) at hv
    simpa only [yE] using hv
  have huOrd :
      Multiplicative.toAdd (ordHom K u) =
        ((unramifiedExponentCocycle hE g).val : ℤ) := by
    have hv := congrArg
      (fun w : Eˣ => Multiplicative.toAdd (ordHom E w)) hu
    rw [ordHom_map_eq_ramificationIdx,
      ramificationIdx'_eq_one_of_unramified hE] at hv
    simp only [Nat.cast_one, one_mul] at hv
    change Multiplicative.toAdd (ordHom K u) =
      Multiplicative.toAdd (ordHom E yE.toMul) at hv
    exact hv.trans hyVal
  have hqOrd_u :
      qOrd ((QuotientGroup.mk' H) u) = unramifiedGalZMod hE g := by
    rw [hqOrd_mk]
    apply Multiplicative.toAdd.injective
    change (((Multiplicative.toAdd (ordHom K u) : ℤ) :
      ZMod (Module.finrank K E))) = unramifiedExponentCocycle hE g
    rw [huOrd]
    simpa only [Int.cast_natCast] using
      (ZMod.natCast_zmod_val (unramifiedExponentCocycle hE g))
  change unramifiedGalZMod hE g =
    Multiplicative.ofAdd
      (((Multiplicative.toAdd (ordHom K x) : ℤ) :
        ZMod (Module.finrank K E)))
  calc
    _ = qOrd ((QuotientGroup.mk' H) u) := hqOrd_u.symm
    _ = qOrd q := congrArg qOrd hquot.symm
    _ = qOrd ((QuotientGroup.mk' H) x) := by rfl
    _ = _ := hqOrd_mk x

/-! ## The unramified coordinate over an arbitrary integer coefficient ring

The computation above pins the base field to `Type 0`.  The companion below runs the same
computation over an arbitrary `IsIntegerCoeffRing`, and hence for a base field in any universe.
-/

section OfCoeff

universe u

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]

/-- **On a finite unramified abelian extension the Frobenius coordinate of the finite Artin map
over an arbitrary integer coefficient ring is the base-field order reduced modulo the extension
degree.**  This is `finiteArtinHom_unramifiedGalZMod` for a base field in any universe. -/
theorem finiteArtinHomOfCoeff_unramifiedGalZMod
    {K E : Type u}
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]
    [ValuativeExtension K E]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    [IsScalarTower ℚ_[p] K E]
    [FiniteDimensional ℚ_[p] K] [ValuativeExtension ℚ_[p] E]
    (hE : IsUnramifiedLocalExt K E) (x : Kˣ) :
    unramifiedGalZMod hE
        (finiteArtinHomOfCoeff R (K := K) (E := E) p x) =
      Multiplicative.ofAdd
        (((Multiplicative.toAdd (ordHom K x) : ℤ) :
          ZMod (Module.finrank K E))) := by
  letI : FiniteDimensional ℚ_[p] E := FiniteDimensional.trans ℚ_[p] K E
  letI : NeZero (Module.finrank K E) := ⟨Module.finrank_pos.ne'⟩
  letI : CommGroup (E ≃ₐ[K] E) :=
    { (inferInstance : Group (E ≃ₐ[K] E)) with
      mul_comm := IsMulCommutative.is_comm.comm }
  let g : E ≃ₐ[K] E := finiteArtinHomOfCoeff R (K := K) (E := E) p x
  let yE : Additive Eˣ :=
    nakayamaCocycleSum (galUnitsOfCoeff R K E)
      (unramifiedCarryCocycleOfCoeff R 0 hE) g
  let hy : LinearMap.ker
      (ModuleCat.Hom.hom
        (Rep.TateLowDegree.shortComplexH0 (galUnitsOfCoeff R K E)).g) :=
    ⟨yE, by
      rw [Rep.TateLowDegree.tateH0_ker_eq_invariants]
      exact nakayamaCocycleSum_mem_invariants
        (galUnitsOfCoeff R K E) (unramifiedCarryCocycleOfCoeff R 0 hE) g⟩
  have hnormOrd (v : Eˣ) :
      Multiplicative.toAdd
          (ordHom K (fieldNormUnits (k := K) (L := E) v)) =
        (Module.finrank K E : ℤ) *
          Multiplicative.toAdd (ordHom E v) := by
    have hfund := finrank_eq_ramificationIdx_mul_inertiaDeg_ext K E
    rw [ramificationIdx'_eq_one_of_unramified hE, one_mul] at hfund
    rw [ordHom_fieldNormUnits, hfund]
  let ordMod : Kˣ →* Multiplicative (ZMod (Module.finrank K E)) :=
    { toFun := fun u => Multiplicative.ofAdd
        (((Multiplicative.toAdd (ordHom K u) : ℤ) :
          ZMod (Module.finrank K E)))
      map_one' := by simp
      map_mul' := by
        intro u v
        apply Multiplicative.toAdd.injective
        simp }
  let H : Subgroup Kˣ :=
    (Units.map (Algebra.norm K : E →* K)).range
  have hnormKer : H ≤ ordMod.ker := by
    rintro u ⟨v, rfl⟩
    change Multiplicative.ofAdd
        (((Multiplicative.toAdd
          (ordHom K (fieldNormUnits (k := K) (L := E) v)) : ℤ) :
            ZMod (Module.finrank K E))) = 1
    apply Multiplicative.toAdd.injective
    change (((Multiplicative.toAdd
      (ordHom K (fieldNormUnits (k := K) (L := E) v)) : ℤ) :
        ZMod (Module.finrank K E))) = 0
    rw [hnormOrd]
    simp
  let qOrd : (Kˣ ⧸ H) →* Multiplicative (ZMod (Module.finrank K E)) :=
    QuotientGroup.lift H ordMod hnormKer
  have hqOrd_mk (u : Kˣ) :
      qOrd ((QuotientGroup.mk' H) u) =
        Multiplicative.ofAdd
          (((Multiplicative.toAdd (ordHom K u) : ℤ) :
            ZMod (Module.finrank K E))) := by
    exact QuotientGroup.lift_mk' H hnormKer u
  let aG : tateCohomology
      (Rep.trivial R (E ≃ₐ[K] E) (ULift.{u} R)) (-2) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral.symm
      (Additive.ofMul (Abelianization.of g))
  have hexplicit :
      explicitUnramifiedFundamentalClassOfCoeff_of_unramified R hE =
        ((TateCohomology.isoGroupCohomology 2).app (galUnitsOfCoeff R K E)).inv
          (groupCohomology.H2π (galUnitsOfCoeff R K E)
            (unramifiedCarryCocycleOfCoeff R 0 hE)) := by
    apply (ModuleCat.mono_iff_injective
      ((TateCohomology.isoGroupCohomology 2).app
        (galUnitsOfCoeff R K E)).hom).mp inferInstance
    rw [((TateCohomology.isoGroupCohomology 2).app
      (galUnitsOfCoeff R K E)).inv_hom_id_apply]
    exact explicitUnramifiedFundamentalClassOfCoeff_of_unramified_toGroupCohomology R hE
  have hCarryH0 :
      nakayamaDimensionShift (galUnitsOfCoeff R K E)
          (fundamentalClassGeneralOfCoeff_of_localField R K E) aG =
        Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R K E) hy := by
    rw [← explicitUnramifiedFundamentalClassOfCoeff_eq_fundamentalClassGeneralOfCoeff R hE]
    rw [← nakayamaMapGeneral_eq_dimensionShift]
    rw [hexplicit]
    rw [nakayamaMapGeneral_apply_of_representative]
    dsimp only [aG]
    rw [tateMinusTwoTrivialIsoAbelianizationGeneral.apply_symm_apply]
    rfl
  let q : Kˣ ⧸ H := (QuotientGroup.mk' H) x
  let eQ0 : Additive (Kˣ ⧸ H) ≃+
      ↑(tateCohomology (galUnitsOfCoeff R K E) 0) :=
    (tate_zero_units_iso_normQuotientOfCoeff R
      (k := K) (L := E)).symm.toLinearEquiv.toAddEquiv
  let eNak : ↑(tateCohomology (galUnitsOfCoeff R K E) 0) ≃+
      ↑(tateCohomology
        (Rep.trivial R (E ≃ₐ[K] E) (ULift.{u} R)) (-2)) :=
    (tateNakayamaLocalGeneralIsoOfCoeff R K E p).symm.toLinearEquiv.toAddEquiv
  let eAb : ↑(tateCohomology
      (Rep.trivial R (E ≃ₐ[K] E) (ULift.{u} R)) (-2)) ≃+
      Additive (Abelianization (E ≃ₐ[K] E)) :=
    tateMinusTwoTrivialIsoAbelianizationGeneral
  let eComm : Additive (Abelianization (E ≃ₐ[K] E)) ≃+
      Additive (E ≃ₐ[K] E) :=
    MulEquiv.toAdditive (Abelianization.equivOfComm.symm)
  have he :
      finiteArtinQuotientAddEquivOfCoeff R (K := K) (E := E) p
          (Additive.ofMul q) = Additive.ofMul g := by
    apply Additive.toMul.injective
    dsimp only [g, q, H]
    exact (finiteArtinHomOfCoeff_apply R (K := K) (E := E) p x).symm
  change eComm (eAb (eNak (eQ0 (Additive.ofMul q)))) =
    Additive.ofMul g at he
  have he1 := congrArg eComm.symm he
  have he1raw :
      eAb (eNak (eQ0 (Additive.ofMul q))) =
        eComm.symm (Additive.ofMul g) := by
    simpa only [eComm.symm_apply_apply] using he1
  have heComm :
      eComm.symm (Additive.ofMul g) =
        Additive.ofMul (Abelianization.of g) := by
    simp [eComm]
  have he1' :
      eAb (eNak (eQ0 (Additive.ofMul q))) =
        Additive.ofMul (Abelianization.of g) := by
    exact he1raw.trans heComm
  have he2 := congrArg eAb.symm he1'
  have he2' : eNak (eQ0 (Additive.ofMul q)) = aG := by
    simpa [eAb, aG] using he2
  have hFiniteH0 :
      eQ0 (Additive.ofMul q) =
        nakayamaDimensionShift (galUnitsOfCoeff R K E)
          (fundamentalClassGeneralOfCoeff_of_localField R K E) aG := by
    calc
      _ = (tateNakayamaLocalGeneralIsoOfCoeff R K E p).hom
          (eNak (eQ0 (Additive.ofMul q))) := by
            change _ = (tateNakayamaLocalGeneralIsoOfCoeff R K E p).hom
                ((tateNakayamaLocalGeneralIsoOfCoeff R K E p).inv
                  (eQ0 (Additive.ofMul q)))
            rw [(tateNakayamaLocalGeneralIsoOfCoeff R K E p).inv_hom_id_apply]
      _ = (tateNakayamaLocalGeneralIsoOfCoeff R K E p).hom aG := by
            exact congrArg
              (tateNakayamaLocalGeneralIsoOfCoeff R K E p).hom he2'
      _ = _ := by rw [tateNakayamaLocalGeneralIsoOfCoeff_hom]
  have hH0 :
      eQ0 (Additive.ofMul q) =
        Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R K E) hy :=
    hFiniteH0.trans hCarryH0
  obtain ⟨u, hu, hcoord⟩ :=
    tate_zero_units_iso_normQuotient_tateH0π_repOfCoeff R
      (k := K) (L := E) hy
  have hquot : q = (QuotientGroup.mk' H) u := by
    apply Additive.ofMul.injective
    calc
      Additive.ofMul q =
          (tate_zero_units_iso_normQuotientOfCoeff R
            (k := K) (L := E)).hom (eQ0 (Additive.ofMul q)) := by
              change _ = (tate_zero_units_iso_normQuotientOfCoeff R
                (k := K) (L := E)).hom
                  ((tate_zero_units_iso_normQuotientOfCoeff R
                    (k := K) (L := E)).inv (Additive.ofMul q))
              exact ((tate_zero_units_iso_normQuotientOfCoeff R
                (k := K) (L := E)).inv_hom_id_apply _).symm
      _ = (tate_zero_units_iso_normQuotientOfCoeff R
            (k := K) (L := E)).hom
          (Rep.TateLowDegree.tateH0π (galUnitsOfCoeff R K E) hy) :=
        congrArg (tate_zero_units_iso_normQuotientOfCoeff R
          (k := K) (L := E)).hom hH0
      _ = Additive.ofMul ((QuotientGroup.mk' H) u) := by
        simpa only [H] using hcoord
  have hyVal :
      Multiplicative.toAdd (ordHom E yE.toMul) =
        ((Multiplicative.toAdd (unramifiedGalZMod hE g)).val : ℤ) := by
    have hv := congrArg ULift.down
      (unramifiedCarry_nakayamaCocycleSum_valOfCoeff R 0 hE g)
    change Multiplicative.toAdd
        (ordHom E (Additive.toMul
          (nakayamaCocycleSum (galUnitsOfCoeff R K E)
            (unramifiedCarryCocycleOfCoeff R 0 hE) g))) =
      ((Multiplicative.toAdd (unramifiedGalZMod hE g)).val : ℤ) at hv
    simpa only [yE] using hv
  have huOrd :
      Multiplicative.toAdd (ordHom K u) =
        ((Multiplicative.toAdd (unramifiedGalZMod hE g)).val : ℤ) := by
    have hv := congrArg
      (fun w : Eˣ => Multiplicative.toAdd (ordHom E w)) hu
    rw [ordHom_map_eq_ramificationIdx,
      ramificationIdx'_eq_one_of_unramified hE] at hv
    simp only [Nat.cast_one, one_mul] at hv
    change Multiplicative.toAdd (ordHom K u) =
      Multiplicative.toAdd (ordHom E yE.toMul) at hv
    exact hv.trans hyVal
  have hqOrd_u :
      qOrd ((QuotientGroup.mk' H) u) = unramifiedGalZMod hE g := by
    rw [hqOrd_mk]
    apply Multiplicative.toAdd.injective
    change (((Multiplicative.toAdd (ordHom K u) : ℤ) :
      ZMod (Module.finrank K E))) =
      Multiplicative.toAdd (unramifiedGalZMod hE g)
    rw [huOrd]
    simpa only [Int.cast_natCast] using
      (ZMod.natCast_zmod_val (Multiplicative.toAdd (unramifiedGalZMod hE g)))
  change unramifiedGalZMod hE g =
    Multiplicative.ofAdd
      (((Multiplicative.toAdd (ordHom K x) : ℤ) :
        ZMod (Module.finrank K E)))
  calc
    _ = qOrd ((QuotientGroup.mk' H) u) := hqOrd_u.symm
    _ = qOrd q := congrArg qOrd hquot.symm
    _ = qOrd ((QuotientGroup.mk' H) x) := by rfl
    _ = _ := hqOrd_mk x

end OfCoeff

end LocalFieldBasics
