import Otriangle.LFB.GaloisAction.AbsoluteGaloisEquiv
import Otriangle.LFB.GaloisAction.AbsoluteAbelian
import Otriangle.LFB.Auxiliary.AbelianGaloisAux
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# Base change of finite abelian layers along a field extension

For a finite abelian layer `E/k` inside `AlgebraicClosure k` and a comparison
`ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k`, this file constructs the base-changed
layer `EL/L` inside `AlgebraicClosure L` as the splitting field over `L` of the product of
minimal polynomials of a `k`-basis of `E`.  Normality is then immediate
(`Normal.of_isSplittingField`), separability follows from characteristic zero, and the
transported layer `ι.symm(E)` is contained in `EL`; every root of the basis polynomial lies
in the transported layer by normality of `E/k`.  Compare Milne, *Class Field Theory*, III §3.

## Main results

* `LocalFieldBasics.finiteAbelianLayerBaseChangeCarrier`: the carrier `EL`.
* `LocalFieldBasics.finiteAbelianLayerBaseChangeCarrier_isGalois`: `EL/L` is Galois.
* `LocalFieldBasics.rootSet_layerBasisPolyL_subset`: roots lie in the transported layer.
* `LocalFieldBasics.layerBaseChangeImage_le_carrier`: `ι.symm(E) ⊆ EL`.
-/

noncomputable section

namespace LocalFieldBasics


open IntermediateField Polynomial CategoryTheory CategoryTheory.Limits
open scoped IsMulCommutative

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

-- E : layer over k in cl k; transported polynomial and root set over L.

/-- The product of minimal polynomials of a `k`-basis of the layer `E`. -/
noncomputable def layerBasisPoly
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) : k[X] :=
  ∏ i, minpoly k (E.1.val ((Module.finBasis k E.1) i))

/-- The product of basis minimal polynomials is nonzero. -/
theorem layerBasisPoly_ne_zero
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    layerBasisPoly (k := k) E ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)

/-- **R3 carrier — the base-changed layer** `EL := L(roots of the basis polynomial)`. -/
noncomputable def finiteAbelianLayerBaseChangeCarrier
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L
    (((layerBasisPoly (k := k) E).map (algebraMap k L)).rootSet (AlgebraicClosure L))

/-- The base-changed basis polynomial, over `L`. -/
noncomputable def layerBasisPolyL
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) : L[X] :=
  (layerBasisPoly (k := k) E).map (algebraMap k L)

instance finiteAbelianLayerBaseChangeCarrier_isSplittingField
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Polynomial.IsSplittingField L
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)
      (layerBasisPolyL (k := k) (L := L) E) :=
  IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits _)

instance finiteAbelianLayerBaseChangeCarrier_normal
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    Normal L (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
  Normal.of_isSplittingField (layerBasisPolyL (k := k) (L := L) E)

instance finiteAbelianLayerBaseChangeCarrier_finiteDimensional
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    FiniteDimensional L
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :=
  Polynomial.IsSplittingField.finiteDimensional _
    (layerBasisPolyL (k := k) (L := L) E)

instance finiteAbelianLayerBaseChangeCarrier_isGalois [CharZero k]
    (E : FiniteAbelianIntermediateField k (AlgebraicClosure k)) :
    IsGalois L (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) := by
  haveI : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap k L).injective
  constructor

section Roots

variable (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
variable (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))

/-- The transported layer, as a `k`-intermediate field of the closure of `L`. -/
noncomputable def layerBaseChangeImage : IntermediateField k (AlgebraicClosure L) :=
  E.1.1.map (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L)

/-- Every root of the base-changed basis polynomial lies in the transported layer:
roots of each `minpoly k (b i)` in `AlgebraicClosure k` lie in `E` by normality, and
`ι.symm` carries them bijectively to the roots downstairs. -/
theorem rootSet_layerBasisPolyL_subset :
    ((layerBasisPolyL (k := k) (L := L) E).rootSet (AlgebraicClosure L)) ⊆
      (layerBaseChangeImage (k := k) (L := L) ι E : Set (AlgebraicClosure L)) := by
  intro x hx
  rw [Polynomial.mem_rootSet] at hx
  obtain ⟨hne, hz⟩ := hx
  -- x is a root of P over k
  have hzk : (Polynomial.aeval x) (layerBasisPoly (k := k) E) = 0 := by
    rw [layerBasisPolyL, Polynomial.aeval_map_algebraMap] at hz
    exact hz
  -- transport to AlgebraicClosure k: ι x is a root of P there
  have hzup : (Polynomial.aeval (ι x)) (layerBasisPoly (k := k) E) = 0 := by
    have h := Polynomial.aeval_algHom_apply
      (ι : AlgebraicClosure L →ₐ[k] AlgebraicClosure k) x (layerBasisPoly (k := k) E)
    rw [show ((ι : AlgebraicClosure L →ₐ[k] AlgebraicClosure k) x) = ι x from rfl] at h
    rw [h, show ((ι : AlgebraicClosure L →ₐ[k] AlgebraicClosure k)
      ((Polynomial.aeval x) (layerBasisPoly (k := k) E))) =
      ι ((Polynomial.aeval x) (layerBasisPoly (k := k) E)) from rfl, hzk, map_zero]
  -- some factor minpoly k (b i) kills ι x
  rw [layerBasisPoly, map_prod, Finset.prod_eq_zero_iff] at hzup
  obtain ⟨i, _, hzi⟩ := hzup
  -- roots of minpoly of an element of E lie in E, by normality of E over k
  have hmem : ι x ∈ E.1.1 := by
    set x₀ : AlgebraicClosure k := E.1.1.val ((Module.finBasis k E.1) i) with hx₀
    have hint : IsIntegral k x₀ := Algebra.IsIntegral.isIntegral _
    have hconj : IsConjRoot k x₀ (ι x) :=
      (isConjRoot_iff_aeval_eq_zero hint).mpr hzi
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
    have hstab : E.1.1.map (σ.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) =
        E.1.1 :=
      IntermediateField.normal_iff_forall_map_eq.mp inferInstance _
    have hx₀mem : x₀ ∈ E.1.1 := ((Module.finBasis k E.1) i).2
    have : σ.symm x₀ ∈ E.1.1 := by
      rw [← hstab]; exact ⟨x₀, hx₀mem, rfl⟩
    rwa [show σ.symm x₀ = ι x by rw [← hσ, AlgEquiv.symm_apply_apply]] at this
  refine ⟨ι x, hmem, ?_⟩
  exact ι.symm_apply_apply x

/-- Each transported basis element is a root of the base-changed polynomial. -/
theorem symm_basis_mem_rootSet (i) :
    ι.symm (E.1.1.val ((Module.finBasis k E.1) i)) ∈
      ((layerBasisPolyL (k := k) (L := L) E).rootSet (AlgebraicClosure L)) := by
  rw [Polynomial.mem_rootSet]
  constructor
  · rw [layerBasisPolyL]
    exact (Polynomial.map_ne_zero_iff (algebraMap k L).injective).mpr
      (layerBasisPoly_ne_zero (k := k) E)
  · rw [layerBasisPolyL, Polynomial.aeval_map_algebraMap, layerBasisPoly]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h := Polynomial.aeval_algHom_apply
      (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L)
      (E.1.1.val ((Module.finBasis k E.1) i))
      (minpoly k (E.1.1.val ((Module.finBasis k E.1) i)))
    rw [show ((ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L)
        (E.1.1.val ((Module.finBasis k E.1) i))) =
      ι.symm (E.1.1.val ((Module.finBasis k E.1) i)) from rfl] at h
    rw [h, minpoly.aeval, map_zero]

/-- The transported layer sits inside the base-changed carrier. -/
theorem layerBaseChangeImage_le_carrier :
    (layerBaseChangeImage (k := k) (L := L) ι E : Set (AlgebraicClosure L)) ⊆
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E :
        Set (AlgebraicClosure L)) := by
  rintro - ⟨y, hy, rfl⟩
  -- expand y in the basis, as in the continuity argument
  let b := Module.finBasis k E.1
  have hsum : (E.1.1.val : E.1.1 →ₐ[k] AlgebraicClosure k)
      (∑ i, (b.repr ⟨y, hy⟩) i • b i) = y := by
    rw [b.sum_repr ⟨y, hy⟩]; rfl
  show (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L) y ∈ _
  rw [← hsum, map_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, AlgHom.commutes]
  rw [AlgHom.commutes (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L)]
  refine mul_mem ?_
    (IntermediateField.subset_adjoin _ _
      (symm_basis_mem_rootSet (k := k) (L := L) ι E i))
  rw [IsScalarTower.algebraMap_apply k L (AlgebraicClosure L)]
  exact (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).algebraMap_mem _

end Roots


variable (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k)
variable (E : FiniteAbelianIntermediateField k (AlgebraicClosure k))

/-- k-conjugates of elements of the transported layer stay in the transported layer. -/
theorem isConjRoot_mem_layerBaseChangeImage {z w : AlgebraicClosure L}
    (hz : z ∈ layerBaseChangeImage (k := k) (L := L) ι E)
    (hcw : IsConjRoot k z w) :
    w ∈ layerBaseChangeImage (k := k) (L := L) ι E := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hup : IsConjRoot k y (ι w) := by
    have h1 : minpoly k ((ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L) y) =
        minpoly k y := minpoly.algEquiv_eq ι.symm y
    have h2 : minpoly k (ι w) = minpoly k w := minpoly.algEquiv_eq ι w
    exact (h1.symm.trans hcw).trans h2.symm
  obtain ⟨σ, hσ⟩ := hup.exists_algEquiv
  have hstab : E.1.1.map (σ.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) =
      E.1.1 := IntermediateField.normal_iff_forall_map_eq.mp inferInstance _
  have hmem : ι w ∈ E.1.1 := by
    have : σ.symm y ∈ E.1.1 := by
      rw [← hstab]; exact ⟨y, hy, rfl⟩
    rwa [show σ.symm y = ι w by rw [← hσ, AlgEquiv.symm_apply_apply]] at this
  exact ⟨ι w, hmem, ι.symm_apply_apply w⟩

/-- The value of an `L`-automorphism of the carrier is a `k`-conjugate. -/
theorem val_tau_isConjRoot
    (τ : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))
    {z : AlgebraicClosure L} (hzint : IsIntegral k z)
    (hz : z ∈ finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) :
    IsConjRoot k z
      ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
        (τ ⟨z, hz⟩)) := by
  -- the k-algebra composite ↥EL →ₐ[k] AlgebraicClosure L
  let ψ : ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) →ₐ[k]
      AlgebraicClosure L :=
    ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val.restrictScalars
      k).comp ((τ.toAlgHom).restrictScalars k)
  have hker : (Polynomial.aeval
      (⟨z, hz⟩ : ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)))
      (minpoly k z) = 0 := by
    apply Subtype.ext
    have h := Polynomial.aeval_algHom_apply
      ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val.restrictScalars k)
      (⟨z, hz⟩ : ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))
      (minpoly k z)
    rw [show (((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L)
        E).val.restrictScalars k)
        (⟨z, hz⟩ : ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))) = z
      from rfl] at h
    show (((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L)
        E).val.restrictScalars k) ((Polynomial.aeval
        (⟨z, hz⟩ : ↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)))
        (minpoly k z))) = _
    rw [← h, minpoly.aeval k z]
    rfl
  have haw : (Polynomial.aeval (ψ ⟨z, hz⟩)) (minpoly k z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hker, map_zero]
  apply (isConjRoot_iff_aeval_eq_zero hzint).mpr
  change (Polynomial.aeval (ψ ⟨z, hz⟩)) (minpoly k z) = 0
  exact haw

section Assembly

/-- Integrality of transported elements. -/
theorem isIntegral_symm (x : AlgebraicClosure k) : IsIntegral k (ι.symm x) := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  exact IsIntegral.map (ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L) hx

/-- Membership witness used by the restriction map. -/
theorem symm_mem_carrier {x : AlgebraicClosure k} (hx : x ∈ E.1.1) :
    ι.symm x ∈ finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E :=
  layerBaseChangeImage_le_carrier (k := k) (L := L) ι E ⟨x, hx, rfl⟩

/-- The transported value of an automorphism lands back in the layer upstairs. -/
theorem tau_image_mem
    (τ : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))
    {x : AlgebraicClosure k} (hx : x ∈ E.1.1) :
    ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
        (τ ⟨ι.symm x, symm_mem_carrier (k := k) (L := L) ι E hx⟩)) ∈ E.1.1 := by
  have hconj := val_tau_isConjRoot (k := k) (L := L) E τ
    (isIntegral_symm (k := k) (L := L) ι x)
    (symm_mem_carrier (k := k) (L := L) ι E hx)
  have hmem := isConjRoot_mem_layerBaseChangeImage (k := k) (L := L) ι E
    (⟨x, hx, rfl⟩ : ι.symm x ∈ layerBaseChangeImage (k := k) (L := L) ι E) hconj
  obtain ⟨y, hy, heq⟩ := hmem
  have hval : ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
      (τ ⟨ι.symm x, symm_mem_carrier (k := k) (L := L) ι E hx⟩)) = y := by
    rw [← heq]
    exact ι.apply_symm_apply y
  rwa [hval]

/-- Inclusion of the original layer into the base-changed carrier, as a `k`-algebra
homomorphism (via `codRestrict`, so no componentwise proofs are needed). -/
noncomputable def layerInclusionHom :
    E.1.1 →ₐ[k] ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L)
      E).restrictScalars k) :=
  AlgHom.codRestrict
    ((ι.symm : AlgebraicClosure k →ₐ[k] AlgebraicClosure L).comp E.1.1.val)
    ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L)
      E).restrictScalars k).toSubalgebra
    (fun x => symm_mem_carrier (k := k) (L := L) ι E x.2)

/-- The restriction of a carrier automorphism, as a `k`-algebra homomorphism into the
original layer. -/
noncomputable def finiteAbelianLayerRestrictionAlgHom
    (τ : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) :
    E.1.1 →ₐ[k] E.1.1 :=
  AlgHom.codRestrict
    ((ι.toAlgHom).comp
      ((((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L)
          E).val.restrictScalars k)).comp
        (((τ.toAlgHom).restrictScalars k).comp
          (layerInclusionHom (k := k) (L := L) ι E))))
    E.1.1.toSubalgebra
    (fun x => tau_image_mem (k := k) (L := L) ι E τ x.2)

/-- The layer restriction algebra maps intertwine composition of Galois elements. -/
theorem finiteAbelianLayerRestrictionAlgHom_comp
    (σ τ : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E))
    (x : E.1.1) :
    finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E (σ * τ) x =
      finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E σ
        (finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E τ x) := by
  apply Subtype.ext
  show ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
      ((σ * τ)
        (⟨ι.symm (E.1.1.val x), symm_mem_carrier (k := k) (L := L) ι E x.2⟩ :
          (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)))) = _
  rw [AlgEquiv.mul_apply]
  exact congrArg
    (fun w => ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val (σ w)))
    (Subtype.ext ((ι.symm_apply_apply _).symm))

/-- The layer restriction algebra map at the identity is the inclusion. -/
theorem finiteAbelianLayerRestrictionAlgHom_one (x : E.1.1) :
    finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E 1 x = x := by
  apply Subtype.ext
  show ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
      ((1 : _ ≃ₐ[L] _)
        (⟨ι.symm (E.1.1.val x), symm_mem_carrier (k := k) (L := L) ι E x.2⟩ :
          (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)))) =
    E.1.1.val x
  exact ι.apply_symm_apply _

/-- **R4 — the finite-layer restriction homomorphism.** -/
noncomputable def finiteAbelianLayerRestrictionHom :
    ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) →*
      (E.1.1 ≃ₐ[k] E.1.1) where
  toFun τ := AlgEquiv.ofAlgHom
    (finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E τ)
    (finiteAbelianLayerRestrictionAlgHom (k := k) (L := L) ι E τ.symm)
    (by
      ext x
      have h := finiteAbelianLayerRestrictionAlgHom_comp (k := k) (L := L) ι E
        τ τ.symm x
      rw [show τ * τ.symm = 1 from by
        ext u; exact congrArg Subtype.val (τ.apply_symm_apply u)] at h
      rw [finiteAbelianLayerRestrictionAlgHom_one] at h
      exact congrArg Subtype.val h.symm)
    (by
      ext x
      have h := finiteAbelianLayerRestrictionAlgHom_comp (k := k) (L := L) ι E
        τ.symm τ x
      rw [show τ.symm * τ = 1 from by
        ext u; exact congrArg Subtype.val (τ.symm_apply_apply u)] at h
      rw [finiteAbelianLayerRestrictionAlgHom_one] at h
      exact congrArg Subtype.val h.symm)
  map_one' := by
    ext x
    exact congrArg Subtype.val
      (finiteAbelianLayerRestrictionAlgHom_one (k := k) (L := L) ι E x)
  map_mul' σ τ := by
    ext x
    exact congrArg Subtype.val
      (finiteAbelianLayerRestrictionAlgHom_comp (k := k) (L := L) ι E σ τ x)

end Assembly




/-- The finite-layer restriction homomorphism is injective: an automorphism restricting to
the identity fixes every root generator, hence all of `EL`. -/
theorem finiteAbelianLayerRestrictionHom_injective :
    Function.Injective (finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E) := by
  rw [injective_iff_map_eq_one]
  intro τ hτ
  have hfix : ∀ z (hz : z ∈ IntermediateField.adjoin L
      ((layerBasisPolyL (k := k) (L := L) E).rootSet (AlgebraicClosure L))),
      (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val (τ ⟨z, hz⟩) = z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨y, hy, rfl⟩ :=
        rootSet_layerBasisPolyL_subset (k := k) (L := L) ι E hw
      have happ := congrArg
        (fun (e : E.1.1 ≃ₐ[k] E.1.1) =>
          (E.1.1.val (e ⟨y, hy⟩) : AlgebraicClosure k)) hτ
      have h1 : ι ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
          (τ ⟨ι.symm (E.1.1.val ⟨y, hy⟩),
            symm_mem_carrier (k := k) (L := L) ι E hy⟩)) = y := happ
      have h2 := congrArg (ι.symm) h1
      rw [AlgEquiv.symm_apply_apply] at h2
      convert h2 using 3
      all_goals first | exact Subtype.ext rfl | rfl
    | algebraMap a => exact congrArg Subtype.val (τ.commutes a)
    | add u v hu hv ihu ihv =>
      rw [show (⟨u + v, _⟩ :
          (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) =
        ⟨u, hu⟩ + ⟨v, hv⟩ from rfl, map_add, map_add, ihu, ihv]
    | inv u hu ihu =>
      rw [show (⟨u⁻¹, _⟩ :
          (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) =
        (⟨u, hu⟩)⁻¹ from rfl, map_inv₀, map_inv₀, ihu]
    | mul u v hu hv ihu ihv =>
      rw [show (⟨u * v, _⟩ :
          (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) =
        ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul, map_mul, ihu, ihv]
  ext u
  exact hfix u.1 u.2

/-- Commutativity of the carrier Galois group, via the injective restriction into the
abelian Galois group of the original layer. -/
theorem finiteAbelianLayerBaseChangeCarrier_isMulCommutative
    (ι : AlgebraicClosure L ≃ₐ[k] AlgebraicClosure k) :
    IsMulCommutative
      ((finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E) ≃ₐ[L]
        (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) := by
  haveI := E.2
  exact ⟨⟨fun σ τ => finiteAbelianLayerRestrictionHom_injective (k := k) (L := L) ι E
    (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- **R5 core** — the raw restriction to a finite layer factors through the base-changed
layer: restricting `ι ∘ σ|k ∘ ι⁻¹` to `E` equals the finite-layer restriction of the
restriction of `σ` to `EL`. -/
theorem restrictNormalHom_raw_factor
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :
    AlgEquiv.restrictNormalHom (↥E.1.1)
        (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι σ) =
      finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E
        (AlgEquiv.restrictNormalHom
          (↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) σ) := by
  ext x
  -- LHS value: (ι ∘ σ|k ∘ ι.symm) applied to x
  have hL : E.1.1.val
      (AlgEquiv.restrictNormalHom (↥E.1.1)
        (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι σ) x) =
      (absoluteGaloisRestrictionHomOfEquiv (k := k) (L := L) ι σ) (E.1.1.val x) :=
    AlgEquiv.restrictNormal_commutes _ _ x
  -- RHS value
  have hR : (finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E).val
      (AlgEquiv.restrictNormalHom
        (↥(finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E)) σ
        ⟨ι.symm (E.1.1.val x), symm_mem_carrier (k := k) (L := L) ι E x.2⟩) =
      σ (ι.symm (E.1.1.val x)) :=
    AlgEquiv.restrictNormal_commutes _ _ _
  exact hL.trans (congrArg ι hR).symm


variable [CharZero k]

/-- **R3 — finite abelian base change of a layer.** -/
noncomputable def finiteAbelianLayerBaseChange :
    FiniteAbelianIntermediateField L (AlgebraicClosure L) :=
  ⟨{ toIntermediateField := finiteAbelianLayerBaseChangeCarrier (k := k) (L := L) E },
    by
      haveI := finiteAbelianLayerBaseChangeCarrier_isMulCommutative
        (k := k) (L := L) (E := E) (ι := ι)
      constructor⟩

/-- **R4 — the finite-layer restriction, on the bundled layer.** -/
noncomputable def finiteAbelianLayerRestriction :
    ((finiteAbelianLayerBaseChange (k := k) (L := L) ι E).1 ≃ₐ[L]
        (finiteAbelianLayerBaseChange (k := k) (L := L) ι E).1) →*
      (E.1 ≃ₐ[k] E.1) :=
  finiteAbelianLayerRestrictionHom (k := k) (L := L) ι E




open FiniteGrp in
/-- **R5 — finite coordinates of abelianized restriction.** -/
theorem galAbelianizationRestrictionHom_finiteCoordinate
    (σ : TopologicalAbelianization
      (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) :
    (limit.π
      (finiteAbelianGalFunctor (k := k) (K := AlgebraicClosure k) ⋙
        forget₂ FiniteGrp ProfiniteGrp)
      (Opposite.op E)).hom
        (absoluteAbelianizationToLimit (k := k)
          (galAbelianizationRestrictionHomOfEquiv (k := k) (L := L) ι σ)) =
      finiteAbelianLayerRestriction (k := k) (L := L) ι E
        ((limit.π
          (finiteAbelianGalFunctor (k := L) (K := AlgebraicClosure L) ⋙
            forget₂ FiniteGrp ProfiniteGrp)
          (Opposite.op (finiteAbelianLayerBaseChange (k := k) (L := L) ι E))).hom
          (absoluteAbelianizationToLimit (k := L) σ)) := by
  obtain ⟨σ₀, rfl⟩ :=
    (show Function.Surjective
        (topologicalAbelianizationMk
          (G := AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) from
      QuotientGroup.mk'_surjective _) σ
  rw [galAbelianizationRestrictionHomOfEquiv_mk,
    absoluteAbelianizationToLimit_proj_mk, absoluteAbelianizationToLimit_proj_mk]
  exact restrictNormalHom_raw_factor (k := k) (L := L) ι E σ₀


end LocalFieldBasics
