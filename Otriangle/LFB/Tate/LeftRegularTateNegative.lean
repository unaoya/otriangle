import Otriangle.LFB.Tate.TateLowDegree
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Negative-degree Tate vanishing for the left regular representation

`Ĥ⁻¹(G, R[G]) = 0` for an arbitrary finite group `G` — no cyclicity hypothesis, in contrast
to the nonnegative-degree results of `LeftRegularTate`.  The proof is the explicit computation
on the degree-minus-one short complex: the kernel of the norm is the augmentation kernel
(`leftRegular_norm_eq_zero_iff`), and every augmentation-zero element decomposes as a
combination of orbit differences `ρ g δ₁ − δ₁`, hence lies in the coinvariants kernel.

These are the two acyclicity inputs for the augmentation-sequence dimension shift
`Ĥ⁻²(G, ℤ) ≅ Ĥ⁻¹(G, I_G)` of the transfer wave (T3 route A).  Degree minus one is the
explicit norm computation; degree minus two goes through homology Shapiro
(`groupHomology.indIso`), transported along the bridge isomorphism
`leftRegular R G ≅ ind ⊥ (trivial)` built here.

## Main results

* `LocalFieldBasics.leftRegular_decomposition`: the orbit-difference decomposition.
* `LocalFieldBasics.isZero_tateHm1_leftRegular`: `Ĥ⁻¹(G, R[G]) = 0` for finite `G`.
* `LocalFieldBasics.leftRegularIndBotIso`: the bridge `leftRegular R G ≅ ind ⊥ (trivial)`.
* `LocalFieldBasics.isZero_tateHm2_leftRegular`: `Ĥ⁻²(G, R[G]) = 0` for finite `G`.
-/

open CategoryTheory CategoryTheory.Limits Rep Rep.TateLowDegree

noncomputable section

namespace LocalFieldBasics

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

section DegreeMinusOne

/-- 左正則表現の元は「係数 × (軌道生成元 − 単位元)」の和と増大係数項に分解する。 -/
theorem leftRegular_decomposition (x : Rep.leftRegular R G) :
    x = (∑ g : G, x.coeff g •
        ((Rep.leftRegular R G).ρ g (MonoidAlgebra.single (1 : G) (1 : R)) -
          MonoidAlgebra.single (1 : G) (1 : R))) +
      (∑ g : G, x.coeff g) • MonoidAlgebra.single (1 : G) (1 : R) := by
  have hρ : ∀ g : G,
      (Rep.leftRegular R G).ρ g (MonoidAlgebra.single (1 : G) (1 : R)) =
        MonoidAlgebra.single g 1 := by
    intro g
    show Representation.ofMulAction R G G g (MonoidAlgebra.single (1 : G) (1 : R)) =
      MonoidAlgebra.single g 1
    rw [Representation.ofMulAction_single]
    simp
  simp_rw [hρ, smul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_smul]
  have hx : (∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : R)) = x := by
    simp_rw [MonoidAlgebra.smul_single', mul_one]
    rw [← Finsupp.sum_fintype x.coeff (fun g r => MonoidAlgebra.single g r)
      (by simp)]
    exact MonoidAlgebra.sum_coeff_single x
  rw [hx]
  abel

/-- **一般有限群での `Ĥ⁻¹(G, leftRegular) = 0`**（巡回性不要）。 -/
theorem isZero_tateHm1_leftRegular :
    IsZero (tateCohomology (Rep.leftRegular R G) (-1)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices h : ∀ y : ↑(tateCohomology (Rep.leftRegular R G) (-1)), y = 0 by
    exact ⟨fun y z => by rw [h y, h z]⟩
  intro y
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    (tateHm1π (Rep.leftRegular R G))).1 inferInstance y
  rw [← hx]
  refine (tateHm1π_eq_zero_iff _ x).2 ?_
  -- ノルム消滅から増大係数の消滅
  have hnorm : Representation.norm (Rep.leftRegular R G).ρ x.1 = 0 := x.2
  have haug : (∑ g : G, (x.1 : MonoidAlgebra R G).coeff g) = 0 := by
    have h0 := (Representation.leftRegular_norm_eq_zero_iff (k := R) (G := G)
      (x.1 : MonoidAlgebra R G)).1 (by exact hnorm)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using h0
  -- 分解して coinvariants kernel の元であることを示す
  have hdec := leftRegular_decomposition (R := R) (G := G) x.1
  rw [haug, zero_smul, add_zero] at hdec
  rw [show LinearMap.range (ModuleCat.Hom.hom
      (Rep.TateLowDegree.shortComplexHm1 (Rep.leftRegular R G)).f) =
      Representation.Coinvariants.ker (Rep.leftRegular R G).ρ from
    Rep.TateLowDegree.tateHm1_range_eq_coinvariantsKer _]
  rw [hdec]
  exact Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (Representation.Coinvariants.sub_mem_ker g _)

end DegreeMinusOne

section ShapiroBridge

omit [Fintype G]
variable (R G)

/-- 反対射 `single g ↦ single g⁻¹`。 -/
abbrev leftRegularAntipode : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainLinearMap R R (fun g : G => g⁻¹)

/-- 橋の順方向線形写像 `x ↦ ⟦antipode x ⊗ₜ 1⟧`。 -/
def leftRegularToIndBot :
    MonoidAlgebra R G →ₗ[R]
      Representation.IndV ((⊥ : Subgroup G).subtype) (Rep.trivial R (⊥ : Subgroup G) R).ρ :=
  Representation.Coinvariants.mk _ ∘ₗ
    (TensorProduct.mk R (MonoidAlgebra R G) R).flip 1 ∘ₗ leftRegularAntipode R G

/-- 橋の逆方向線形写像 `⟦y ⊗ₜ r⟧ ↦ r • antipode y`。 -/
def leftRegularFromIndBot :
    Representation.IndV ((⊥ : Subgroup G).subtype) (Rep.trivial R (⊥ : Subgroup G) R).ρ →ₗ[R]
      MonoidAlgebra R G :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      ((LinearMap.lsmul R (MonoidAlgebra R G)).flip ∘ₗ leftRegularAntipode R G))
    (by
      intro x
      rw [Subsingleton.elim x 1, map_one]
      ext y
      simp)

/-- 順方向橋の単項評価: `single h r ↦ ⟦single h⁻¹ ⊗ₜ r⟧`。 -/
lemma leftRegularToIndBot_single (h : G) (r : R) :
    leftRegularToIndBot R G (MonoidAlgebra.single h r) =
      Representation.IndV.mk ((⊥ : Subgroup G).subtype) (Rep.trivial R (⊥ : Subgroup G) R).ρ
        h⁻¹ r := by
  show Representation.Coinvariants.mk _
      ((MonoidAlgebra.mapDomainLinearMap R R (fun g : G => g⁻¹))
        (MonoidAlgebra.single h r) ⊗ₜ (1 : R)) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single]
  show Representation.Coinvariants.mk _ (MonoidAlgebra.single h⁻¹ r ⊗ₜ (1 : R)) = _
  have hs : (MonoidAlgebra.single h⁻¹ r : MonoidAlgebra R G) =
      r • MonoidAlgebra.single h⁻¹ 1 := by
    rw [MonoidAlgebra.smul_single', mul_one]
  have : (MonoidAlgebra.single h⁻¹ r : MonoidAlgebra R G) ⊗ₜ[R] (1 : R) =
      (MonoidAlgebra.single h⁻¹ 1 : MonoidAlgebra R G) ⊗ₜ[R] (r : R) := by
    rw [hs, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [this]
  rfl

/-- 逆方向橋の生成元評価: `⟦single h ⊗ₜ r⟧ ↦ single h⁻¹ r`。 -/
lemma leftRegularFromIndBot_mk (h : G) (r : R) :
    leftRegularFromIndBot R G
      (Representation.IndV.mk ((⊥ : Subgroup G).subtype) (Rep.trivial R (⊥ : Subgroup G) R).ρ
        h r) = MonoidAlgebra.single h⁻¹ r := by
  show Representation.Coinvariants.lift _ _ _
      (Representation.Coinvariants.mk _
        ((MonoidAlgebra.single h 1 : MonoidAlgebra R G) ⊗ₜ[R] r)) = _
  rw [Representation.Coinvariants.lift_mk]
  show r • (MonoidAlgebra.mapDomainLinearMap R R (fun g : G => g⁻¹))
      (MonoidAlgebra.single h 1) = _
  rw [MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.smul_single', mul_one]

/-- 橋の左逆性（線形写像レベル）。 -/
lemma leftRegularFromIndBot_comp_toIndBot :
    leftRegularFromIndBot R G ∘ₗ leftRegularToIndBot R G = LinearMap.id := by
  refine MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
  show leftRegularFromIndBot R G
      (leftRegularToIndBot R G (MonoidAlgebra.single h 1)) = MonoidAlgebra.single h 1
  rw [leftRegularToIndBot_single, leftRegularFromIndBot_mk, inv_inv]

/-- 橋の右逆性（線形写像レベル）。 -/
lemma leftRegularToIndBot_comp_fromIndBot :
    leftRegularToIndBot R G ∘ₗ leftRegularFromIndBot R G = LinearMap.id := by
  refine Representation.IndV.hom_ext _ _ fun h => LinearMap.ext_ring ?_
  show leftRegularToIndBot R G
      (leftRegularFromIndBot R G (Representation.IndV.mk _ _ h 1)) =
    Representation.IndV.mk _ _ h 1
  rw [leftRegularFromIndBot_mk, leftRegularToIndBot_single, inv_inv]

/-- 橋の表現同値 `leftRegular ≃ ind ⊥ (trivial)`。 -/
def leftRegularIndBotEquiv :
    Representation.Equiv (Rep.leftRegular R G).ρ
      ((Rep.trivial R (⊥ : Subgroup G) R).ρ.ind ((⊥ : Subgroup G).subtype)) where
  toIntertwiningMap := ⟨leftRegularToIndBot R G, by
    intro g
    refine MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
    show leftRegularToIndBot R G
        (Representation.ofMulAction R G G g (MonoidAlgebra.single h 1)) = _
    rw [Representation.ofMulAction_single, smul_eq_mul, leftRegularToIndBot_single]
    show _ = ((Rep.trivial R (⊥ : Subgroup G) R).ρ.ind (⊥ : Subgroup G).subtype) g
        (leftRegularToIndBot R G (MonoidAlgebra.single h 1))
    rw [leftRegularToIndBot_single, Representation.ind_mk, mul_inv_rev]⟩
  invFun := leftRegularFromIndBot R G
  left_inv x := by
    have := LinearMap.ext_iff.1 (leftRegularFromIndBot_comp_toIndBot R G) x
    simpa using this
  right_inv y := by
    have := LinearMap.ext_iff.1 (leftRegularToIndBot_comp_fromIndBot R G) y
    simpa using this

/-- 橋: `leftRegular R G ≅ ind ⊥ (trivial)`（Shapiro 用）。 -/
def leftRegularIndBotIso :
    Rep.leftRegular R G ≅
      Rep.ind ((⊥ : Subgroup G).subtype) (Rep.trivial R (⊥ : Subgroup G) R) :=
  Rep.mkIso (leftRegularIndBotEquiv R G)

/-- **`Ĥ⁻²(G, leftRegular) = 0`（一般有限群）** — homology Shapiro 経由。 -/
theorem isZero_tateHm2_leftRegular [Fintype G] :
    IsZero (tateCohomology (Rep.leftRegular R G) (-2)) := by
  letI := Classical.decEq G
  have h0 : IsZero (groupHomology (Rep.trivial R (⊥ : Subgroup G) R) 1) :=
    isZero_groupHomology_succ_of_subsingleton _ 0
  have h1 : IsZero
      (groupHomology (Rep.ind ((⊥ : Subgroup G).subtype)
        (Rep.trivial R (⊥ : Subgroup G) R)) 1) :=
    h0.of_iso (groupHomology.indIso (⊥ : Subgroup G) _ 1)
  have h2 : IsZero (groupHomology (Rep.leftRegular R G) 1) :=
    h1.of_iso ((groupHomology.functor R G 1).mapIso (leftRegularIndBotIso R G))
  exact h2.of_iso ((TateCohomology.isoGroupHomology (-2) 1 (by norm_num)).app _)

end ShapiroBridge

end LocalFieldBasics
