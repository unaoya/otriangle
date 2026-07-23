import Otriangle.LFB.Tate.TateLowDegree
import Otriangle.LFB.Tate.LeftRegularTateNegative
import Otriangle.LFB.Tate.Devissage

/-!
# The augmentation short exact sequence

The augmentation map `ε : R[G] → R` (sum of coefficients), the augmentation ideal
`I_G = ker ε` as a `G`-representation (restriction of the left regular action), and the
short exact sequence `0 → I_G → R[G] → R → 0` in `Rep R G` (trivial action on `R`).

This is the dimension-shift input for the transfer wave (T3 route A): combined with the
negative-degree acyclicity of `leftRegular` (`LeftRegularTateNegative`), the connecting
map of this sequence gives `Ĥ⁻²(G, ℤ) ≅ Ĥ⁻¹(G, I_G)`.

## Main results

* `LocalFieldBasics.augmentationHom`: the augmentation as a map to the trivial representation.
* `LocalFieldBasics.augmentationIdealRep`: the augmentation ideal representation.
* `LocalFieldBasics.augmentationShortComplex_shortExact`: short exactness of
  `0 → I_G → R[G] → R → 0`.
* `LocalFieldBasics.tateAugmentationDimensionShift`: the dimension shift
  `Ĥ⁻²(G, R) ≅ Ĥ⁻¹(G, I_G)` via the connecting morphism.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

universe u

variable (R G : Type u) [CommRing R] [Group G]

/-- 増大写像 `ε : R[G] → R`（係数和）。 -/
def augmentationLinearMap : MonoidAlgebra R G →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ : G => (1 : R)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (R := R)).toLinearMap

omit [Group G] in
/-- 増大写像の単項評価 `ε (single g r) = r`。 -/
lemma augmentationLinearMap_single (g : G) (r : R) :
    augmentationLinearMap R G (MonoidAlgebra.single g r) = r := by
  show (Finsupp.linearCombination R fun _ : G => (1 : R))
    (MonoidAlgebra.single g r).coeff = r
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- 増大写像の左正則作用等変性（線形写像レベル）。 -/
lemma augmentationLinearMap_comp_ρ (g : G) :
    augmentationLinearMap R G ∘ₗ
        ((Rep.leftRegular R G).ρ g : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) =
      augmentationLinearMap R G := by
  refine MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
  show augmentationLinearMap R G
      (Representation.ofMulAction R G G g (MonoidAlgebra.single h 1)) =
    augmentationLinearMap R G (MonoidAlgebra.single h 1)
  rw [Representation.ofMulAction_single, smul_eq_mul,
    augmentationLinearMap_single, augmentationLinearMap_single]

/-- 増大写像の左正則作用等変性（要素レベル）。 -/
lemma augmentationLinearMap_equivariant (g : G) (x : MonoidAlgebra R G) :
    augmentationLinearMap R G ((Rep.leftRegular R G).ρ g x) =
      augmentationLinearMap R G x :=
  LinearMap.ext_iff.1 (augmentationLinearMap_comp_ρ R G g) x

/-- 増大射 `leftRegular → trivial`（Rep 射）。 -/
def augmentationHom : Rep.leftRegular R G ⟶ Rep.trivial R G R :=
  Rep.ofHom ⟨augmentationLinearMap R G, by
    intro g
    refine LinearMap.ext fun x => ?_
    show augmentationLinearMap R G ((Rep.leftRegular R G).ρ g x) =
      (Rep.trivial R G R).ρ g (augmentationLinearMap R G x)
    rw [augmentationLinearMap_equivariant]
    rfl⟩

/-- 増大イデアル `I_G = ker ε` 上の表現（左正則作用の制限）。 -/
def augmentationIdealRepresentation :
    Representation R G (LinearMap.ker (augmentationLinearMap R G)) where
  toFun g := ((Rep.leftRegular R G).ρ g).restrict (fun x hx => by
    rw [LinearMap.mem_ker, augmentationLinearMap_equivariant]
    exact hx)
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show ((Rep.leftRegular R G).ρ 1) x.1 = x.1
    rw [map_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show ((Rep.leftRegular R G).ρ (g * h)) x.1 =
      ((Rep.leftRegular R G).ρ g) (((Rep.leftRegular R G).ρ h) x.1)
    rw [map_mul]
    rfl

/-- 増大イデアルの Rep。 -/
def augmentationIdealRep : Rep R G := Rep.of (augmentationIdealRepresentation R G)

/-- 包含 `I_G → R[G]`（Rep 射）。 -/
def augmentationIdealIncl : augmentationIdealRep R G ⟶ Rep.leftRegular R G :=
  Rep.ofHom ⟨(LinearMap.ker (augmentationLinearMap R G)).subtype, by
    intro g
    ext x
    rfl⟩

/-- 増大短複体 `0 → I_G → R[G] → R → 0`。 -/
def augmentationShortComplex : ShortComplex (Rep R G) :=
  ShortComplex.mk (augmentationIdealIncl R G) (augmentationHom R G) (by
    ext x
    exact x.2)

/-- 増大短複体は短完全。 -/
theorem augmentationShortComplex_shortExact :
    (augmentationShortComplex R G).ShortExact where
  exact := rep_shortComplex_exact _ (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    exact Subtype.ext hab
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro r
    exact ⟨MonoidAlgebra.single 1 r, augmentationLinearMap_single R G 1 r⟩

/-- **次元シフト** `Ĥ⁻²(G, R) ≅ Ĥ⁻¹(G, I_G)`（trivial 係数・接続射 δ による）。
中項 `R[G]` の度 −2/−1 消滅（`LeftRegularTateNegative`）と増大 SES の帰結。 -/
def tateAugmentationDimensionShift [Fintype G] :
    tateCohomology (Rep.trivial R G R) (-2) ≅
      tateCohomology (augmentationIdealRep R G) (-1) :=
  (TateCohomology.iso_delta_of_shortExact (augmentationShortComplex_shortExact R G) (-2)
    (isZero_tateHm2_leftRegular R G) (by
      rw [show (-2 : ℤ) + 1 = -1 by norm_num]
      exact isZero_tateHm1_leftRegular)).trans
    (eqToIso (by rw [show (-2 : ℤ) + 1 = -1 by norm_num]; rfl))

end LocalFieldBasics
