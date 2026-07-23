import Mathlib.GroupTheory.Transfer
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuity of the group-theoretic transfer

For a finite-index subgroup `H ≤ G` of a topological group and a continuous
homomorphism `ϕ : H →* A` into a commutative topological group, the transfer
`MonoidHom.transfer ϕ : G →* A` is continuous as soon as some open **normal**
subgroup `N` of `G` is contained in `H`.

The proof is the classical local finite-coset formula: on `N` every transversal
representative coset is fixed, so `transfer ϕ n` is the finite product of the
`ϕ`-values of the conjugates `r⁻¹ n r` over transversal representatives `r`
(`transfer_eq_prod_conj_of_mem`), a visibly continuous expression; continuity at
the identity then extends to all of `G`.  In a compact group every clopen
neighbourhood of `1` contains such an `N`
(`IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one`), which is
how these lemmas get applied to profinite Galois groups.  Compare Serre,
*Local Fields*, VII §8.

## Main results

* `LocalFieldBasics.transfer_eq_prod_conj_of_mem`: finite-coset formula on a
  normal subgroup contained in `H`.
* `LocalFieldBasics.transfer_continuous`: continuity of transfer given an open
  normal subgroup inside `H`.
-/

open Subgroup leftTransversals

namespace LocalFieldBasics

variable {G : Type*} [Group G] {A : Type*} [CommGroup A]
variable {H : Subgroup G}

/-- On a normal subgroup `N ≤ H`, transfer is the finite product of
`ϕ`-values of conjugates by transversal representatives. -/
theorem transfer_eq_prod_conj_of_mem [H.FiniteIndex]
    (ϕ : H →* A) (T : H.LeftTransversal)
    {N : Subgroup G} [hNn : N.Normal] (hNH : N ≤ H)
    (n : G) (hn : n ∈ N) :
    MonoidHom.transfer ϕ n =
      letI := H.fintypeQuotientOfFiniteIndex
      ∏ q : G ⧸ H,
        ϕ ⟨(T.2.leftQuotientEquiv q : G)⁻¹ * n * T.2.leftQuotientEquiv q,
          hNH (by simpa [mul_assoc] using
            hNn.conj_mem n hn (T.2.leftQuotientEquiv q : G)⁻¹)⟩ := by
  letI := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_def ϕ T n]
  unfold Subgroup.leftTransversals.diff
  apply Fintype.prod_congr
  intro q
  have hq : (n⁻¹ • q : G ⧸ H) = q := by
    induction q using Quotient.inductionOn' with
    | h g =>
      show ((n⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H)
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hNH (hNn.conj_mem n hn g⁻¹)
  apply congrArg ϕ
  apply Subtype.ext
  show (T.2.leftQuotientEquiv q : G)⁻¹ * ((n • T).2.leftQuotientEquiv q : G) = _
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hq]
  show (T.2.leftQuotientEquiv q : G)⁻¹ * (n * (T.2.leftQuotientEquiv q : G)) = _
  exact (mul_assoc _ _ _).symm

/-- **Continuity of transfer** out of a finite-index subgroup containing an
open normal subgroup, for a continuous coefficient homomorphism. -/
theorem transfer_continuous [H.FiniteIndex]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace A] [IsTopologicalGroup A]
    (ϕ : H →* A) (hϕ : Continuous ϕ)
    {N : Subgroup G} [N.Normal] (hNopen : IsOpen (N : Set G)) (hNH : N ≤ H) :
    Continuous (MonoidHom.transfer ϕ) := by
  letI := H.fintypeQuotientOfFiniteIndex
  apply continuous_of_continuousAt_one
  let T : H.LeftTransversal := default
  have hval : (MonoidHom.transfer ϕ ∘ (Subtype.val : ↥(N : Set G) → G)) =
      fun n : ↥(N : Set G) =>
      ∏ q : G ⧸ H,
        ϕ ⟨(T.2.leftQuotientEquiv q : G)⁻¹ * (n : G) * T.2.leftQuotientEquiv q,
          hNH (by simpa [mul_assoc] using
            ‹N.Normal›.conj_mem (n : G) n.2 (T.2.leftQuotientEquiv q : G)⁻¹)⟩ := by
    funext n
    exact transfer_eq_prod_conj_of_mem ϕ T hNH (n : G) n.2
  have hcont : ContinuousAt (MonoidHom.transfer ϕ ∘ (Subtype.val : ↥(N : Set G) → G))
      ⟨1, N.one_mem⟩ := by
    rw [hval]
    apply Continuous.continuousAt
    apply continuous_finsetProd
    intro q _
    exact hϕ.comp (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
  exact (hNopen.isOpenEmbedding_subtypeVal).continuousAt_iff.mp hcont


section Transport

open scoped Pointwise

variable {G₂ : Type*} [Group G₂]

/-- Preimage of a left complement of a subgroup under a group isomorphism is a
left complement of the comap. -/
theorem isComplement_preimage_comap {S : Set G}
    (h : Subgroup.IsComplement S (H : Set G)) (f : G₂ ≃* G) :
    Subgroup.IsComplement (⇑f ⁻¹' S) ((H.comap (f : G₂ →* G) : Subgroup G₂) : Set G₂) := by
  have hmaps : (fun x : (⇑f ⁻¹' S) × ((H.comap (f : G₂ →* G) : Subgroup G₂) : Set G₂) =>
      x.1.1 * x.2.1) = f.symm ∘ (fun x : S × (H : Set G) => x.1.1 * x.2.1) ∘
      (Equiv.prodCongr
        (f.toEquiv.subtypeEquiv fun _ => Iff.rfl)
        (f.toEquiv.subtypeEquiv fun _ => Iff.rfl)) := by
    funext x
    simp [map_mul]
  rw [Subgroup.IsComplement] at h ⊢
  rw [hmaps]
  exact (f.symm.bijective.comp h).comp (Equiv.bijective _)

/-- Quotient correspondence for the comap of a subgroup along an isomorphism. -/
noncomputable def quotientComapEquiv (f : G₂ ≃* G) (H : Subgroup G) :
    G₂ ⧸ H.comap (f : G₂ →* G) ≃ G ⧸ H :=
  Quotient.congr f.toEquiv (by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    show a⁻¹ * b ∈ H.comap (f : G₂ →* G) ↔ _
    rw [Subgroup.mem_comap]
    simp [map_mul])

/-- mk formula for the quotient correspondence. -/
theorem quotientComapEquiv_mk (f : G₂ ≃* G) (H : Subgroup G) (x : G₂) :
    quotientComapEquiv f H ((x : G₂) : G₂ ⧸ H.comap (f : G₂ →* G)) =
      ((f x : G) : G ⧸ H) := rfl

/-- Representatives transported along the isomorphism. -/
theorem leftQuotientEquiv_preimage (f : G₂ ≃* G) (T : H.LeftTransversal)
    (T' : (H.comap (f : G₂ →* G)).LeftTransversal) (hT : T'.1 = ⇑f ⁻¹' T.1)
    (q : G₂ ⧸ H.comap (f : G₂ →* G)) :
    f ((T'.2.leftQuotientEquiv q : G₂)) =
      (T.2.leftQuotientEquiv (quotientComapEquiv f H q) : G) := by
  have hmemT : ∀ x : G₂, x ∈ T'.1 → f x ∈ T.1 := by
    intro x hx; rw [hT] at hx; exact hx
  -- both sides lie in T.1 and have the same coset; conclude by unique decomposition
  have hmem : f ((T'.2.leftQuotientEquiv q : G₂)) ∈ T.1 :=
    hmemT _ (T'.2.leftQuotientEquiv q).2
  have hcoset : ((f ((T'.2.leftQuotientEquiv q : G₂)) : G) : G ⧸ H) =
      quotientComapEquiv f H q := by
    rw [← quotientComapEquiv_mk f H]
    congr 1
    exact Subgroup.IsComplement.quotientGroupMk_leftQuotientEquiv T'.2 q
  have hcoset' : ((T.2.leftQuotientEquiv (quotientComapEquiv f H q) : G) : G ⧸ H) =
      quotientComapEquiv f H q :=
    Subgroup.IsComplement.quotientGroupMk_leftQuotientEquiv T.2 _
  -- unique representative in a left transversal within one coset
  have key : ∀ t₁ t₂ : G, t₁ ∈ T.1 → t₂ ∈ T.1 →
      ((t₁ : G) : G ⧸ H) = ((t₂ : G) : G ⧸ H) → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hq
    have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
    obtain ⟨h, hh⟩ : ∃ h : H, t₂ = t₁ * h :=
      ⟨⟨t₁⁻¹ * t₂, hrel⟩, by group⟩
    have h1 := T.2.existsUnique t₂
    have e1 : (⟨⟨t₂, h₂⟩, 1⟩ : T.1 × (H : Set G)).1.1 * (⟨⟨t₂, h₂⟩, 1⟩ :
        T.1 × (H : Set G)).2.1 = t₂ := mul_one t₂
    have e2 : (⟨⟨t₁, h₁⟩, ⟨h, h.2⟩⟩ : T.1 × (H : Set G)).1.1 *
        (⟨⟨t₁, h₁⟩, ⟨h, h.2⟩⟩ : T.1 × (H : Set G)).2.1 = t₂ := hh.symm
    have := h1.unique e2 e1
    exact congrArg (fun p => (p.1 : G)) this
  exact key _ _ hmem (T.2.leftQuotientEquiv _).2
    (hcoset.trans hcoset'.symm)

/-- Finite index descends to the comap along a surjective homomorphism. -/
theorem finiteIndex_comap_of_surjective [H.FiniteIndex]
    (f : G₂ →* G) (hf : Function.Surjective f) :
    (H.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap_of_surjective _ hf]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- **Transfer transported along a group isomorphism.**  The transfer of the
pulled-back coefficient homomorphism along the comap subgroup computes the
original transfer after applying the isomorphism. -/
theorem transfer_comap_mulEquiv [H.FiniteIndex] (f : G₂ ≃* G)
    [(H.comap (f : G₂ →* G)).FiniteIndex]
    (ϕ : H →* A) (y : G₂) :
    MonoidHom.transfer (ϕ.comp ((f : G₂ →* G).subgroupComap H)) y =
      MonoidHom.transfer ϕ (f y) := by
  letI := H.fintypeQuotientOfFiniteIndex
  letI := (H.comap (f : G₂ →* G)).fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  let T' : (H.comap (f : G₂ →* G)).LeftTransversal :=
    ⟨⇑f ⁻¹' T.1, isComplement_preimage_comap T.2 f⟩
  have hsmul : (y • T').1 = ⇑f ⁻¹' ((f y • T).1) := by
    show y • (⇑f ⁻¹' T.1) = ⇑f ⁻¹' (f y • T.1)
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
      Set.mem_smul_set_iff_inv_smul_mem]
    simp [map_mul]
  rw [MonoidHom.transfer_def _ T' y, MonoidHom.transfer_def ϕ T (f y)]
  unfold Subgroup.leftTransversals.diff
  apply Fintype.prod_equiv (quotientComapEquiv f H)
  intro q
  rw [MonoidHom.comp_apply]
  apply congrArg ϕ
  apply Subtype.ext
  show f ((T'.2.leftQuotientEquiv q : G₂)⁻¹ * ((y • T').2.leftQuotientEquiv q : G₂)) = _
  rw [map_mul, map_inv]
  rw [leftQuotientEquiv_preimage f T T' rfl q,
    leftQuotientEquiv_preimage f (f y • T) (y • T') hsmul q]

/-- The equivalence of left-coset spaces induced by a surjective homomorphism,
when the source subgroup is the full preimage of the target subgroup. -/
private noncomputable def quotientComapEquivOfSurjective
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G) :
    G₂ ⧸ H.comap f ≃ G ⧸ H :=
  Equiv.ofBijective
    (Quotient.map (sa := QuotientGroup.leftRel (H.comap f))
      (sb := QuotientGroup.leftRel H) f (by
        intro a b hab
        apply (QuotientGroup.leftRel_apply (s := H)).mpr
        have hab' : a⁻¹ * b ∈ H.comap f :=
          (QuotientGroup.leftRel_apply (s := H.comap f)).mp hab
        simpa [Subgroup.mem_comap, map_mul] using hab'))
    ⟨by
      intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn' with
      | h a =>
        induction q₂ using Quotient.inductionOn' with
        | h b =>
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          change ((f a : G) : G ⧸ H) = ((f b : G) : G ⧸ H) at h
          rw [QuotientGroup.eq] at h
          simpa [Subgroup.mem_comap, map_mul] using h,
    by
      intro q
      induction q using Quotient.inductionOn' with
      | h y =>
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨((x : G₂) : G₂ ⧸ H.comap f), rfl⟩⟩

/-- The surjective coset correspondence sends the class of `x` to the class of
`f x`. -/
@[simp] private theorem quotientComapEquivOfSurjective_mk
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G) (x : G₂) :
    quotientComapEquivOfSurjective f hf H ((x : G₂) : G₂ ⧸ H.comap f) =
      ((f x : G) : G ⧸ H) := rfl

/-- The surjective coset correspondence is equivariant for left translation. -/
private theorem quotientComapEquivOfSurjective_smul
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (g : G₂) (q : G₂ ⧸ H.comap f) :
    quotientComapEquivOfSurjective f hf H (g • q) =
      f g • quotientComapEquivOfSurjective f hf H q := by
  induction q using Quotient.inductionOn' with
  | h x =>
    change ((f (g * x) : G) : G ⧸ H) = ((f g * f x : G) : G ⧸ H)
    rw [map_mul]

/-- A chosen lift of the target-transversal representative corresponding to a
source coset. -/
private noncomputable def liftQuotientRep
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) (q : G₂ ⧸ H.comap f) : G₂ :=
  Classical.choose (hf (T.2.leftQuotientEquiv
    (quotientComapEquivOfSurjective f hf H q) : G))

/-- Mapping a chosen lifted representative recovers the corresponding target
representative. -/
private theorem map_liftQuotientRep
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) (q : G₂ ⧸ H.comap f) :
    f (liftQuotientRep f hf H T q) =
      (T.2.leftQuotientEquiv (quotientComapEquivOfSurjective f hf H q) : G) :=
  Classical.choose_spec (hf _)

/-- A chosen lifted representative belongs to the source coset it represents. -/
private theorem liftQuotientRep_mk
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) (q : G₂ ⧸ H.comap f) :
    ((liftQuotientRep f hf H T q : G₂) : G₂ ⧸ H.comap f) = q := by
  apply (quotientComapEquivOfSurjective f hf H).injective
  rw [quotientComapEquivOfSurjective_mk, map_liftQuotientRep]
  exact T.2.quotientGroupMk_leftQuotientEquiv _

/-- The range of the chosen lifted representatives is a left transversal of
the full preimage subgroup. -/
private noncomputable def liftLeftTransversal
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) : (H.comap f).LeftTransversal := by
  exact ⟨Set.range (liftQuotientRep f hf H T),
    isComplement_range_left (liftQuotientRep_mk f hf H T)⟩

/-- The representative of the lifted transversal maps to the corresponding
representative of the target transversal. -/
private theorem map_liftLeftTransversal_leftQuotientEquiv
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) (q : G₂ ⧸ H.comap f) :
    f ((liftLeftTransversal f hf H T).2.leftQuotientEquiv q : G₂) =
      (T.2.leftQuotientEquiv (quotientComapEquivOfSurjective f hf H q) : G) := by
  have hrep := Subgroup.IsComplement.leftQuotientEquiv_apply
    (liftQuotientRep_mk f hf H T) q
  have hrep' : ((liftLeftTransversal f hf H T).2.leftQuotientEquiv q : G₂) =
      liftQuotientRep f hf H T q := by
    unfold liftLeftTransversal
    exact hrep
  exact (congrArg f hrep').trans (map_liftQuotientRep f hf H T q)

/-- The representative of a translated lifted transversal maps to the
corresponding representative of the translated target transversal. -/
private theorem map_smul_liftLeftTransversal_leftQuotientEquiv
    (f : G₂ →* G) (hf : Function.Surjective f) (H : Subgroup G)
    (T : H.LeftTransversal) (g : G₂) (q : G₂ ⧸ H.comap f) :
    f (((g • liftLeftTransversal f hf H T).2.leftQuotientEquiv q : G₂)) =
      (((f g • T).2.leftQuotientEquiv
        (quotientComapEquivOfSurjective f hf H q) : G)) := by
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul]
  change f (g * ((liftLeftTransversal f hf H T).2.leftQuotientEquiv
    (g⁻¹ • q) : G₂)) = _
  rw [map_mul, map_liftLeftTransversal_leftQuotientEquiv,
    Subgroup.smul_apply_eq_smul_apply_inv_smul,
    quotientComapEquivOfSurjective_smul, map_inv]
  rfl

/-- Transfer commutes with a surjective group homomorphism when the source
subgroup is the full preimage of the target subgroup. -/
theorem transfer_comap_surjective [H.FiniteIndex]
    (f : G₂ →* G) (hf : Function.Surjective f)
    [(H.comap f).FiniteIndex] (ϕ : H →* A) (y : G₂) :
    MonoidHom.transfer (ϕ.comp (f.subgroupComap H)) y =
      MonoidHom.transfer ϕ (f y) := by
  letI := H.fintypeQuotientOfFiniteIndex
  letI := (H.comap f).fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  let T' : (H.comap f).LeftTransversal := liftLeftTransversal f hf H T
  rw [MonoidHom.transfer_def _ T' y, MonoidHom.transfer_def ϕ T (f y)]
  unfold Subgroup.leftTransversals.diff
  apply Fintype.prod_equiv (quotientComapEquivOfSurjective f hf H)
  intro q
  rw [MonoidHom.comp_apply]
  apply congrArg ϕ
  apply Subtype.ext
  show f ((T'.2.leftQuotientEquiv q : G₂)⁻¹ *
      ((y • T').2.leftQuotientEquiv q : G₂)) = _
  rw [map_mul, map_inv]
  rw [map_liftLeftTransversal_leftQuotientEquiv,
    map_smul_liftLeftTransversal_leftQuotientEquiv]

/-- Postcomposition with a homomorphism of commutative groups commutes with transfer.

Proved by expanding both transfers with the same left transversal and mapping the resulting
finite product through the postcomposition homomorphism. -/
theorem transfer_postcomp
    {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {H : Subgroup G} [H.FiniteIndex]
    (ϕ : H →* A) (ψ : A →* B) :
    ψ.comp (MonoidHom.transfer ϕ) =
      MonoidHom.transfer (ψ.comp ϕ) := by
  classical
  ext g
  let T : H.LeftTransversal := default
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def ϕ T g,
    MonoidHom.transfer_def (ψ.comp ϕ) T g]
  simp [Subgroup.leftTransversals.diff]

/-- Transfer only depends on the subgroup and the coefficient values. -/
theorem transfer_congr {H₁ H₂ : Subgroup G} (h : H₁ = H₂)
    [H₁.FiniteIndex] [H₂.FiniteIndex]
    (ϕ₁ : H₁ →* A) (ϕ₂ : H₂ →* A)
    (hϕ : ∀ (x : G) (hx : x ∈ H₁), ϕ₁ ⟨x, hx⟩ = ϕ₂ ⟨x, h ▸ hx⟩) (y : G) :
    MonoidHom.transfer ϕ₁ y = MonoidHom.transfer ϕ₂ y := by
  subst h
  have : ϕ₁ = ϕ₂ := MonoidHom.ext fun x => hϕ x.1 x.2
  subst this
  rfl

/-- A homomorphism into a commutative group is conjugation invariant. -/
theorem monoidHom_apply_conj (ψ : G →* A) (g y : G) :
    ψ (g * y * g⁻¹) = ψ y := by
  rw [map_mul, map_mul, map_inv, mul_comm (ψ g), mul_assoc, mul_inv_cancel, mul_one]

end Transport

end LocalFieldBasics
