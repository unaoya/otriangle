import Mathlib.GroupTheory.Transfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Degree-two cohomological corestriction

This file constructs corestriction from a finite-index subgroup `H ≤ G` in degree two.
For a left transversal with representative function `r`, put
`κ(g,q) = r(q)⁻¹ g r(g⁻¹q) ∈ H`.  The transferred inhomogeneous cochain is

`Cor(c)(g,h) = ∑ q, r(q) • c(κ(g,q), κ(h,g⁻¹q))`.

The construction is first carried out over a general commutative coefficient ring.  The exported
integral declarations retain the signatures fixed by the reciprocity blueprint.

## Main results

* `transferCochain₂`: degree-two transfer on integral cochains.
* `transferCochain₂_cocycle`: transfer preserves two-cocycles.
* `transferCochain₂_coboundary`: transfer preserves two-coboundaries.
* `coresH2`: the induced morphism on ordinary second group cohomology.
* `res_comp_coresH2_eq_index`: restriction followed by corestriction is the index multiple.
* `tateInfH2`, `tateResH2`, `tateCoresH2`: positive-degree Tate transports.
* `tate_res_comp_coresH2_eq_index`: the Tate `H²` restriction--corestriction identity.
* `infH2_mono_of_H1IsZero`: injectivity of `H²` inflation when subgroup `H¹` vanishes.
* `infRes_comp_eq_zero`: the degree-two inflation--restriction composite is zero.
* `infRes_exact_of_H1IsZero`: exactness of degree-two inflation--restriction when subgroup
  `H¹` vanishes.
-/

open CategoryTheory Limits
open MulAction

noncomputable section

namespace LocalFieldBasics

universe u

variable {G : Type u} [Group G]

/-- The representative of a left coset selected by a left transversal. -/
noncomputable def transferRepresentative (H : Subgroup G) (T : H.LeftTransversal)
    (q : G ⧸ H) : G :=
  T.2.leftQuotientEquiv q

/-- The selected representative maps back to its original left coset. -/
@[simp]
theorem transferRepresentative_quotient (H : Subgroup G) (T : H.LeftTransversal)
    (q : G ⧸ H) :
    Quotient.mk'' (transferRepresentative H T q) = q :=
  T.2.quotientGroupMk_leftQuotientEquiv q

/-- The subgroup factor `κ(g,q) = r(q)⁻¹ g r(g⁻¹q)` comparing translated representatives. -/
noncomputable def transferFactor (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (q : G ⧸ H) : H :=
  ⟨(transferRepresentative H T q)⁻¹ *
      (g * transferRepresentative H T (g⁻¹ • q)), by
    rw [← QuotientGroup.leftRel_apply]
    apply Quotient.exact'
    rw [transferRepresentative_quotient]
    calc
      q = g • (g⁻¹ • q) := by simp
      _ = (fun z : G ⧸ H => g • z)
          (Quotient.mk'' (transferRepresentative H T (g⁻¹ • q))) := by
        exact congrArg (fun z : G ⧸ H => g • z)
          (transferRepresentative_quotient H T (g⁻¹ • q)).symm
      _ = Quotient.mk'' (g * transferRepresentative H T (g⁻¹ • q)) := rfl⟩

/-- The ambient-group value of the subgroup factor `κ(g,q)`. -/
@[simp]
theorem transferFactor_coe (H : Subgroup G) (T : H.LeftTransversal)
    (g : G) (q : G ⧸ H) :
    (transferFactor H T g q : G) =
      (transferRepresentative H T q)⁻¹ * g *
        transferRepresentative H T (g⁻¹ • q) := by
  simp [transferFactor, mul_assoc]

/-- The factors satisfy `κ(gh,q) = κ(g,q) κ(h,g⁻¹q)`. -/
theorem transferFactor_mul (H : Subgroup G) (T : H.LeftTransversal)
    (g h : G) (q : G ⧸ H) :
    transferFactor H T (g * h) q =
      transferFactor H T g q * transferFactor H T h (g⁻¹ • q) := by
  ext
  simp only [transferFactor_coe, Subgroup.coe_mul]
  simp [mul_assoc, mul_smul]

/-- Multiplying the representative by its factor recovers the translated representative. -/
theorem transferRepresentative_mul_transferFactor (H : Subgroup G)
    (T : H.LeftTransversal) (g : G) (q : G ⧸ H) :
    transferRepresentative H T q * transferFactor H T g q =
      g * transferRepresentative H T (g⁻¹ • q) := by
  rw [transferFactor_coe]
  simp [mul_assoc]

variable {R : Type u} [CommRing R] (A : Rep R G)

/-- The ambient action transports a subgroup factor to the translated representative. -/
theorem transferRepresentative_action_transferFactor (H : Subgroup G)
    (T : H.LeftTransversal) (g : G) (q : G ⧸ H) (a : A) :
    A.ρ (transferRepresentative H T q)
        ((Rep.res H.subtype A).ρ (transferFactor H T g q) a) =
      A.ρ g (A.ρ (transferRepresentative H T (g⁻¹ • q)) a) := by
  change A.ρ (transferRepresentative H T q)
      (A.ρ (transferFactor H T g q : G) a) = _
  simpa only [map_mul, Module.End.mul_apply] using congrArg (fun x : G => A.ρ x a)
    (transferRepresentative_mul_transferFactor H T g q)

/-- The two-cocycle identity for one summand of the transferred cochain. -/
theorem transferCocycle_summand (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → A) (hc : c ∈ groupCohomology.cocycles₂ (Rep.res H.subtype A))
    (g h j : G) (q : G ⧸ H) :
    A.ρ (transferRepresentative H T q)
          (c (transferFactor H T (g * h) q,
            transferFactor H T j ((g * h)⁻¹ • q))) +
        A.ρ (transferRepresentative H T q)
          (c (transferFactor H T g q, transferFactor H T h (g⁻¹ • q))) =
      A.ρ g
          (A.ρ (transferRepresentative H T (g⁻¹ • q))
            (c (transferFactor H T h (g⁻¹ • q),
              transferFactor H T j (h⁻¹ • (g⁻¹ • q))))) +
        A.ρ (transferRepresentative H T q)
          (c (transferFactor H T g q,
            transferFactor H T (h * j) (g⁻¹ • q))) := by
  rw [transferFactor_mul H T g h q, transferFactor_mul H T h j (g⁻¹ • q)]
  simp only [mul_inv_rev, mul_smul]
  have hcq := (groupCohomology.mem_cocycles₂_iff
      (A := Rep.res H.subtype A) c).1 hc
    (transferFactor H T g q) (transferFactor H T h (g⁻¹ • q))
    (transferFactor H T j (h⁻¹ • (g⁻¹ • q)))
  have := congrArg (fun a : A => A.ρ (transferRepresentative H T q) a) hcq
  simp only [map_add] at this
  rw [transferRepresentative_action_transferFactor A H T g q] at this
  exact this

/-- One left-coset summand of the degree-one homotopy comparing transfer after restriction with
the index multiple. -/
noncomputable def transferResHomotopySummand (H : Subgroup G)
    (T : H.LeftTransversal) (c : groupCohomology.cocycles₂ A)
    (g : G) (q : G ⧸ H) : A :=
  c (transferRepresentative H T q, transferFactor H T g q) -
    c (g, transferRepresentative H T (g⁻¹ • q))

/-- The cocycle identity identifies a transferred restriction summand with the corresponding
degree-one homotopy summand, up to one copy of the original cocycle. -/
theorem transferResHomotopySummand_identity (H : Subgroup G)
    (T : H.LeftTransversal) (c : groupCohomology.cocycles₂ A)
    (g h : G) (q : G ⧸ H) :
    A.ρ (transferRepresentative H T q)
          (c ((transferFactor H T g q : G),
            (transferFactor H T h (g⁻¹ • q) : G))) - c (g, h) =
      A.ρ g (transferResHomotopySummand A H T c h (g⁻¹ • q)) -
        transferResHomotopySummand A H T c (g * h) q +
        transferResHomotopySummand A H T c g q := by
  have hc' := (groupCohomology.mem_cocycles₂_iff c).1 c.2
  have h₁ := hc' (transferRepresentative H T q)
    (transferFactor H T g q : G)
    (transferFactor H T h (g⁻¹ • q) : G)
  have h₂ := hc' g (transferRepresentative H T (g⁻¹ • q))
    (transferFactor H T h (g⁻¹ • q) : G)
  have h₃ := hc' g h (transferRepresentative H T ((g * h)⁻¹ • q))
  rw [transferRepresentative_mul_transferFactor H T g q,
    ← Subgroup.coe_mul, ← transferFactor_mul H T g h q] at h₁
  rw [transferRepresentative_mul_transferFactor H T h (g⁻¹ • q)] at h₂
  simp only [mul_inv_rev, mul_smul] at h₃
  have h₁' :
      A.ρ (transferRepresentative H T q)
          (c ((transferFactor H T g q : G),
            (transferFactor H T h (g⁻¹ • q) : G))) =
        c (g * transferRepresentative H T (g⁻¹ • q),
            (transferFactor H T h (g⁻¹ • q) : G)) +
          c (transferRepresentative H T q, (transferFactor H T g q : G)) -
          c (transferRepresentative H T q, (transferFactor H T (g * h) q : G)) := by
    calc
      _ = (A.ρ (transferRepresentative H T q)
            (c ((transferFactor H T g q : G),
              (transferFactor H T h (g⁻¹ • q) : G))) +
            c (transferRepresentative H T q,
              (transferFactor H T (g * h) q : G))) -
            c (transferRepresentative H T q,
              (transferFactor H T (g * h) q : G)) := by abel
      _ = _ := by rw [← h₁]
  have h₂' :
      c (g * transferRepresentative H T (g⁻¹ • q),
          (transferFactor H T h (g⁻¹ • q) : G)) =
        A.ρ g (c (transferRepresentative H T (g⁻¹ • q),
            (transferFactor H T h (g⁻¹ • q) : G))) +
          c (g, h * transferRepresentative H T (h⁻¹ • (g⁻¹ • q))) -
          c (g, transferRepresentative H T (g⁻¹ • q)) := by
    calc
      _ = (c (g * transferRepresentative H T (g⁻¹ • q),
              (transferFactor H T h (g⁻¹ • q) : G)) +
            c (g, transferRepresentative H T (g⁻¹ • q))) -
          c (g, transferRepresentative H T (g⁻¹ • q)) := by abel
      _ = _ := by rw [h₂]
  have h₃' :
      c (g, h * transferRepresentative H T (h⁻¹ • (g⁻¹ • q))) =
        c (g * h, transferRepresentative H T (h⁻¹ • (g⁻¹ • q))) + c (g, h) -
          A.ρ g (c (h, transferRepresentative H T (h⁻¹ • (g⁻¹ • q)))) := by
    calc
      _ = (A.ρ g (c (h, transferRepresentative H T (h⁻¹ • (g⁻¹ • q)))) +
            c (g, h * transferRepresentative H T (h⁻¹ • (g⁻¹ • q)))) -
          A.ρ g (c (h, transferRepresentative H T (h⁻¹ • (g⁻¹ • q)))) := by abel
      _ = _ := by rw [← h₃]
  simp only [transferResHomotopySummand, mul_inv_rev, mul_smul]
  rw [h₁', h₂', h₃', map_sub]
  abel

/-- The standard quotient map `H2π`, followed by the explicit `Z²/B²` comparison, is the
quotient map of the explicit left-homology model. -/
theorem H2π_comp_H2Iso_hom_explicit (B : Rep R G) :
    groupCohomology.H2π B ≫ (groupCohomology.H2Iso B).hom =
      (groupCohomology.shortComplexH2 B).moduleCatLeftHomologyData.π := by
  rw [groupCohomology.H2π, Category.assoc,
    groupCohomology.π_comp_H2Iso_hom]
  simp

/-- Inflation on second cohomology is injective over a general coefficient ring when the first
cohomology of the normal subgroup vanishes. -/
theorem infH2_mono_of_H1IsZeroAux (A : Rep R G) (N : Subgroup G) [N.Normal]
    (h1 : IsZero (groupCohomology (Rep.res N.subtype A) 1)) :
    Function.Injective ((groupCohomology.infNatTrans R N 2).app A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using groupCohomology.H2_induction_on with
  | @h c =>
    let lift : (Rep.res (QuotientGroup.mk' N)
        (A.quotientToInvariants N)).ρ.IntertwiningMap A.ρ :=
      A.ρ.quotientToInvariants_lift N
    let φ : Rep.res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
      Rep.ofHom lift
    let ic : groupCohomology.cocycles₂ A :=
      groupCohomology.mapCocycles₂ (QuotientGroup.mk' N) φ c
    have hinf := groupCohomology.H2π_comp_map
      (f := QuotientGroup.mk' N) (φ := φ)
    have hinf_apply := congrArg (fun f => f.hom c) hinf
    change groupCohomology.map (QuotientGroup.mk' N) φ 2
        (groupCohomology.H2π (A.quotientToInvariants N) c) =
      groupCohomology.H2π A ic at hinf_apply
    dsimp only [groupCohomology.infNatTrans] at hx
    change groupCohomology.map (QuotientGroup.mk' N) φ 2
        (groupCohomology.H2π (A.quotientToInvariants N) c) = 0 at hx
    rw [hinf_apply] at hx
    rcases (groupCohomology.H2π_eq_zero_iff ic).1 hx with ⟨f, hf⟩
    let aQ : A.quotientToInvariants N := c (1, 1)
    let a : A := aQ.1
    have hc := (groupCohomology.mem_cocycles₂_iff c).1 c.2
    have hleft : ∀ q : G ⧸ N, c (1, q) = aQ := by
      intro q
      have h := hc 1 1 q
      simp only [one_mul, map_one, Module.End.one_apply] at h
      dsimp only [aQ]
      exact (add_left_cancel h).symm
    have hright : ∀ q : G ⧸ N,
        c (q, 1) = (A.quotientToInvariants N).ρ q aQ := by
      intro q
      have h := hc q 1 1
      simp only [mul_one] at h
      dsimp only [aQ]
      exact add_right_cancel h
    let z : N → A := fun s => f s.1 - a
    have hz : z ∈ groupCohomology.cocycles₁ (Rep.res N.subtype A) := by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro s t
      have hfst := congr_fun hf (s.1, t.1)
      rw [groupCohomology.d₁₂_hom_apply] at hfst
      change A.ρ s.1 (f t.1) - f (s.1 * t.1) + f s.1 = ic (s.1, t.1) at hfst
      have hic : ic (s.1, t.1) = a := by
        change (c (QuotientGroup.mk' N s.1, QuotientGroup.mk' N t.1)).1 = a
        have hs : QuotientGroup.mk' N s.1 = 1 := (QuotientGroup.eq_one_iff s.1).2 s.2
        have ht : QuotientGroup.mk' N t.1 = 1 := (QuotientGroup.eq_one_iff t.1).2 t.2
        have hp : (QuotientGroup.mk' N s.1, QuotientGroup.mk' N t.1) =
            (1, 1) := congrArg₂ Prod.mk hs ht
        exact (congrArg Subtype.val (congrArg (fun w => c w) hp)).trans rfl
      rw [hic] at hfst
      change f (s.1 * t.1) - a =
        A.ρ s.1 (f t.1 - a) + (f s.1 - a)
      have haN : A.ρ s.1 a = a := aQ.2 s
      rw [map_sub, haN]
      have hadd : A.ρ s.1 (f t.1) + f s.1 = a + f (s.1 * t.1) := by
        calc
          _ = (A.ρ s.1 (f t.1) - f (s.1 * t.1) + f s.1) +
              f (s.1 * t.1) := by abel
          _ = _ := by rw [hfst]
      calc
        f (s.1 * t.1) - a = (a + f (s.1 * t.1)) - a - a := by abel
        _ = (A.ρ s.1 (f t.1) + f s.1) - a - a := by rw [hadd]
        _ = A.ρ s.1 (f t.1) - a + (f s.1 - a) := by abel
    let zc : groupCohomology.cocycles₁ (Rep.res N.subtype A) := ⟨z, hz⟩
    have hzclass : groupCohomology.H1π (Rep.res N.subtype A) zc = 0 := by
      have hid : 𝟙 (groupCohomology (Rep.res N.subtype A) 1) = 0 :=
        h1.eq_of_src _ _
      have he := congrArg
        (fun m => m.hom (groupCohomology.H1π (Rep.res N.subtype A) zc)) hid
      simpa using he
    rcases (groupCohomology.H1π_eq_zero_iff zc).1 hzclass with ⟨y, hy⟩
    let f0 : G → A := fun g => f g - a - (A.ρ g y - y)
    have hf0N : ∀ s : N, f0 s.1 = 0 := by
      intro s
      have hys := congr_fun hy s
      change A.ρ s.1 y - y = f s.1 - a at hys
      dsimp only [f0]
      rw [hys]
      abel
    have hf0d : ∀ g h : G,
        A.ρ g (f0 h) - f0 (g * h) + f0 g =
          (c (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 - A.ρ g a := by
      intro g h
      have hfg := congr_fun hf (g, h)
      rw [groupCohomology.d₁₂_hom_apply] at hfg
      change A.ρ g (f h) - f (g * h) + f g =
        (c (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 at hfg
      rw [← hfg]
      dsimp only [f0]
      simp only [map_sub, map_mul, Module.End.mul_apply]
      abel
    have hf0Right : ∀ (g : G) (s : N), f0 (g * s.1) = f0 g := by
      intro g s
      have hd := hf0d g s.1
      have hs : QuotientGroup.mk' N s.1 = 1 :=
        (QuotientGroup.eq_one_iff s.1).2 s.2
      have hr := congrArg Subtype.val (hright (QuotientGroup.mk' N g))
      change (c (QuotientGroup.mk' N g, 1)).1 = A.ρ g a at hr
      rw [hf0N, map_zero, hs, hr, sub_self] at hd
      have hd' : f0 g - f0 (g * s.1) = 0 := by
        calc
          _ = 0 - f0 (g * s.1) + f0 g := by abel
          _ = 0 := hd
      exact (eq_of_sub_eq_zero hd').symm
    have hf0Left : ∀ (s : N) (g : G), f0 (s.1 * g) = A.ρ s.1 (f0 g) := by
      intro s g
      have hd := hf0d s.1 g
      have hs : QuotientGroup.mk' N s.1 = 1 :=
        (QuotientGroup.eq_one_iff s.1).2 s.2
      have hl := congrArg Subtype.val (hleft (QuotientGroup.mk' N g))
      change (c (1, QuotientGroup.mk' N g)).1 = a at hl
      have haN : A.ρ s.1 a = a := aQ.2 s
      rw [hf0N, add_zero, hs, hl, haN, sub_self] at hd
      exact (eq_of_sub_eq_zero hd).symm
    have hf0Invariant : ∀ (g : G) (s : N), A.ρ s.1 (f0 g) = f0 g := by
      intro g s
      let n : N := ⟨g⁻¹ * s.1 * g,
        Subgroup.Normal.conj_mem' (inferInstance : N.Normal) s.1 s.2 g⟩
      calc
        A.ρ s.1 (f0 g) = f0 (s.1 * g) := (hf0Left s g).symm
        _ = f0 (g * n.1) := by simp [n, mul_assoc]
        _ = f0 g := hf0Right g n
    let F : (G ⧸ N) → A.quotientToInvariants N :=
      fun q => Quotient.liftOn' q
        (fun g => ⟨f0 g, fun s => hf0Invariant g s⟩) (by
          intro g h hgh
          apply Subtype.ext
          have hn : g⁻¹ * h ∈ N := QuotientGroup.leftRel_apply.1 hgh
          have hh := hf0Right g (⟨g⁻¹ * h, hn⟩ : N)
          simpa using hh.symm)
    apply (groupCohomology.H2π_eq_zero_iff c).2
    rw [groupCohomology.coboundaries₂]
    refine ⟨fun q => F q + aQ, ?_⟩
    funext qr
    obtain ⟨q, r⟩ := qr
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction r using QuotientGroup.induction_on with
      | H h =>
        rw [groupCohomology.d₁₂_hom_apply]
        apply Subtype.ext
        change A.ρ g (f0 h + a) - (f0 (g * h) + a) + (f0 g + a) =
          (c (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1
        rw [map_add]
        have hd := hf0d g h
        calc
          _ = (A.ρ g (f0 h) - f0 (g * h) + f0 g) + A.ρ g a := by abel
          _ = _ := by rw [hd]; abel

/-- Inflation followed by restriction to the normal subgroup is zero in degree two over a general
coefficient ring. -/
theorem infRes_comp_eq_zeroAux (A : Rep R G) (N : Subgroup G) [N.Normal] :
    (groupCohomology.infNatTrans R N 2).app A ≫
        (groupCohomology.resNatTrans R N.subtype 2).app A = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine groupCohomology.H2_induction_on x ?_
  intro c
  let lift : (Rep.res (QuotientGroup.mk' N)
      (A.quotientToInvariants N)).ρ.IntertwiningMap A.ρ :=
    A.ρ.quotientToInvariants_lift N
  let φ : Rep.res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
    Rep.ofHom lift
  let ic : groupCohomology.cocycles₂ A :=
    groupCohomology.mapCocycles₂ (QuotientGroup.mk' N) φ c
  let rc : groupCohomology.cocycles₂ (Rep.res N.subtype A) :=
    groupCohomology.mapCocycles₂ N.subtype (𝟙 _) ic
  have hinf := groupCohomology.H2π_comp_map
    (f := QuotientGroup.mk' N) (φ := φ)
  have hinf_apply := congrArg (fun f => f.hom c) hinf
  change groupCohomology.map (QuotientGroup.mk' N) φ 2
      (groupCohomology.H2π (A.quotientToInvariants N) c) =
    groupCohomology.H2π A ic at hinf_apply
  have hres := groupCohomology.H2π_comp_map
    (f := N.subtype) (φ := 𝟙 (Rep.res N.subtype A))
  have hres_apply := congrArg (fun f => f.hom ic) hres
  change groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 2
      (groupCohomology.H2π A ic) =
    groupCohomology.H2π (Rep.res N.subtype A) rc at hres_apply
  dsimp only [groupCohomology.infNatTrans, groupCohomology.resNatTrans]
  change groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 2
      (groupCohomology.map (QuotientGroup.mk' N) φ 2
        (groupCohomology.H2π (A.quotientToInvariants N) c)) = 0
  rw [hinf_apply, hres_apply]
  apply (groupCohomology.H2π_eq_zero_iff rc).2
  rw [groupCohomology.coboundaries₂]
  let a : A := (c (1, 1)).1
  refine ⟨fun _ : N => a, ?_⟩
  funext st
  obtain ⟨s, t⟩ := st
  rw [groupCohomology.d₁₂_hom_apply]
  change A.ρ s.1 a - a + a = rc (s, t)
  have ha : A.ρ s.1 a = a := (c (1, 1)).2 s
  rw [ha, sub_self, zero_add]
  change (c (1, 1)).1 =
    (c (QuotientGroup.mk' N s.1, QuotientGroup.mk' N t.1)).1
  have hs : QuotientGroup.mk' N s.1 = 1 := (QuotientGroup.eq_one_iff s.1).2 s.2
  have ht : QuotientGroup.mk' N t.1 = 1 := (QuotientGroup.eq_one_iff t.1).2 t.2
  have hp : (QuotientGroup.mk' N s.1, QuotientGroup.mk' N t.1) =
      (1, 1) := congrArg₂ Prod.mk hs ht
  exact congrArg Subtype.val (congrArg (fun z => c z) hp).symm

/-- Exactness of degree-two inflation--restriction over a general coefficient ring when
the normal-subgroup first cohomology vanishes.

Proved by extending a subgroup coboundary, killing the two mixed terms using `H¹ = 0`, and
descending the normalized two-cocycle to the quotient representation. -/
theorem infRes_exact_of_H1IsZeroAux (A : Rep R G) (N : Subgroup G) [N.Normal]
    (h1 : IsZero (groupCohomology (Rep.res N.subtype A) 1)) :
    Function.Exact ((groupCohomology.infNatTrans R N 2).app A)
      ((groupCohomology.resNatTrans R N.subtype 2).app A) := by
  classical
  intro x
  constructor
  · intro hx
    induction x using groupCohomology.H2_induction_on with
    | @h c =>
      let rc : groupCohomology.cocycles₂ (Rep.res N.subtype A) :=
        groupCohomology.mapCocycles₂ N.subtype (𝟙 _) c
      have hres := groupCohomology.H2π_comp_map
        (f := N.subtype) (φ := 𝟙 (Rep.res N.subtype A))
      have hres_apply := congrArg (fun f => f.hom c) hres
      change groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 2
          (groupCohomology.H2π A c) =
        groupCohomology.H2π (Rep.res N.subtype A) rc at hres_apply
      change groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 2
          (groupCohomology.H2π A c) = 0 at hx
      rw [hres_apply] at hx
      rcases (groupCohomology.H2π_eq_zero_iff rc).1 hx with ⟨fN, hfN⟩
      let f : G → A := fun g => if hg : g ∈ N then fN ⟨g, hg⟩ else 0
      have hf_apply (s : N) : f s.1 = fN s := by
        simp [f, s.2]
      let c0 : groupCohomology.cocycles₂ A :=
        ⟨(c : G × G → A) - (groupCohomology.d₁₂ A).hom f,
          (groupCohomology.cocycles₂ A).sub_mem c.2
            (groupCohomology.d₁₂_apply_mem_cocycles₂ f)⟩
      have hc0N (s t : N) : c0 (s.1, t.1) = 0 := by
        have hst := congr_fun hfN (s, t)
        rw [groupCohomology.d₁₂_hom_apply] at hst
        change A.ρ s.1 (fN t) - fN (s * t) + fN s = c (s.1, t.1) at hst
        change c (s.1, t.1) -
          (A.ρ s.1 (f t.1) - f (s.1 * t.1) + f s.1) = 0
        rw [hf_apply t, show s.1 * t.1 = (s * t).1 from rfl,
          hf_apply (s * t), hf_apply s, ← hst]
        abel
      let rep : G → G := fun g =>
        transferRepresentative N default (QuotientGroup.mk' N g)
      have hrep_quot (g : G) :
          QuotientGroup.mk' N (rep g) = QuotientGroup.mk' N g := by
        exact transferRepresentative_quotient N default (QuotientGroup.mk' N g)
      let tail : (g : G) → N := fun g =>
        ⟨(rep g)⁻¹ * g,
          QuotientGroup.leftRel_apply.1 (Quotient.exact' (hrep_quot g))⟩
      have hrep_tail (g : G) : rep g * (tail g).1 = g := by
        simp [tail]
      have hquot_right (g : G) (s : N) :
          QuotientGroup.mk' N (g * s.1) = QuotientGroup.mk' N g := by
        have hs : QuotientGroup.mk' N s.1 = 1 :=
          (QuotientGroup.eq_one_iff s.1).2 s.2
        rw [map_mul, hs, mul_one]
      have hrep_right (g : G) (s : N) : rep (g * s.1) = rep g := by
        exact congrArg (transferRepresentative N default) (hquot_right g s)
      have htail_right (g : G) (s : N) : tail (g * s.1) = tail g * s := by
        apply Subtype.ext
        change (rep (g * s.1))⁻¹ * (g * s.1) = ((rep g)⁻¹ * g) * s.1
        rw [hrep_right]
        simp only [mul_assoc]
      let bR : G → A := fun g => -c0 (rep g, (tail g).1)
      have hbR_right (g : G) (s : N) :
          bR (g * s.1) = bR g - c0 (g, s.1) := by
        have hc := (groupCohomology.mem_cocycles₂_iff c0).1 c0.2
          (rep g) (tail g).1 s.1
        rw [hrep_tail, hc0N, map_zero, zero_add] at hc
        dsimp only [bR]
        rw [hrep_right, htail_right]
        change -c0 (rep g, ((tail g * s : N) : G)) =
          -c0 (rep g, (tail g).1) - c0 (g, s.1)
        simp only [Subgroup.coe_mul]
        rw [← hc]
        abel
      have hbRN (s : N) : bR s.1 = 0 := by
        have hrepN : rep s.1 ∈ N :=
          (QuotientGroup.eq_one_iff (rep s.1)).1
            ((hrep_quot s.1).trans ((QuotientGroup.eq_one_iff s.1).2 s.2))
        dsimp only [bR]
        rw [hc0N ⟨rep s.1, hrepN⟩ (tail s.1), neg_zero]
      let c1 : groupCohomology.cocycles₂ A :=
        ⟨(c0 : G × G → A) - (groupCohomology.d₁₂ A).hom bR,
          (groupCohomology.cocycles₂ A).sub_mem c0.2
            (groupCohomology.d₁₂_apply_mem_cocycles₂ bR)⟩
      have hc1Right (g : G) (s : N) : c1 (g, s.1) = 0 := by
        rw [show c1 (g, s.1) = c0 (g, s.1) -
          (A.ρ g (bR s.1) - bR (g * s.1) + bR g) by
            rfl, hbRN, map_zero, zero_sub, hbR_right]
        abel
      have hc1Second (g h : G) (s : N) :
          c1 (g, h * s.1) = c1 (g, h) := by
        have hc := (groupCohomology.mem_cocycles₂_iff c1).1 c1.2 g h s.1
        rw [hc1Right, hc1Right, map_zero, zero_add] at hc
        simpa using hc.symm
      let repQ : (G ⧸ N) → G := fun q => transferRepresentative N default q
      let z : (G ⧸ N) → N → A := fun q s => c1 (s.1, repQ q)
      have hz (q : G ⧸ N) :
          z q ∈ groupCohomology.cocycles₁ (Rep.res N.subtype A) := by
        rw [groupCohomology.mem_cocycles₁_iff]
        intro s t
        let n : N := ⟨(repQ q)⁻¹ * t.1 * repQ q,
          Subgroup.Normal.conj_mem' (inferInstance : N.Normal) t.1 t.2 (repQ q)⟩
        have htr : t.1 * repQ q = repQ q * n.1 := by
          simp [n, mul_assoc]
        have hc := (groupCohomology.mem_cocycles₂_iff c1).1 c1.2
          s.1 t.1 (repQ q)
        rw [hc1Right, htr, hc1Second] at hc
        change z q (s * t) = A.ρ s.1 (z q t) + z q s
        dsimp only [z]
        simpa only [Subgroup.coe_mul, add_zero] using hc
      have hyExists (q : G ⧸ N) :
          ∃ y : A, ∀ s : N, A.ρ s.1 y - y = z q s := by
        let zc : groupCohomology.cocycles₁ (Rep.res N.subtype A) := ⟨z q, hz q⟩
        have hzclass :
            groupCohomology.H1π (Rep.res N.subtype A) zc = 0 := by
          have hid : 𝟙 (groupCohomology (Rep.res N.subtype A) 1) = 0 :=
            h1.eq_of_src _ _
          have he := congrArg
            (fun m => m.hom (groupCohomology.H1π (Rep.res N.subtype A) zc)) hid
          simpa using he
        rcases (groupCohomology.H1π_eq_zero_iff zc).1 hzclass with ⟨y, hy⟩
        refine ⟨y, fun s => ?_⟩
        have hys := congr_fun hy s
        change A.ρ s.1 y - y = z q s at hys
        exact hys
      let y0 : (G ⧸ N) → A := fun q => Classical.choose (hyExists q)
      have hy0 (q : G ⧸ N) (s : N) :
          A.ρ s.1 (y0 q) - y0 q = z q s :=
        Classical.choose_spec (hyExists q) s
      have hrepQOne : repQ 1 ∈ N :=
        (QuotientGroup.eq_one_iff (repQ 1)).1
          (transferRepresentative_quotient N default 1)
      have hzOne (s : N) : z 1 s = 0 := by
        dsimp only [z]
        exact hc1Right s.1 ⟨repQ 1, hrepQOne⟩
      have hy0One (s : N) : A.ρ s.1 (y0 1) - y0 1 = 0 := by
        rw [hy0, hzOne]
      let y : (G ⧸ N) → A := fun q => y0 q - y0 1
      have hy (q : G ⧸ N) (s : N) :
          A.ρ s.1 (y q) - y q = z q s := by
        have hq := hy0 q s
        have hOne := hy0One s
        dsimp only [y]
        calc
          A.ρ s.1 (y0 q - y0 1) - (y0 q - y0 1) =
              (A.ρ s.1 (y0 q) - y0 q) -
                (A.ρ s.1 (y0 1) - y0 1) := by rw [map_sub]; abel
          _ = z q s - 0 := by rw [hq, hOne]
          _ = z q s := sub_zero _
      have hyOne : y 1 = 0 := by
        dsimp only [y]
        exact sub_self _
      let bL : G → A := fun g => y (QuotientGroup.mk' N g)
      have hbLN (s : N) : bL s.1 = 0 := by
        dsimp only [bL]
        have hs : QuotientGroup.mk' N s.1 = 1 :=
          (QuotientGroup.eq_one_iff s.1).2 s.2
        rw [hs, hyOne]
      have hquot_left (s : N) (g : G) :
          QuotientGroup.mk' N (s.1 * g) = QuotientGroup.mk' N g := by
        have hs : QuotientGroup.mk' N s.1 = 1 :=
          (QuotientGroup.eq_one_iff s.1).2 s.2
        rw [map_mul, hs, one_mul]
      have hbLRight (g : G) (s : N) : bL (g * s.1) = bL g := by
        dsimp only [bL]
        rw [hquot_right]
      have hbLLeft (s : N) (g : G) : bL (s.1 * g) = bL g := by
        dsimp only [bL]
        rw [hquot_left]
      have hc1Rep (s : N) (g : G) : c1 (s.1, g) = c1 (s.1, rep g) := by
        calc
          c1 (s.1, g) = c1 (s.1, rep g * (tail g).1) := by rw [hrep_tail]
          _ = c1 (s.1, rep g) := hc1Second s.1 (rep g) (tail g)
      let c2 : groupCohomology.cocycles₂ A :=
        ⟨(c1 : G × G → A) - (groupCohomology.d₁₂ A).hom bL,
          (groupCohomology.cocycles₂ A).sub_mem c1.2
            (groupCohomology.d₁₂_apply_mem_cocycles₂ bL)⟩
      have hc2Right (g : G) (s : N) : c2 (g, s.1) = 0 := by
        rw [show c2 (g, s.1) = c1 (g, s.1) -
          (A.ρ g (bL s.1) - bL (g * s.1) + bL g) by
            rfl, hc1Right, hbLN, map_zero, hbLRight]
        abel
      have hc2Left (s : N) (g : G) : c2 (s.1, g) = 0 := by
        rw [show c2 (s.1, g) = c1 (s.1, g) -
          (A.ρ s.1 (bL g) - bL (s.1 * g) + bL s.1) by
            rfl, hbLLeft, hbLN, add_zero]
        have hysg := hy (QuotientGroup.mk' N g) s
        change A.ρ s.1 (bL g) - bL g = c1 (s.1, rep g) at hysg
        rw [hysg, hc1Rep]
        exact sub_self _
      have hc2Second (g h : G) (s : N) :
          c2 (g, h * s.1) = c2 (g, h) := by
        have hc := (groupCohomology.mem_cocycles₂_iff c2).1 c2.2 g h s.1
        rw [hc2Right, hc2Right, map_zero, zero_add] at hc
        simpa using hc.symm
      have hc2First (g : G) (s : N) (h : G) :
          c2 (g * s.1, h) = c2 (g, h) := by
        let n : N := ⟨h⁻¹ * s.1 * h,
          Subgroup.Normal.conj_mem' (inferInstance : N.Normal) s.1 s.2 h⟩
        have hsh : s.1 * h = h * n.1 := by
          simp [n, mul_assoc]
        have hc := (groupCohomology.mem_cocycles₂_iff c2).1 c2.2 g s.1 h
        rw [hc2Right, hc2Left, map_zero, zero_add, hsh, hc2Second] at hc
        simpa using hc
      have hc2Invariant (g h : G) (s : N) :
          A.ρ s.1 (c2 (g, h)) = c2 (g, h) := by
        let n : N := ⟨g⁻¹ * s.1 * g,
          Subgroup.Normal.conj_mem' (inferInstance : N.Normal) s.1 s.2 g⟩
        have hsg : s.1 * g = g * n.1 := by
          simp [n, mul_assoc]
        have hc := (groupCohomology.mem_cocycles₂_iff c2).1 c2.2 s.1 g h
        rw [hc2Left, hc2Left, hsg, hc2First, add_zero] at hc
        simpa using hc.symm
      let cQ : (G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N := fun qr =>
        ⟨c2 (repQ qr.1, repQ qr.2), fun s =>
          hc2Invariant (repQ qr.1) (repQ qr.2) s⟩
      have hcQ_factor (g h : G) :
          (cQ (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 = c2 (g, h) := by
        change c2 (rep g, rep h) = c2 (g, h)
        calc
          c2 (rep g, rep h) = c2 (rep g * (tail g).1, rep h) :=
            (hc2First (rep g) (tail g) (rep h)).symm
          _ = c2 (g, rep h) := by rw [hrep_tail]
          _ = c2 (g, rep h * (tail h).1) :=
            (hc2Second g (rep h) (tail h)).symm
          _ = c2 (g, h) := by rw [hrep_tail]
      have hcQ :
          cQ ∈ groupCohomology.cocycles₂ (A.quotientToInvariants N) := by
        rw [groupCohomology.mem_cocycles₂_iff]
        intro q r t
        induction q using QuotientGroup.induction_on with
        | H g =>
          induction r using QuotientGroup.induction_on with
          | H h =>
            induction t using QuotientGroup.induction_on with
            | H j =>
              apply Subtype.ext
              change
                (cQ (QuotientGroup.mk' N (g * h), QuotientGroup.mk' N j)).1 +
                    (cQ (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 =
                  A.ρ g
                      (cQ (QuotientGroup.mk' N h, QuotientGroup.mk' N j)).1 +
                    (cQ (QuotientGroup.mk' N g,
                      QuotientGroup.mk' N (h * j))).1
              rw [hcQ_factor, hcQ_factor, hcQ_factor, hcQ_factor]
              exact (groupCohomology.mem_cocycles₂_iff c2).1 c2.2 g h j
      let qc : groupCohomology.cocycles₂ (A.quotientToInvariants N) := ⟨cQ, hcQ⟩
      let lift : (Rep.res (QuotientGroup.mk' N)
          (A.quotientToInvariants N)).ρ.IntertwiningMap A.ρ :=
        A.ρ.quotientToInvariants_lift N
      let φ : Rep.res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
        Rep.ofHom lift
      let ic : groupCohomology.cocycles₂ A :=
        groupCohomology.mapCocycles₂ (QuotientGroup.mk' N) φ qc
      have hic : ic = c2 := by
        apply Subtype.ext
        funext gh
        obtain ⟨g, h⟩ := gh
        change (cQ (QuotientGroup.mk' N g, QuotientGroup.mk' N h)).1 = c2 (g, h)
        exact hcQ_factor g h
      have hinf := groupCohomology.H2π_comp_map
        (f := QuotientGroup.mk' N) (φ := φ)
      have hinf_apply := congrArg (fun m => m.hom qc) hinf
      change groupCohomology.map (QuotientGroup.mk' N) φ 2
          (groupCohomology.H2π (A.quotientToInvariants N) qc) =
        groupCohomology.H2π A ic at hinf_apply
      have hc_c0 : groupCohomology.H2π A c = groupCohomology.H2π A c0 := by
        apply (groupCohomology.H2π_eq_iff c c0).2
        rw [groupCohomology.coboundaries₂]
        refine ⟨f, ?_⟩
        funext gh
        change (groupCohomology.d₁₂ A).hom f gh =
          c gh - (c gh - (groupCohomology.d₁₂ A).hom f gh)
        abel
      have hc0_c1 : groupCohomology.H2π A c0 = groupCohomology.H2π A c1 := by
        apply (groupCohomology.H2π_eq_iff c0 c1).2
        rw [groupCohomology.coboundaries₂]
        refine ⟨bR, ?_⟩
        funext gh
        change (groupCohomology.d₁₂ A).hom bR gh =
          c0 gh - (c0 gh - (groupCohomology.d₁₂ A).hom bR gh)
        abel
      have hc1_c2 : groupCohomology.H2π A c1 = groupCohomology.H2π A c2 := by
        apply (groupCohomology.H2π_eq_iff c1 c2).2
        rw [groupCohomology.coboundaries₂]
        refine ⟨bL, ?_⟩
        funext gh
        change (groupCohomology.d₁₂ A).hom bL gh =
          c1 gh - (c1 gh - (groupCohomology.d₁₂ A).hom bL gh)
        abel
      refine ⟨groupCohomology.H2π (A.quotientToInvariants N) qc, ?_⟩
      dsimp only [groupCohomology.infNatTrans]
      change groupCohomology.map (QuotientGroup.mk' N)
          (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) 2
          (groupCohomology.H2π (A.quotientToInvariants N) qc) =
        groupCohomology.H2π A c
      have hinf_apply' :
          groupCohomology.map (QuotientGroup.mk' N)
              (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) 2
              (groupCohomology.H2π (A.quotientToInvariants N) qc) =
            groupCohomology.H2π A ic := by
        simpa only [φ] using hinf_apply
      rw [hinf_apply', hic]
      exact (hc_c0.trans (hc0_c1.trans hc1_c2)).symm
  · rintro ⟨y, rfl⟩
    have hz := congrArg (fun f => f.hom y) (infRes_comp_eq_zeroAux A N)
    simpa using hz

/-- **Injectivity in degree-two inflation--restriction**: if `H¹(N, A)` vanishes, inflation from
the quotient representation is injective. -/
theorem infH2_mono_of_H1IsZero (A : Rep R G) (N : Subgroup G) [N.Normal]
    [Fintype G] (h1 : IsZero (groupCohomology (Rep.res N.subtype A) 1)) :
    Function.Injective ((groupCohomology.infNatTrans R N 2).app A) :=
  infH2_mono_of_H1IsZeroAux A N h1

/-- **The degree-two inflation--restriction composite is zero**: every inflated class restricts
trivially to the normal subgroup. -/
theorem infRes_comp_eq_zero (A : Rep R G) (N : Subgroup G) [N.Normal]
    [Fintype G] :
    (groupCohomology.infNatTrans R N 2).app A ≫
        (groupCohomology.resNatTrans R N.subtype 2).app A = 0 :=
  infRes_comp_eq_zeroAux A N

/-- **Exactness in degree-two inflation--restriction**: if `H¹(N, A)` vanishes, the kernel of
restriction to `N` is exactly the image of inflation from `G ⧸ N`.

Proved by the explicit Hochschild--Serre cocycle descent in
`infRes_exact_of_H1IsZeroAux`. -/
theorem infRes_exact_of_H1IsZero (A : Rep R G) (N : Subgroup G) [N.Normal]
    [Fintype G] (h1 : IsZero (groupCohomology (Rep.res N.subtype A) 1)) :
    Function.Exact ((groupCohomology.infNatTrans R N 2).app A)
      ((groupCohomology.resNatTrans R N.subtype 2).app A) :=
  infRes_exact_of_H1IsZeroAux A N h1

/-- **H¹-vanishing degree-two inflation--restriction**: inflation is injective and the
inflation--restriction pair is exact when the normal-subgroup first cohomology vanishes. -/
theorem H2InfResOfH1IsZero (A : Rep R G) (N : Subgroup G) [N.Normal]
    [Fintype G] (h1 : IsZero (groupCohomology (Rep.res N.subtype A) 1)) :
    Function.Injective ((groupCohomology.infNatTrans R N 2).app A) ∧
      Function.Exact ((groupCohomology.infNatTrans R N 2).app A)
        ((groupCohomology.resNatTrans R N.subtype 2).app A) := by
  refine ⟨infH2_mono_of_H1IsZero A N h1, ?_⟩
  have hexact := infRes_exact_of_H1IsZero A N h1
  have hzero := infRes_comp_eq_zero A N
  intro x
  constructor
  · exact (hexact x).mp
  · rintro ⟨y, rfl⟩
    have hz := congrArg (fun f => f.hom y) hzero
    simpa using hz

variable [finiteG : Fintype G]

/-- The finite set of left cosets of a subgroup of a finite group. -/
noncomputable local instance quotientFintype (H : Subgroup G) : Fintype (G ⧸ H) :=
  H.fintypeQuotientOfFiniteIndex

/-- The degree-one cochain homotopy comparing transfer after restriction with the index
multiple, obtained by summing over the chosen left transversal. -/
noncomputable def transferResHomotopy₁ (H : Subgroup G)
    (T : H.LeftTransversal) (c : groupCohomology.cocycles₂ A) : G → A :=
  fun g => ∑ q : G ⧸ H, transferResHomotopySummand A H T c g q

/-- Evaluation of the transfer--restriction degree-one homotopy. -/
@[simp]
theorem transferResHomotopy₁_apply (H : Subgroup G)
    (T : H.LeftTransversal) (c : groupCohomology.cocycles₂ A) (g : G) :
    transferResHomotopy₁ A H T c g =
      ∑ q : G ⧸ H, transferResHomotopySummand A H T c g q := rfl

/-- Degree-one cochain transfer over a general commutative coefficient ring. -/
noncomputable def transferCochain₁Aux (H : Subgroup G) (T : H.LeftTransversal) :
    ModuleCat.of R (H → A) ⟶ ModuleCat.of R (G → A) := by
  exact ModuleCat.ofHom
    { toFun := fun f g => ∑ q : G ⧸ H,
        A.ρ (transferRepresentative H T q) (f (transferFactor H T g q))
      map_add' := by
        intro f f'
        funext g
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro n f
        funext g
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        rw [Finset.smul_sum] }

/-- Evaluation formula for the general degree-one cochain transfer. -/
@[simp]
theorem transferCochain₁Aux_apply (H : Subgroup G) (T : H.LeftTransversal)
    (f : H → A) (g : G) :
    transferCochain₁Aux A H T f g = ∑ q : G ⧸ H,
      A.ρ (transferRepresentative H T q) (f (transferFactor H T g q)) := by
  rw [transferCochain₁Aux]
  rfl

/-- Degree-two cochain transfer over a general commutative coefficient ring. -/
noncomputable def transferCochain₂Aux (H : Subgroup G) (T : H.LeftTransversal) :
    ModuleCat.of R (H × H → A) ⟶ ModuleCat.of R (G × G → A) := by
  exact ModuleCat.ofHom
    { toFun := fun c gh => ∑ q : G ⧸ H,
        A.ρ (transferRepresentative H T q)
          (c (transferFactor H T gh.1 q,
            transferFactor H T gh.2 (gh.1⁻¹ • q)))
      map_add' := by
        intro c c'
        funext gh
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro n c
        funext gh
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        rw [Finset.smul_sum] }

/-- Evaluation formula for the general degree-two cochain transfer. -/
@[simp]
theorem transferCochain₂Aux_apply (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → A) (g h : G) :
    transferCochain₂Aux A H T c (g, h) = ∑ q : G ⧸ H,
      A.ρ (transferRepresentative H T q)
        (c (transferFactor H T g q, transferFactor H T h (g⁻¹ • q))) := by
  rw [transferCochain₂Aux]
  rfl

/-- Degree-two cochain transfer over `R` preserves the two-cocycle condition. -/
theorem transferCochain₂Aux_cocycle (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → A)
    (hc : c ∈ groupCohomology.cocycles₂ (Rep.res H.subtype A)) :
    transferCochain₂Aux A H T c ∈ groupCohomology.cocycles₂ A := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  rw [transferCochain₂Aux_apply A H T c (g * h) j,
    transferCochain₂Aux_apply A H T c g h,
    transferCochain₂Aux_apply A H T c h j,
    transferCochain₂Aux_apply A H T c g (h * j)]
  rw [← Finset.sum_add_distrib]
  calc
    ∑ q : G ⧸ H,
        (A.ρ (transferRepresentative H T q)
            (c (transferFactor H T (g * h) q,
              transferFactor H T j ((g * h)⁻¹ • q))) +
          A.ρ (transferRepresentative H T q)
            (c (transferFactor H T g q,
              transferFactor H T h (g⁻¹ • q)))) =
        ∑ q : G ⧸ H,
          (A.ρ g
              (A.ρ (transferRepresentative H T (g⁻¹ • q))
                (c (transferFactor H T h (g⁻¹ • q),
                  transferFactor H T j (h⁻¹ • (g⁻¹ • q))))) +
            A.ρ (transferRepresentative H T q)
              (c (transferFactor H T g q,
                transferFactor H T (h * j) (g⁻¹ • q)))) := by
      apply Finset.sum_congr rfl
      intro q _
      exact transferCocycle_summand A H T c hc g h j q
    _ = (∑ q : G ⧸ H,
          A.ρ g
            (A.ρ (transferRepresentative H T (g⁻¹ • q))
              (c (transferFactor H T h (g⁻¹ • q),
                transferFactor H T j (h⁻¹ • (g⁻¹ • q)))))) +
        ∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (c (transferFactor H T g q,
              transferFactor H T (h * j) (g⁻¹ • q))) :=
      Finset.sum_add_distrib
    _ = A.ρ g
          (∑ q : G ⧸ H,
            A.ρ (transferRepresentative H T q)
              (c (transferFactor H T h q,
                transferFactor H T j (h⁻¹ • q)))) +
        ∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (c (transferFactor H T g q,
              transferFactor H T (h * j) (g⁻¹ • q))) := by
      have hreindex :
          (∑ q : G ⧸ H,
            A.ρ g
              (A.ρ (transferRepresentative H T (g⁻¹ • q))
                (c (transferFactor H T h (g⁻¹ • q),
                  transferFactor H T j (h⁻¹ • (g⁻¹ • q)))))) =
            ∑ q : G ⧸ H,
              A.ρ g
                (A.ρ (transferRepresentative H T q)
                  (c (transferFactor H T h q,
                    transferFactor H T j (h⁻¹ • q)))) := by
        simpa using Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G))
          (fun q : G ⧸ H =>
            A.ρ g
              (A.ρ (transferRepresentative H T q)
                (c (transferFactor H T h q,
                  transferFactor H T j (h⁻¹ • q)))))
      rw [hreindex, map_sum]
    _ = A.ρ g
          (∑ q : G ⧸ H,
            A.ρ (transferRepresentative H T q)
              (c (transferFactor H T h q,
                transferFactor H T j (h⁻¹ • q)))) +
        ∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (c (transferFactor H T g q,
              transferFactor H T (h * j) (g⁻¹ • q))) := rfl

/-- General cochain transfer commutes with the differential from degree one to degree two. -/
theorem transferCochain₂Aux_d₁₂ (H : Subgroup G) (T : H.LeftTransversal)
    (f : H → A) :
    transferCochain₂Aux A H T ((groupCohomology.d₁₂ (Rep.res H.subtype A)).hom f) =
      (groupCohomology.d₁₂ A).hom (transferCochain₁Aux A H T f) := by
  funext gh
  obtain ⟨g, h⟩ := gh
  rw [transferCochain₂Aux_apply A H T _ g h,
    groupCohomology.d₁₂_hom_apply,
    transferCochain₁Aux_apply A H T f h,
    transferCochain₁Aux_apply A H T f (g * h),
    transferCochain₁Aux_apply A H T f g]
  calc
    ∑ q : G ⧸ H,
        A.ρ (transferRepresentative H T q)
          ((Rep.res H.subtype A).ρ (transferFactor H T g q)
              (f (transferFactor H T h (g⁻¹ • q))) -
            f (transferFactor H T g q * transferFactor H T h (g⁻¹ • q)) +
            f (transferFactor H T g q)) =
      ∑ q : G ⧸ H,
        (A.ρ g
              (A.ρ (transferRepresentative H T (g⁻¹ • q))
                (f (transferFactor H T h (g⁻¹ • q)))) -
            A.ρ (transferRepresentative H T q)
              (f (transferFactor H T (g * h) q)) +
            A.ρ (transferRepresentative H T q)
              (f (transferFactor H T g q))) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [map_add, map_sub,
          transferRepresentative_action_transferFactor A H T g q,
          transferFactor_mul H T g h q]
    _ = (∑ q : G ⧸ H,
          A.ρ g
            (A.ρ (transferRepresentative H T (g⁻¹ • q))
              (f (transferFactor H T h (g⁻¹ • q))))) -
        (∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (f (transferFactor H T (g * h) q))) +
        ∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (f (transferFactor H T g q)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = A.ρ g
          (∑ q : G ⧸ H,
            A.ρ (transferRepresentative H T q)
              (f (transferFactor H T h q))) -
        (∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (f (transferFactor H T (g * h) q))) +
        ∑ q : G ⧸ H,
          A.ρ (transferRepresentative H T q)
            (f (transferFactor H T g q)) := by
        have hreindex :
            (∑ q : G ⧸ H,
              A.ρ g
                (A.ρ (transferRepresentative H T (g⁻¹ • q))
                  (f (transferFactor H T h (g⁻¹ • q))))) =
              ∑ q : G ⧸ H,
                A.ρ g
                  (A.ρ (transferRepresentative H T q)
                    (f (transferFactor H T h q))) := by
          simpa using Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G))
            (fun q : G ⧸ H =>
              A.ρ g
                (A.ρ (transferRepresentative H T q)
                  (f (transferFactor H T h q))))
        rw [hreindex, map_sum]

/-- Degree-two cochain transfer over `R` maps coboundaries to coboundaries. -/
theorem transferCochain₂Aux_coboundary (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → A)
    (hc : c ∈ groupCohomology.coboundaries₂ (Rep.res H.subtype A)) :
    transferCochain₂Aux A H T c ∈ groupCohomology.coboundaries₂ A := by
  rw [groupCohomology.coboundaries₂] at hc ⊢
  obtain ⟨f, rfl⟩ := hc
  exact ⟨transferCochain₁Aux A H T f, (transferCochain₂Aux_d₁₂ A H T f).symm⟩

/-- The general transfer map restricted to the kernel model of degree-two cocycles. -/
noncomputable def transferCycles₂Aux (H : Subgroup G) (T : H.LeftTransversal) :
    (groupCohomology.shortComplexH2 (Rep.res H.subtype A)).moduleCatLeftHomologyData.K ⟶
      (groupCohomology.shortComplexH2 A).moduleCatLeftHomologyData.K :=
  ModuleCat.ofHom
    { toFun := fun c =>
        ⟨(transferCochain₂Aux A H T).hom c.1,
          transferCochain₂Aux_cocycle A H T c.1 c.2⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        exact (transferCochain₂Aux A H T).hom.map_add c.1 d.1
      map_smul' := by
        intro n c
        apply Subtype.ext
        exact (transferCochain₂Aux A H T).hom.map_smul n c.1 }

/-- The underlying cochain of the restricted transfer is the raw transferred cochain. -/
@[simp]
theorem transferCycles₂Aux_coe (H : Subgroup G) (T : H.LeftTransversal)
    (c : (groupCohomology.shortComplexH2
      (Rep.res H.subtype A)).moduleCatLeftHomologyData.K) :
    (transferCycles₂Aux A H T c).1 = (transferCochain₂Aux A H T).hom c.1 := rfl

/-- The map induced by general transfer on the explicit `Z²/B²` model of second cohomology. -/
noncomputable def transferH2ExplicitAux (H : Subgroup G) (T : H.LeftTransversal) :
    (groupCohomology.shortComplexH2 (Rep.res H.subtype A)).moduleCatLeftHomologyData.H ⟶
      (groupCohomology.shortComplexH2 A).moduleCatLeftHomologyData.H :=
  (groupCohomology.shortComplexH2 (Rep.res H.subtype A)).moduleCatLeftHomologyData.descH
    (transferCycles₂Aux A H T ≫
      (groupCohomology.shortComplexH2 A).moduleCatLeftHomologyData.π) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change (LinearMap.range
          (groupCohomology.shortComplexH2 A).moduleCatToCycles).mkQ
            (transferCycles₂Aux A H T
              ((groupCohomology.shortComplexH2
                (Rep.res H.subtype A)).moduleCatToCycles f)) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨transferCochain₁Aux A H T f, ?_⟩
        apply Subtype.ext
        exact (transferCochain₂Aux_d₁₂ A H T f).symm)

/-- General degree-two corestriction obtained by descending the default-transversal transfer. -/
noncomputable def coresH2Aux (H : Subgroup G) :
    groupCohomology (Rep.res H.subtype A) 2 ⟶ groupCohomology A 2 :=
  (groupCohomology.H2Iso (Rep.res H.subtype A)).hom ≫
    transferH2ExplicitAux A H default ≫ (groupCohomology.H2Iso A).inv

/-! ## Integral interface fixed by the reciprocity blueprint

The declarations below keep the names fixed by the reciprocity blueprint, but are stated over a
general commutative coefficient ring `R`; instantiating `R := ℤ` at `Type 0` recovers the
original integral statements. -/

section IntegralTransfer

variable (Aℤ : Rep R G)

/-- **Degree-two cochain transfer** for an integral representation and a chosen left transversal. -/
noncomputable def transferCochain₂ (H : Subgroup G) (T : H.LeftTransversal) :
    ModuleCat.of R (H × H → Aℤ) ⟶ ModuleCat.of R (G × G → Aℤ) := by
  exact ModuleCat.ofHom
    { toFun := fun c gh => ∑ q : G ⧸ H,
        Aℤ.ρ (transferRepresentative H T q)
          (c (transferFactor H T gh.1 q,
            transferFactor H T gh.2 (gh.1⁻¹ • q)))
      map_add' := by
        intro c c'
        funext gh
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro n c
        funext gh
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        rw [Finset.smul_sum] }

/-- **Cocycle preservation**: the transferred integral two-cochain is again a two-cocycle.

Proved by combining the cocycle identity for each `transferFactor` summand with reindexing of the
finite left-coset sum. -/
theorem transferCochain₂_cocycle (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → Aℤ)
    (hc : c ∈ groupCohomology.cocycles₂ (Rep.res H.subtype Aℤ)) :
    transferCochain₂ Aℤ H T c ∈ groupCohomology.cocycles₂ Aℤ := by
  have heq : transferCochain₂ Aℤ H T c = transferCochain₂Aux Aℤ H T c := by
    funext gh
    rfl
  rw [heq]
  exact transferCochain₂Aux_cocycle Aℤ H T c hc

/-- **Coboundary preservation**: the transferred integral two-coboundary is a two-coboundary.

Proved by transferring a degree-one cochain and using `transferCochain₂Aux_d₁₂`. -/
theorem transferCochain₂_coboundary (H : Subgroup G) (T : H.LeftTransversal)
    (c : H × H → Aℤ)
    (hc : c ∈ groupCohomology.coboundaries₂ (Rep.res H.subtype Aℤ)) :
    transferCochain₂ Aℤ H T c ∈ groupCohomology.coboundaries₂ Aℤ := by
  have heq : transferCochain₂ Aℤ H T c = transferCochain₂Aux Aℤ H T c := by
    funext gh
    rfl
  rw [heq]
  exact transferCochain₂Aux_coboundary Aℤ H T c hc

/-- **Representative calculation for `Cor ∘ Res`**: transferring the restriction of a
two-cocycle differs from the subgroup-index multiple by a two-coboundary.

Proved by summing `transferResHomotopySummand_identity` over the left cosets and reindexing the
translated sum. -/
theorem transfer_res_cochain_eq_index_smul (H : Subgroup G)
    (T : H.LeftTransversal) (c : groupCohomology.cocycles₂ Aℤ) :
    transferCochain₂ Aℤ H T (fun x : H × H ↦ c (x.1.1, x.2.1)) -
        H.index • (c : G × G → Aℤ) ∈ groupCohomology.coboundaries₂ Aℤ := by
  rw [groupCohomology.coboundaries₂]
  refine ⟨transferResHomotopy₁ Aℤ H T c, ?_⟩
  funext gh
  obtain ⟨g, h⟩ := gh
  rw [groupCohomology.d₁₂_hom_apply]
  symm
  change (∑ q : G ⧸ H,
      Aℤ.ρ (transferRepresentative H T q)
        (c ((transferFactor H T g q : G),
          (transferFactor H T h (g⁻¹ • q) : G)))) -
      H.index • c (g, h) =
    Aℤ.ρ g (transferResHomotopy₁ Aℤ H T c h) -
      transferResHomotopy₁ Aℤ H T c (g * h) + transferResHomotopy₁ Aℤ H T c g
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hreindex :
      (∑ q : G ⧸ H,
        Aℤ.ρ g (transferResHomotopySummand Aℤ H T c h (g⁻¹ • q))) =
        ∑ q : G ⧸ H, Aℤ.ρ g (transferResHomotopySummand Aℤ H T c h q) := by
    simpa using Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G))
      (fun q : G ⧸ H => Aℤ.ρ g (transferResHomotopySummand Aℤ H T c h q))
  calc
    (∑ q : G ⧸ H,
        Aℤ.ρ (transferRepresentative H T q)
          (c ((transferFactor H T g q : G),
            (transferFactor H T h (g⁻¹ • q) : G)))) -
        Fintype.card (G ⧸ H) • c (g, h) =
      ∑ q : G ⧸ H,
        (Aℤ.ρ (transferRepresentative H T q)
            (c ((transferFactor H T g q : G),
              (transferFactor H T h (g⁻¹ • q) : G))) - c (g, h)) := by
        rw [Finset.sum_sub_distrib]
        simp
    _ = ∑ q : G ⧸ H,
        (Aℤ.ρ g (transferResHomotopySummand Aℤ H T c h (g⁻¹ • q)) -
          transferResHomotopySummand Aℤ H T c (g * h) q +
          transferResHomotopySummand Aℤ H T c g q) := by
        apply Finset.sum_congr rfl
        intro q _
        exact transferResHomotopySummand_identity Aℤ H T c g h q
    _ = Aℤ.ρ g (transferResHomotopy₁ Aℤ H T c h) -
        transferResHomotopy₁ Aℤ H T c (g * h) + transferResHomotopy₁ Aℤ H T c g := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hreindex, ← map_sum]
      rfl

/-- **Degree-two corestriction** from `H` to `G`, descended from the default-transversal transfer.

The descent uses the explicit `Z²/B²` homology model: cocycle preservation defines the numerator
map and coboundary preservation makes it vanish on the denominator. -/
noncomputable def coresH2 (H : Subgroup G) :
    groupCohomology (Rep.res H.subtype Aℤ) 2 ⟶ groupCohomology Aℤ 2 :=
  coresH2Aux Aℤ H

/-- Applying corestriction to a class represented by a two-cocycle gives the class represented
by the transferred cocycle. -/
theorem H2π_coresH2_apply (H : Subgroup G)
    (c : groupCohomology.cocycles₂ (Rep.res H.subtype Aℤ)) :
    coresH2 Aℤ H (groupCohomology.H2π (Rep.res H.subtype Aℤ) c) =
      groupCohomology.H2π Aℤ
        ⟨transferCochain₂ Aℤ H default c,
          transferCochain₂_cocycle Aℤ H default c c.2⟩ := by
  have hsource := H2π_comp_H2Iso_hom_explicit (G := H) (Rep.res H.subtype Aℤ)
  have htarget := H2π_comp_H2Iso_hom_explicit Aℤ
  have hsource_apply := congrArg (fun f => f.hom c) hsource
  change (groupCohomology.H2Iso (Rep.res H.subtype Aℤ)).hom
      (groupCohomology.H2π (Rep.res H.subtype Aℤ) c) =
        (groupCohomology.shortComplexH2
          (Rep.res H.subtype Aℤ)).moduleCatLeftHomologyData.π c at hsource_apply
  change (groupCohomology.H2Iso Aℤ).inv
      (transferH2ExplicitAux Aℤ H default
        ((groupCohomology.H2Iso (Rep.res H.subtype Aℤ)).hom
          (groupCohomology.H2π (Rep.res H.subtype Aℤ) c))) = _
  rw [hsource_apply]
  have hdesc :
      (groupCohomology.shortComplexH2
          (Rep.res H.subtype Aℤ)).moduleCatLeftHomologyData.π ≫
          transferH2ExplicitAux Aℤ H default =
        transferCycles₂Aux Aℤ H default ≫
          (groupCohomology.shortComplexH2 Aℤ).moduleCatLeftHomologyData.π := by
    simp [transferH2ExplicitAux]
  have hdesc_apply := congrArg (fun f => f.hom c) hdesc
  change transferH2ExplicitAux Aℤ H default
      ((groupCohomology.shortComplexH2
        (Rep.res H.subtype Aℤ)).moduleCatLeftHomologyData.π c) =
    (groupCohomology.shortComplexH2 Aℤ).moduleCatLeftHomologyData.π
      (transferCycles₂Aux Aℤ H default c) at hdesc_apply
  rw [hdesc_apply]
  have hcoe :
      transferCycles₂Aux Aℤ H default c =
        ⟨transferCochain₂ Aℤ H default c,
          transferCochain₂_cocycle Aℤ H default c c.2⟩ := by
    apply Subtype.ext
    rfl
  change (groupCohomology.H2Iso Aℤ).inv
      ((groupCohomology.shortComplexH2 Aℤ).moduleCatLeftHomologyData.π
        (transferCycles₂Aux Aℤ H default c)) = _
  rw [hcoe]
  have htarget_apply := congrArg
    (fun f => f.hom
      (⟨transferCochain₂ Aℤ H default c,
        transferCochain₂_cocycle Aℤ H default c c.2⟩ :
          groupCohomology.cocycles₂ Aℤ)) htarget
  change (groupCohomology.H2Iso Aℤ).hom
      (groupCohomology.H2π Aℤ
        (⟨transferCochain₂ Aℤ H default c,
          transferCochain₂_cocycle Aℤ H default c c.2⟩ :
            groupCohomology.cocycles₂ Aℤ)) =
    (groupCohomology.shortComplexH2 Aℤ).moduleCatLeftHomologyData.π
      (⟨transferCochain₂ Aℤ H default c,
        transferCochain₂_cocycle Aℤ H default c c.2⟩ :
          groupCohomology.cocycles₂ Aℤ) at htarget_apply
  change (groupCohomology.H2Iso Aℤ).inv
      ((groupCohomology.shortComplexH2 Aℤ).moduleCatLeftHomologyData.π
        ⟨transferCochain₂ Aℤ H default c,
          transferCochain₂_cocycle Aℤ H default c c.2⟩) = _
  calc
    _ = (groupCohomology.H2Iso Aℤ).inv
        ((groupCohomology.H2Iso Aℤ).hom
          (groupCohomology.H2π Aℤ
            ⟨transferCochain₂ Aℤ H default c,
              transferCochain₂_cocycle Aℤ H default c c.2⟩)) :=
      congrArg (fun y => (groupCohomology.H2Iso Aℤ).inv y) htarget_apply.symm
    _ = _ := by simp

/-- **`Cor ∘ Res` is the index multiple** on ordinary second group cohomology. -/
theorem res_comp_coresH2_eq_index (H : Subgroup G) :
    (groupCohomology.resNatTrans R H.subtype 2).app Aℤ ≫ coresH2 Aℤ H =
      H.index • 𝟙 (groupCohomology Aℤ 2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine groupCohomology.H2_induction_on x ?_
  intro c
  let rc : groupCohomology.cocycles₂ (Rep.res H.subtype Aℤ) :=
    groupCohomology.mapCocycles₂ H.subtype (𝟙 _) c
  have hres := groupCohomology.H2π_comp_map
    (f := H.subtype) (φ := 𝟙 (Rep.res H.subtype Aℤ))
  have hres_apply := congrArg (fun f => f.hom c) hres
  change groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype Aℤ)) 2
      (groupCohomology.H2π Aℤ c) =
    groupCohomology.H2π (Rep.res H.subtype Aℤ) rc at hres_apply
  change coresH2 Aℤ H
      ((groupCohomology.resNatTrans R H.subtype 2).app Aℤ
        (groupCohomology.H2π Aℤ c)) =
    H.index • groupCohomology.H2π Aℤ c
  change coresH2 Aℤ H
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype Aℤ)) 2
        (groupCohomology.H2π Aℤ c)) = _
  rw [hres_apply, H2π_coresH2_apply]
  rw [← map_nsmul]
  apply (groupCohomology.H2π_eq_iff _ _).2
  have hrc : (rc : H × H → Aℤ) = fun y : H × H => c (y.1.1, y.2.1) := by
    funext y
    rfl
  change transferCochain₂ Aℤ H default rc - H.index • (c : G × G → Aℤ) ∈
    groupCohomology.coboundaries₂ Aℤ
  rw [hrc]
  exact transfer_res_cochain_eq_index_smul Aℤ H default c

end IntegralTransfer

/-! ## Positive-degree Tate interfaces -/

section TateTransfer

/-- **Tate `H²` restriction** obtained by transporting ordinary restriction across the
positive-degree Tate comparison isomorphisms. -/
noncomputable def tateResH2 (A : Rep R G) (H : Subgroup G) [Fintype H] :
    tateCohomology A 2 ⟶ tateCohomology (Rep.res H.subtype A) 2 :=
  ((TateCohomology.isoGroupCohomology 2).app A).hom ≫
    (groupCohomology.resNatTrans R H.subtype 2).app A ≫
    ((TateCohomology.isoGroupCohomology 2).app (Rep.res H.subtype A)).inv

/-- **Tate `H²` inflation** obtained by transporting ordinary inflation across the
positive-degree Tate comparison isomorphisms. -/
noncomputable def tateInfH2 (A : Rep R G) (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] :
    tateCohomology (A.quotientToInvariants N) 2 ⟶ tateCohomology A 2 :=
  ((TateCohomology.isoGroupCohomology 2).app (A.quotientToInvariants N)).hom ≫
    (groupCohomology.infNatTrans R N 2).app A ≫
    ((TateCohomology.isoGroupCohomology 2).app A).inv

/-- **Tate `H²` corestriction** obtained by transporting ordinary corestriction across the
positive-degree Tate comparison isomorphisms. -/
noncomputable def tateCoresH2 (A : Rep R G) (H : Subgroup G) [Fintype H] :
    tateCohomology (Rep.res H.subtype A) 2 ⟶ tateCohomology A 2 :=
  ((TateCohomology.isoGroupCohomology 2).app (Rep.res H.subtype A)).hom ≫
    coresH2 A H ≫
    ((TateCohomology.isoGroupCohomology 2).app A).inv

/-- **`Cor ∘ Res` is the index multiple on Tate `H²`**.

Proved by conjugating `res_comp_coresH2_eq_index` with the positive-degree Tate comparison
isomorphisms. -/
theorem tate_res_comp_coresH2_eq_index (A : Rep R G) (H : Subgroup G)
    [Fintype H] :
    tateResH2 A H ≫ tateCoresH2 A H = H.index • 𝟙 (tateCohomology A 2) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : groupCohomology (Rep.res H.subtype A) 2 :=
    (groupCohomology.resNatTrans R H.subtype 2).app A
      (((TateCohomology.isoGroupCohomology 2).app A).hom x)
  change ((TateCohomology.isoGroupCohomology 2).app A).inv
      (coresH2 A H
        (((TateCohomology.isoGroupCohomology 2).app
          (Rep.res H.subtype A)).hom
            (((TateCohomology.isoGroupCohomology 2).app
              (Rep.res H.subtype A)).inv y))) =
    H.index • x
  have hcancel := ((TateCohomology.isoGroupCohomology 2).app
    (Rep.res H.subtype A)).inv_hom_id_apply y
  rw [hcancel]
  have hordinary := congrArg
    (fun f => f.hom (((TateCohomology.isoGroupCohomology 2).app A).hom x))
      (res_comp_coresH2_eq_index A H)
  change coresH2 A H
      ((groupCohomology.resNatTrans R H.subtype 2).app A
        (((TateCohomology.isoGroupCohomology 2).app A).hom x)) =
    H.index • ((TateCohomology.isoGroupCohomology 2).app A).hom x at hordinary
  rw [hordinary, map_nsmul]
  simp

end TateTransfer

end LocalFieldBasics
