import Otriangle.LFB.Tate.ClassModule

/-!
# Restricted orders of a maximal-order Tate two-class

For a finite group, corestriction after restriction is multiplication by the subgroup index.
Consequently, a degree-two Tate class whose ambient additive order is the group cardinality has
maximal order after restriction to every subgroup.  The lower divisibility bound comes from
corestriction, while annihilation by the subgroup cardinality supplies the upper divisibility
bound without any finiteness or cohomology-cardinality hypothesis.

## Main results

- `addOrderOf_eq_of_map_eq_map_of_injective`: transfer an exact additive order across a common
  image, using injectivity and a cardinality upper bound.
- `tateH2_bot_eq_zero`: degree-two Tate cohomology restricted to the trivial subgroup vanishes.
- `tateH2_card_smul_eq_zero`: the group cardinality annihilates every degree-two Tate class.
- `addOrderOf_eq_of_map_eq_map_of_injective_of_nsmul_eq_zero`: transfer an exact additive order
  across a common image, using an explicit annihilation bound instead of source finiteness.
- `tateRestrictionOrder_of_order_eq_card`: ambient maximal order implies maximal order after
  every subgroup restriction without finiteness assumptions on cohomology.
- `restrictionOrder_of_order_eq_card`: compatibility wrapper retaining the former finiteness and
  cardinality-bound arguments.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

/-- Two elements mapping to the same target have the same prescribed exact order when the map on
the known-order side is injective and the other source has cardinality at most that order.

Proved by combining:
- `addOrderOf_injective`, which preserves the known order under the injective map;
- `addOrderOf_map_dvd`, which gives the lower divisibility bound on the other source element;
- `addOrderOf_le_card`, which gives the matching upper bound. -/
theorem addOrderOf_eq_of_map_eq_map_of_injective
    {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Finite A]
    (f : A →+ C) (g : B →+ C) (a : A) (b : B)
    (hg : Function.Injective g) (hfg : f a = g b)
    (n : ℕ) (hord : addOrderOf b = n)
    (hcard : Nat.card A ≤ n) :
    addOrderOf a = n := by
  have himage : addOrderOf (f a) = n := by
    rw [hfg, addOrderOf_injective g hg b, hord]
  have hlower_dvd : n ∣ addOrderOf a := by
    have hmap := addOrderOf_map_dvd f a
    rw [himage] at hmap
    exact hmap
  have hupper : addOrderOf a ≤ n := addOrderOf_le_card.trans hcard
  exact Nat.le_antisymm hupper
    (Nat.le_of_dvd (addOrderOf_pos a) hlower_dvd)

universe u

section GenericCoefficients

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Degree-two Tate cohomology restricted to the trivial subgroup is zero. -/
theorem tateH2_bot_eq_zero
    (A : Rep R G)
    (x : ↑(tateCohomology (Rep.res (⊥ : Subgroup G).subtype A) 2)) : x = 0 := by
  let B := Rep.res (⊥ : Subgroup G).subtype A
  let e := (TateCohomology.isoGroupCohomology 2).app B
  have heinj : Function.Injective e.hom :=
    (ModuleCat.mono_iff_injective e.hom).1 inferInstance
  apply heinj
  rw [map_zero]
  induction e.hom x using groupCohomology.H2_induction_on with
  | _ c =>
      apply (groupCohomology.H2π_eq_zero_iff c).2
      rw [groupCohomology.coboundaries₂]
      refine ⟨fun _ => c (1, 1), ?_⟩
      funext st
      obtain ⟨s, t⟩ := st
      have hs : s = 1 := Subsingleton.elim _ _
      have ht : t = 1 := Subsingleton.elim _ _
      subst s
      subst t
      simp [groupCohomology.d₁₂_hom_apply, B]

/-- The cardinality of a finite group annihilates every degree-two Tate cohomology class. -/
theorem tateH2_card_smul_eq_zero
    (A : Rep R G) (x : ↑(tateCohomology A 2)) : Fintype.card G • x = 0 := by
  have hcomp := congrArg (fun f => f.hom x)
    (tate_res_comp_coresH2_eq_index A (⊥ : Subgroup G))
  change (tateCoresH2 A (⊥ : Subgroup G)).hom
      ((tateResH2 A (⊥ : Subgroup G)).hom x) =
    (⊥ : Subgroup G).index • x at hcomp
  have hres : (tateResH2 A (⊥ : Subgroup G)).hom x = 0 := tateH2_bot_eq_zero A _
  rw [hres, map_zero, Subgroup.index_bot] at hcomp
  simpa only [Nat.card_eq_fintype_card] using hcomp.symm

/-- Transfer an exact additive order across a common image when an explicit scalar annihilates
the class on the other source. -/
theorem addOrderOf_eq_of_map_eq_map_of_injective_of_nsmul_eq_zero
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ C) (g : B →+ C) (a : A) (b : B)
    (hg : Function.Injective g) (hfg : f a = g b)
    (n : ℕ) (hord : addOrderOf b = n) (hzero : n • a = 0) :
    addOrderOf a = n := by
  have himage : addOrderOf (f a) = n := by
    rw [hfg, addOrderOf_injective g hg b, hord]
  have hlower : n ∣ addOrderOf a := by
    have hmap := addOrderOf_map_dvd f a
    rw [himage] at hmap
    exact hmap
  have hupper : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hzero
  exact Nat.dvd_antisymm hupper hlower

end GenericCoefficients

section IntegralRestrictedOrder

/-!
The theorems below stay over `ℤ` at `Type 0`: they are stated against `tateRes2` from
`Otriangle.LFB.Tate.ClassModule`, whose interface is still fixed at integral coefficients.
They reuse the universe-polymorphic lemmas above at `R := ℤ`, `u := 0`.
-/

variable {G : Type} [Group G] [Fintype G]

/-- If a Tate two-class has additive order `|G|`, then every subgroup restriction has additive
order `|H|`.

Corestriction supplies the lower divisibility bound, while annihilation of restricted degree-two
Tate cohomology by `|H|` supplies the upper divisibility bound. -/
theorem tateRestrictionOrder_of_order_eq_card
    (A : Rep ℤ G)
    (u : ↥(tateCohomology A 2))
    (hord : addOrderOf u = Fintype.card G) :
    ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H := by
  intro H instH
  have hindex_ne : H.index ≠ 0 := by
    intro hzero
    apply Fintype.card_ne_zero (α := G)
    calc
      Fintype.card G = Nat.card G := Nat.card_eq_fintype_card.symm
      _ = H.index * Nat.card H := (Subgroup.index_mul_card H).symm
      _ = 0 := by rw [hzero, zero_mul]
  have hindex_dvd : H.index ∣ addOrderOf u := by
    rw [hord]
    refine ⟨Fintype.card H, ?_⟩
    simpa [Nat.card_eq_fintype_card] using (Subgroup.index_mul_card H).symm
  have hsmul : addOrderOf (H.index • u) = Fintype.card H := by
    rw [addOrderOf_nsmul_of_dvd hindex_ne hindex_dvd, hord]
    rw [show Fintype.card G = H.index * Fintype.card H by
      simpa [Nat.card_eq_fintype_card] using (Subgroup.index_mul_card H).symm]
    exact Nat.mul_div_cancel_left (Fintype.card H) (Nat.pos_of_ne_zero hindex_ne)
  have hcomp :
      (tateCoresH2 A H).hom (tateRes2 A H u) = H.index • u := by
    have happ := congrArg (fun f => f.hom u) (tate_res_comp_coresH2_eq_index A H)
    exact happ
  have hlower_dvd : Fintype.card H ∣ addOrderOf (tateRes2 A H u) := by
    have hmap := addOrderOf_map_dvd
      (tateCoresH2 A H).hom.toAddMonoidHom (tateRes2 A H u)
    change addOrderOf ((tateCoresH2 A H).hom (tateRes2 A H u)) ∣
      addOrderOf (tateRes2 A H u) at hmap
    rw [hcomp, hsmul] at hmap
    exact hmap
  have hupper : addOrderOf (tateRes2 A H u) ∣ Fintype.card H :=
    addOrderOf_dvd_of_nsmul_eq_zero
      (tateH2_card_smul_eq_zero (Rep.res H.subtype A) (tateRes2 A H u))
  exact Nat.dvd_antisymm hupper hlower_dvd

/-- If a Tate two-class has additive order `|G|`, then every subgroup restriction has additive
order `|H|`.  This compatibility wrapper retains the former finiteness and cardinality-bound
arguments while delegating to `tateRestrictionOrder_of_order_eq_card`. -/
theorem restrictionOrder_of_order_eq_card
    (A : Rep ℤ G)
    (u : ↥(tateCohomology A 2))
    (hfinite : ∀ (H : Subgroup G) [Fintype H],
      Finite ↥(tateCohomology (Rep.res H.subtype A) 2))
    (hcard : ∀ (H : Subgroup G) [Fintype H],
      Nat.card ↥(tateCohomology (Rep.res H.subtype A) 2) ≤ Fintype.card H)
    (hord : addOrderOf u = Fintype.card G) :
    ∀ (H : Subgroup G) [Fintype H],
      addOrderOf (tateRes2 A H u) = Fintype.card H := by
  exact tateRestrictionOrder_of_order_eq_card A u hord

end IntegralRestrictedOrder

end LocalFieldBasics
