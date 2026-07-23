import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 可換環論の補助補題

局所体に依存しない可換環論の補助結果をまとめる。

## 主結果

* `AdicCompletion.IsAdicComplete.of_linearEquiv`: adic 完備性の線形同型による移送。
* `AdicCompletion.isAdicComplete_of_finite`: adic 完備 Noether 環上の有限生成加群の完備性。
* `HenselianRing.exists_isIdempotentElem_lift`: Henselian ideal を法とする冪等元の持ち上げ。
* `IsArtinianRing.isLocalRing_of_isIdempotentElem`: 自明な冪等元しか持たない Artinian 環の局所性。
-/

open Polynomial

noncomputable section

namespace AdicCompletion

universe u v w

/-- Adic completeness is preserved by a linear equivalence. This is the module analogue of
`IsAdicComplete.congr_ringEquiv`; it is useful when changing only the universe of a module. -/
theorem IsAdicComplete.of_linearEquiv {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (I : Ideal R)
    (e : M ≃ₗ[R] N) [IsAdicComplete I M] : IsAdicComplete I N := by
  have hsmod (n : ℕ) (x y : M) :
      x ≡ y [SMOD (I ^ n • (⊤ : Submodule R M))] ↔
        e x ≡ e y [SMOD (I ^ n • (⊤ : Submodule R N))] := by
    rw [SModEq.sub_mem, SModEq.sub_mem]
    have hmap : e (x - y) = e x - e y := e.map_sub x y
    rw [← hmap]
    rw [← show (I ^ n • (⊤ : Submodule R M)).map e.toLinearMap =
      I ^ n • (⊤ : Submodule R N) by rw [Submodule.map_smul'', Submodule.map_top]; simp]
    constructor
    · intro h
      exact ⟨x - y, h, rfl⟩
    · rintro ⟨z, hz, hze⟩
      exact e.injective hze ▸ hz
  rw [isAdicComplete_iff]
  constructor
  · rw [isHausdorff_iff]
    intro y hy
    have h : e.symm y = 0 := by
      apply IsHausdorff.haus (I := I) (M := M) inferInstance (e.symm y)
      intro n
      rw [hsmod n]
      simpa using hy n
    exact e.symm.injective (by simpa using h)
  · rw [isPrecomplete_iff]
    intro f hf
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := M) inferInstance
      (f := fun n => e.symm (f n)) (fun hmn => by
        rw [hsmod]
        simpa using hf hmn)
    exact ⟨e L, fun n => by simpa using (hsmod n _ _).mp (hL n)⟩

private theorem isAdicComplete_of_finite_same_universe (R M : Type u) [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  set e := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M with he
  have hfac : (AdicCompletion.of I M) = fun x => e ((1 : AdicCompletion I R) ⊗ₜ[R] x) := by
    funext x
    have := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of I M x
    rw [← he] at this
    exact ((LinearEquiv.symm_apply_eq e).mp this)
  have hone : (AdicCompletion.ofLinearEquiv I R) 1 = 1 := by
    simp only [AdicCompletion.ofLinearEquiv_apply]; ext n; simp [AdicCompletion.of_apply]
  have hgb : Function.Bijective (fun x : M => (1 : AdicCompletion I R) ⊗ₜ[R] x) := by
    have hcompose : (fun x : M => (1 : AdicCompletion I R) ⊗ₜ[R] x)
        = (TensorProduct.congr (AdicCompletion.ofLinearEquiv I R) (LinearEquiv.refl R M)) ∘
            (TensorProduct.lid R M).symm := by
      funext x
      simp only [Function.comp_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, hone]
    rw [hcompose]
    exact (TensorProduct.congr (AdicCompletion.ofLinearEquiv I R)
      (LinearEquiv.refl R M)).bijective.comp (TensorProduct.lid R M).symm.bijective
  rw [hfac]
  exact e.bijective.comp hgb

/-- **mathlib upstream 候補**。`I`-進完備なネーター環 `R` 上の有限生成加群 `M` は `I`-進完備。
mathlib の mono-universe 版 `ofTensorProductEquivOfFiniteNoetherian` を `ULift` 上で適用し、
環同型・線形同型で戻す。mathlib 上流の mono 版一般化 PR 候補。 -/
theorem isAdicComplete_of_finite (R : Type u) (M : Type v) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete I M := by
  let R' := ULift.{v} R
  let M' := ULift.{u} M
  letI : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R ULift.ringEquiv.symm
  letI : Module.Finite R' M' := Module.Finite.of_restrictScalars_finite R R' M'
  let I' : Ideal R' := I.map (algebraMap R R')
  letI : IsAdicComplete I' R' :=
    (IsAdicComplete.congr_ringEquiv I ULift.ringEquiv.symm).mpr inferInstance
  have h' : IsAdicComplete I' M' := isAdicComplete_of_finite_same_universe R' M' I'
  have hI : IsAdicComplete I M' :=
    (IsAdicComplete.map_algebraMap_iff (R := R) (S := R') (M := M') (I := I)).mp h'
  letI : IsAdicComplete I M' := hI
  exact IsAdicComplete.of_linearEquiv I (ULift.moduleEquiv : M' ≃ₗ[R] M)

end AdicCompletion

namespace HenselianRing

/-- **mathlib upstream 候補**。`HenselianRing R J` のとき、`J` を法とする冪等元
（`a₀² − a₀ ∈ J`）は真の冪等元 `a`（`a − a₀ ∈ J`）に持ち上がる。 -/
theorem exists_isIdempotentElem_lift {R : Type*} [CommRing R] (J : Ideal R) [hHR : HenselianRing R J]
    (a₀ : R) (h₁ : a₀ ^ 2 - a₀ ∈ J) :
    ∃ a : R, IsIdempotentElem a ∧ a - a₀ ∈ J := by
  set f : R[X] := X ^ 2 - X with hf
  have hmon : f.Monic := by
    have : f = X ^ 2 - C 1 * X := by simp [hf]
    rw [this]; monicity!
  have heval : f.eval a₀ ∈ J := by simpa [hf, sub_eq_iff_eq_add] using h₁
  have hev : f.derivative.eval a₀ = 2 * a₀ - 1 := by
    simp only [hf, derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul,
      eval_C, eval_X, eval_one, eval_pow]; ring
  have hderiv : IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀)) := by
    rw [hev]
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk J (2 * a₀ - 1), ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hcalc : (2 * a₀ - 1) * (2 * a₀ - 1) - 1 = 4 * (a₀ ^ 2 - a₀) := by ring
    rw [hcalc]; exact J.mul_mem_left 4 h₁
  obtain ⟨a, hroot, hsub⟩ := hHR.is_henselian f hmon a₀ heval hderiv
  refine ⟨a, ?_, hsub⟩
  have hz : a ^ 2 - a = 0 := by
    have := hroot; simp only [IsRoot, hf, eval_sub, eval_pow, eval_X] at this
    linear_combination this
  unfold IsIdempotentElem; linear_combination hz

end HenselianRing

namespace IsArtinianRing

/-- **mathlib upstream 候補**。非自明可換 Artinian 環が自明な冪等元（`0`/`1`）しか持たなければ局所環。 -/
theorem isLocalRing_of_isIdempotentElem {A : Type*} [CommRing A] [IsArtinianRing A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing A := by
  obtain ⟨p, hp⟩ := Ideal.exists_maximal A
  haveI := hp.isPrime
  refine IsLocalRing.of_unique_max_ideal ⟨p, hp, ?_⟩
  intro Q hQ
  by_contra hne
  obtain ⟨r, hrp, hridem, hall⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne p
  rcases h r hridem with h0 | h1
  · exact hrp (h0 ▸ p.zero_mem)
  · exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q (h1 ▸ hall Q hQ.isPrime hne) isUnit_one)

end IsArtinianRing
