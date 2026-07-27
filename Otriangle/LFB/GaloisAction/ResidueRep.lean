import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# 剰余体の Galois 表現

有限体の Galois 拡大 `F'/F` に対し、乗法群 `F'ˣ` と加法群 `F'⁺` の
`Gal(F'/F)`-表現を定義する。加法表現については、正規基底により left regular 表現との
Rep 同型を構成する。これらの表現の Tate コホモロジー消滅計算は
`ResidueCohomology.lean` で行う。

## universe に関する注記

CP5-3 の巡回周期性 API は `variable {k G : Type u'}`（係数環と群が同一 universe）で書かれており、
乗法（係数 `ℤ : Type 0`）は群 `Gal(F'/F)` も `Type 0` を要する。したがって本ファイルは
`F F' : Type`（universe 0）で述べる。有限体・局所体の剰余体は具体型（`Type 0`）ゆえ CP5-4c での
適用に支障はない。
-/

open CategoryTheory Rep Additive

namespace LocalFieldBasics.ResidueCohomology

universe u

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [Finite F']

/-- 剰余体の乗法群を `Gal(F'/F)`-表現として（`Additive F'ˣ`・H90 の器）。 -/
noncomputable abbrev residueUnitsRep : Rep ℤ (F' ≃ₐ[F] F') := Rep.ofAlgebraAutOnUnits F F'

/-- 剰余体の加法群を `Gal(F'/F)`-表現として（`F` 上・`σ • a = σ a`）。 -/
noncomputable abbrev residueAddRep : Rep F (F' ≃ₐ[F] F') := Rep.ofDistribMulAction F (F' ≃ₐ[F] F') F'

/-- 正規基底を `↑residueAddRep`（＝`F'`・module 同一）の基底として。 -/
noncomputable def residueAddBasis :
    Module.Basis (F' ≃ₐ[F] F') F (residueAddRep (F := F) (F' := F')) :=
  IsGalois.normalBasis F F'

/-- **正規基底による Rep 同変同型** `leftRegular ≅ residueAddRep`（`σ(θ) ↦ single σ 1` の逆）。
中核 glue：`σ • σ'(θ) = (σσ')(θ)` と正則表現の左移動が一致。 -/
noncomputable def residueAddRepEquiv :
    Representation.Equiv (Representation.leftRegular F (F' ≃ₐ[F] F'))
      (residueAddRep (F := F) (F' := F')).ρ :=
  Representation.Equiv.mk
    ((MonoidAlgebra.basis (F' ≃ₐ[F] F') F).equiv (residueAddBasis (F := F) (F' := F'))
      (Equiv.refl _)) <| by
    intro τ
    refine (MonoidAlgebra.basis (F' ≃ₐ[F] F') F).ext fun σ => ?_
    have hstep : (Representation.leftRegular F (F' ≃ₐ[F] F')) τ
        (MonoidAlgebra.basis (F' ≃ₐ[F] F') F σ)
        = MonoidAlgebra.basis (F' ≃ₐ[F] F') F (τ • σ) := by
      rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single, MonoidAlgebra.basis_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hstep]
    simp only [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, residueAddBasis]
    show (IsGalois.normalBasis F F') (τ • σ)
      = (residueAddRep (F := F) (F' := F')).ρ τ ((IsGalois.normalBasis F F') σ)
    rw [IsGalois.normalBasis_apply (K := F) (L := F') (τ • σ),
      IsGalois.normalBasis_apply (K := F) (L := F') σ]
    show ((τ • σ : F' ≃ₐ[F] F')) ((IsGalois.normalBasis F F') 1)
      = τ (σ ((IsGalois.normalBasis F F') 1))
    rfl

/-- Rep 同型 `leftRegular ≅ residueAddRep`。 -/
noncomputable def residueAddRepIso :
    Rep.leftRegular F (F' ≃ₐ[F] F') ≅ residueAddRep (F := F) (F' := F') :=
  Rep.mkIso (residueAddRepEquiv (F := F) (F' := F'))

end LocalFieldBasics.ResidueCohomology
