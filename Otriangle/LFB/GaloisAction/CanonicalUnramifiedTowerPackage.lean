import Otriangle.LFB.GaloisAction.InvGeneral
import Otriangle.LFB.GaloisAction.ResidueComponent

/-!
# Relative structures in the canonical unramified tower

This module packages the unramified and p-adic scalar-tower structures carried by literal
inclusions between canonical unramified layers of divisor degrees.

## Main results

* `LocalFieldBasics.canonicalLayerRelativeUnramified`: a canonical layer is unramified over every
  divisor layer.
* `LocalFieldBasics.canonicalLayerRelativePadicScalarTower`: the p-adic algebra structures on two
  such layers form a scalar tower.
-/

open ValuativeRel

noncomputable section

namespace LocalFieldBasics

universe u

/-- A canonical unramified layer is unramified over every divisor layer in the literal tower. -/
theorem canonicalLayerRelativeUnramified
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
    let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
    letI : Algebra Um Un := canonicalLayerAlgebra (k := k) h
    letI : IsScalarTower k Um Un :=
      IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
    letI : FiniteDimensional Um Un :=
      canonicalLayerRelativeFiniteDimensional (k := k) h
    letI : IsGalois Um Un := IsGalois.tower_top_of_isGalois k Um Un
    letI : ValuativeExtension Um Un :=
      finiteLocalTowerValuativeExtension (k := k) (L := Um) (M := Un)
    IsUnramifiedLocalExt Um Un := by
  dsimp only
  let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
  let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
  letI : Algebra Um Un := canonicalLayerAlgebra (k := k) h
  letI : IsScalarTower k Um Un :=
    IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
  letI : FiniteDimensional Um Un :=
    canonicalLayerRelativeFiniteDimensional (k := k) h
  letI : IsGalois Um Un := IsGalois.tower_top_of_isGalois k Um Un
  letI : ValuativeExtension Um Un :=
    finiteLocalTowerValuativeExtension (k := k) (L := Um) (M := Un)
  letI : (valuation Um).HasExtension (valuation Un) := hasExt
  letI : Algebra 𝒪[Um] 𝒪[Un] := Valuation.HasExtension.instAlgebraInteger
  letI : IsLocalHom (algebraMap Um Un) :=
    { map_nonunit := fun r hr => by
        rw [isUnit_iff_ne_zero]
        intro hrzero
        apply hr.ne_zero
        simp [hrzero] }
  letI : IsLocalHom (algebraMap 𝒪[Um] 𝒪[Un]) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
  letI : IsScalarTower 𝓀[k] 𝓀[Um] 𝓀[Un] :=
    finiteLocalTowerResidueScalarTower (k := k) (L := Um) (M := Un)
  change Module.finrank 𝓀[Um] 𝓀[Un] = Module.finrank Um Un
  apply Nat.eq_of_mul_eq_mul_left
    (Module.finrank_pos (R := 𝓀[k]) (M := 𝓀[Um]))
  calc
    Module.finrank 𝓀[k] 𝓀[Um] * Module.finrank 𝓀[Um] 𝓀[Un] =
        Module.finrank 𝓀[k] 𝓀[Un] :=
      Module.finrank_mul_finrank 𝓀[k] 𝓀[Um] 𝓀[Un]
    _ = Module.finrank k Un :=
      (canonicalUnramifiedLayer_package (k := k) n).unramified
    _ = Module.finrank k Um * Module.finrank Um Un :=
      (Module.finrank_mul_finrank k Um Un).symm
    _ = Module.finrank 𝓀[k] 𝓀[Um] * Module.finrank Um Un := by
      rw [(canonicalUnramifiedLayer_package (k := k) m).unramified]

/-- The p-adic algebra structures on canonical layers form a scalar tower along literal
divisibility inclusions. -/
theorem canonicalLayerRelativePadicScalarTower
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k]
    {m n : CanonicalUnramifiedDegree} (h : m ≤ n) :
    let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
    let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
    let Pm := canonicalUnramifiedLayerPadicPackage p (k := k) m
    let Pn := canonicalUnramifiedLayerPadicPackage p (k := k) n
    letI : Algebra ℚ_[p] Um := Pm.algebraQp
    letI : Algebra ℚ_[p] Un := Pn.algebraQp
    letI : IsScalarTower ℚ_[p] k Um := Pm.scalarTowerQp
    letI : IsScalarTower ℚ_[p] k Un := Pn.scalarTowerQp
    letI : Algebra Um Un := canonicalLayerAlgebra (k := k) h
    letI : IsScalarTower k Um Un :=
      IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
    IsScalarTower ℚ_[p] Um Un := by
  dsimp only
  let Pm := canonicalUnramifiedLayerPadicPackage p (k := k) m
  let Pn := canonicalUnramifiedLayerPadicPackage p (k := k) n
  let Um := ↥(canonicalUnramifiedLayer (k := k) m.val)
  let Un := ↥(canonicalUnramifiedLayer (k := k) n.val)
  letI : Algebra ℚ_[p] Um := Pm.algebraQp
  letI : Algebra ℚ_[p] Un := Pn.algebraQp
  letI : IsScalarTower ℚ_[p] k Um := Pm.scalarTowerQp
  letI : IsScalarTower ℚ_[p] k Un := Pn.scalarTowerQp
  letI : Algebra Um Un := canonicalLayerAlgebra (k := k) h
  letI : IsScalarTower k Um Un :=
    IsScalarTower.of_algebraMap_eq fun x => congrFun rfl x
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply ℚ_[p] k Un,
    IsScalarTower.algebraMap_apply ℚ_[p] k Um,
    IsScalarTower.algebraMap_apply k Um Un]

end LocalFieldBasics
