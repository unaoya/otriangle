import Otriangle.LFB.GaloisAction.FiniteRamificationFiltration
import Otriangle.LFB.LocalField.ResidueCharacteristic
import Mathlib.GroupTheory.Nilpotent

/-!
# Solvability of finite local Galois groups

Wild inertia is solvable because a finite p-group is nilpotent.  The cyclic tame quotient then makes
inertia solvable, and the cyclic residue Galois quotient makes the full finite local Galois group
solvable.  The public theorems expose this group-theoretic assembly from an explicit p-group
hypothesis on wild inertia and discharge that hypothesis for finite p-adic extensions.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalFieldBasics

universe u

variable {K N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [ValuativeExtension K N]

/-- Inertia is solvable when wild inertia is a p-group for a prime `p`. -/
theorem finiteInertia_isSolvable_of_wild_isPGroup
    (p : ℕ) [Fact p.Prime]
    (hwild : IsPGroup p (finiteWildInertia (K := K) (N := N))) :
    IsSolvable (finiteInertia (K := K) (N := N)) := by
  letI : Group.IsNilpotent (finiteWildInertia (K := K) (N := N)) :=
    hwild.isNilpotent
  letI : IsSolvable (finiteWildInertia (K := K) (N := N)) := inferInstance
  letI : IsCyclic
      (finiteInertia (K := K) (N := N) ⧸
        finiteWildInertia (K := K) (N := N)) :=
    finiteInertia_quotient_wild_isCyclic (K := K) (N := N)
  letI : CommGroup
      (finiteInertia (K := K) (N := N) ⧸
        finiteWildInertia (K := K) (N := N)) :=
    IsCyclic.commGroup
  letI : IsSolvable
      (finiteInertia (K := K) (N := N) ⧸
        finiteWildInertia (K := K) (N := N)) := inferInstance
  apply solvable_of_ker_le_range
    (finiteWildInertia (K := K) (N := N)).subtype
    (QuotientGroup.mk' (finiteWildInertia (K := K) (N := N)))
  rw [QuotientGroup.ker_mk', Subgroup.range_subtype]

/-- A finite local Galois group is solvable when its wild inertia subgroup is a p-group. -/
theorem finiteLocalGalois_isSolvable_of_wild_isPGroup
    (p : ℕ) [Fact p.Prime]
    (hwild : IsPGroup p (finiteWildInertia (K := K) (N := N))) :
    IsSolvable (N ≃ₐ[K] N) := by
  letI : IsSolvable (finiteInertia (K := K) (N := N)) :=
    finiteInertia_isSolvable_of_wild_isPGroup p hwild
  letI : IsCyclic (𝓀[N] ≃ₐ[𝓀[K]] 𝓀[N]) := inferInstance
  letI : CommGroup (𝓀[N] ≃ₐ[𝓀[K]] 𝓀[N]) :=
    IsCyclic.commGroup
  letI : IsSolvable (𝓀[N] ≃ₐ[𝓀[K]] 𝓀[N]) := inferInstance
  apply solvable_of_ker_le_range
    (finiteInertia (K := K) (N := N)).subtype
    (residueGalHom K N)
  change (residueGalHom K N).ker ≤
    ((residueGalHom K N).ker).subtype.range
  rw [Subgroup.range_subtype]

/-- A finite Galois extension of nonarchimedean local fields over a finite p-adic extension has a
solvable Galois group. -/
theorem finitePadicLocalGalois_isSolvable
    (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [ValuativeExtension ℚ_[p] N] :
    IsSolvable (N ≃ₐ[K] N) := by
  letI : CharP 𝓀[N] p := residueCharP p
  exact finiteLocalGalois_isSolvable_of_wild_isPGroup p
    (finiteWildInertia_isPGroup p)

end LocalFieldBasics
