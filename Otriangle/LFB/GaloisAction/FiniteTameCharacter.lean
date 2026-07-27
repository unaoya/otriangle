import Otriangle.LFB.GaloisAction.UnramifiedExtension

/-!
# The tame character of a finite local Galois extension

For a finite Galois extension `N/K` of nonarchimedean local fields, this file defines the inertia
subgroup and its tame character.  The character sends an inertia automorphism `σ` to the residue of
the unit `σ(π) / π`, where `π` is a uniformizer.  Its independence of `π` identifies the kernel as
the wild inertia subgroup and shows that the tame inertia quotient is cyclic.

The constructions are the first stage of the lower-ramification proof that finite local Galois
groups are solvable.  They use only the residue action and discrete-valuation-ring arithmetic; no
reciprocity theorem is used.
-/

open ValuativeRel IsLocalRing
open scoped ValuativeRel Pointwise

noncomputable section

namespace LocalFieldBasics

universe u

variable {K N : Type u}
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [ValuativeExtension K N]

/-- The inertia subgroup of a finite local Galois extension, defined as the kernel of the residue
Galois representation. -/
def finiteInertia : Subgroup (N ≃ₐ[K] N) :=
  (residueGalHom K N).ker

/-- A fixed uniformizer of the valuation ring of `N`.  Downstream ramification groups use this
choice only through the accompanying irreducibility theorem. -/
noncomputable def chosenUniformizer : 𝒪[N] :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible 𝒪[N])

/-- The chosen element of `𝒪[N]` is a uniformizer. -/
theorem chosenUniformizer_irreducible :
    Irreducible (chosenUniformizer (N := N)) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪[N])

/-- A Galois automorphism carries a uniformizer to a uniformizer. -/
private theorem irreducible_smul
    (σ : N ≃ₐ[K] N) {π : 𝒪[N]} (hπ : Irreducible π) :
    Irreducible (σ • π) := by
  have h := hπ.map (MulSemiringAction.toRingAut (N ≃ₐ[K] N) 𝒪[N] σ)
  have heq : (MulSemiringAction.toRingAut (N ≃ₐ[K] N) 𝒪[N] σ) π = σ • π := by
    apply Subtype.ext
    rfl
  rwa [heq] at h

/-- Any two uniformizers of `𝒪[N]` are associated. -/
private theorem uniformizers_associated {π π' : 𝒪[N]}
    (hπ : Irreducible π) (hπ' : Irreducible π') : Associated π π' :=
  IsDiscreteValuationRing.associated_of_irreducible 𝒪[N] hπ hπ'

/-- The unit `u_σ(π)` characterized by `π * u_σ(π) = σ • π`. -/
noncomputable def ratioUnit
    (π : 𝒪[N]) (hπ : Irreducible π) (σ : N ≃ₐ[K] N) : 𝒪[N]ˣ :=
  Classical.choose (uniformizers_associated hπ (irreducible_smul σ hπ))

/-- The defining equation of the uniformizer ratio unit. -/
theorem ratioUnit_spec
    (π : 𝒪[N]) (hπ : Irreducible π) (σ : N ≃ₐ[K] N) :
    π * (ratioUnit π hπ σ : 𝒪[N]) = σ • π :=
  Classical.choose_spec (uniformizers_associated hπ (irreducible_smul σ hπ))

/-- The defining equation uniquely determines the uniformizer ratio unit. -/
private theorem ratioUnit_unique
    (π : 𝒪[N]) (hπ : Irreducible π) (σ : N ≃ₐ[K] N)
    (u : 𝒪[N]ˣ) (hu : π * (u : 𝒪[N]) = σ • π) :
    u = ratioUnit π hπ σ := by
  apply Units.ext
  exact mul_left_cancel₀ hπ.ne_zero (hu.trans (ratioUnit_spec π hπ σ).symm)

/-- The ratio unit of the identity automorphism is one. -/
theorem ratioUnit_one (π : 𝒪[N]) (hπ : Irreducible π) :
    ratioUnit (K := K) π hπ 1 = 1 := by
  symm
  apply ratioUnit_unique (K := K)
  simp

/-- Uniformizer ratios form a crossed cocycle for the Galois action. -/
theorem ratioUnit_mul
    (π : 𝒪[N]) (hπ : Irreducible π) (σ τ : N ≃ₐ[K] N) :
    ratioUnit π hπ (σ * τ) =
      ratioUnit π hπ σ * σ • ratioUnit π hπ τ := by
  symm
  apply ratioUnit_unique
  calc
    π * (↑(ratioUnit π hπ σ * σ • ratioUnit π hπ τ) : 𝒪[N]) =
        (π * (ratioUnit π hπ σ : 𝒪[N])) *
          (σ • (ratioUnit π hπ τ : 𝒪[N])) := by
            simp only [Units.val_mul, Units.coe_smul]
            rw [mul_assoc]
    _ = (σ • π) * (σ • (ratioUnit π hπ τ : 𝒪[N])) := by
      rw [ratioUnit_spec]
    _ = σ • (π * (ratioUnit π hπ τ : 𝒪[N])) := by
      symm
      exact map_mul (MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ) _ _
    _ = σ • (τ • π) := by rw [ratioUnit_spec]
    _ = (σ * τ) • π := by rw [mul_smul]

/-- Reduction sends units of `𝒪[N]` to units of the residue field. -/
def residueUnitsHom : 𝒪[N]ˣ →* 𝓀[N]ˣ :=
  Units.map (IsLocalRing.residue 𝒪[N]).toMonoidHom

/-- Every inertia automorphism acts trivially on residues of integral elements. -/
theorem inertia_fixes_residue
    (σ : finiteInertia (K := K) (N := N)) (x : 𝒪[N]) :
    IsLocalRing.residue 𝒪[N] (σ.1 • x) =
      IsLocalRing.residue 𝒪[N] x := by
  have h := DFunLike.congr_fun σ.2 (IsLocalRing.residue 𝒪[N] x)
  have heval :
      (residueGalHom K N σ.1) (IsLocalRing.residue 𝒪[N] x) =
        IsLocalRing.residue 𝒪[N] (σ.1 • x) := by
    rfl
  exact heval.symm.trans h

/-- The tame character computed from a specified uniformizer. -/
private noncomputable def tameCharacterAux
    (π : 𝒪[N]) (hπ : Irreducible π) :
    finiteInertia (K := K) (N := N) →* 𝓀[N]ˣ where
  toFun σ := residueUnitsHom (ratioUnit π hπ σ.1)
  map_one' := by
    change residueUnitsHom
      (ratioUnit π hπ (1 : N ≃ₐ[K] N)) = 1
    rw [ratioUnit_one (K := K)]
    exact map_one _
  map_mul' σ τ := by
    apply Units.ext
    change IsLocalRing.residue 𝒪[N] (ratioUnit π hπ (σ.1 * τ.1) : 𝒪[N]) = _
    rw [ratioUnit_mul]
    change IsLocalRing.residue 𝒪[N]
        ((ratioUnit π hπ σ.1 : 𝒪[N]) *
          (σ.1 • (ratioUnit π hπ τ.1 : 𝒪[N]))) = _
    rw [map_mul, inertia_fixes_residue σ]
    rfl

/-- The tame character does not depend on the chosen uniformizer. -/
private theorem tameCharacterAux_uniformizer_independent
    {π π' : 𝒪[N]} (hπ : Irreducible π) (hπ' : Irreducible π') :
    tameCharacterAux (K := K) π hπ = tameCharacterAux (K := K) π' hπ' := by
  obtain ⟨v, hv⟩ := uniformizers_associated hπ hπ'
  ext σ
  have hratio :
      ratioUnit π' hπ' σ.1 =
        v⁻¹ * ratioUnit π hπ σ.1 * σ.1 • v := by
    symm
    apply ratioUnit_unique (K := K)
    calc
      π' * (↑(v⁻¹ * ratioUnit π hπ σ.1 * σ.1 • v) : 𝒪[N]) =
          (π * (ratioUnit π hπ σ.1 : 𝒪[N])) *
            (σ.1 • (v : 𝒪[N])) := by
              simp only [Units.val_mul, Units.coe_smul]
              rw [← hv]
              have hvinv : (v : 𝒪[N]) * (v⁻¹ : 𝒪[N]ˣ) = 1 := by
                simpa only [Units.val_mul, Units.val_one] using
                  congrArg Units.val (mul_inv_cancel v)
              calc
                (π * (v : 𝒪[N])) *
                    ((v⁻¹ : 𝒪[N]ˣ) * (ratioUnit π hπ σ.1 : 𝒪[N]) *
                      (σ.1 • (v : 𝒪[N]))) =
                    π * ((v : 𝒪[N]) * (v⁻¹ : 𝒪[N]ˣ)) *
                      (ratioUnit π hπ σ.1 : 𝒪[N]) *
                        (σ.1 • (v : 𝒪[N])) := by ring
                _ = _ := by rw [hvinv]; simp
      _ = (σ.1 • π) * (σ.1 • (v : 𝒪[N])) := by rw [ratioUnit_spec]
      _ = σ.1 • (π * (v : 𝒪[N])) := by
        symm
        exact map_mul
          (MulSemiringAction.toRingHom (N ≃ₐ[K] N) 𝒪[N] σ.1) _ _
      _ = σ.1 • π' := by rw [hv]
  change IsLocalRing.residue 𝒪[N] (ratioUnit π hπ σ.1 : 𝒪[N]) =
    IsLocalRing.residue 𝒪[N] (ratioUnit π' hπ' σ.1 : 𝒪[N])
  rw [hratio]
  change IsLocalRing.residue 𝒪[N] (ratioUnit π hπ σ.1 : 𝒪[N]) =
    IsLocalRing.residue 𝒪[N]
      ((v⁻¹ : 𝒪[N]ˣ) * ratioUnit π hπ σ.1 * σ.1 • v : 𝒪[N])
  rw [map_mul, map_mul, inertia_fixes_residue σ]
  rw [mul_assoc]
  rw [mul_comm (IsLocalRing.residue 𝒪[N]
    (ratioUnit π hπ σ.1 : 𝒪[N])) (IsLocalRing.residue 𝒪[N] (v : 𝒪[N]))]
  rw [← mul_assoc]
  simp

/-- The canonical tame character of the inertia subgroup. -/
noncomputable def finiteTameCharacter :
    finiteInertia (K := K) (N := N) →* 𝓀[N]ˣ :=
  tameCharacterAux (chosenUniformizer (N := N))
    (chosenUniformizer_irreducible (N := N))

/-- The wild inertia subgroup, defined as the kernel of the tame character. -/
def finiteWildInertia :
    Subgroup (finiteInertia (K := K) (N := N)) :=
  (finiteTameCharacter (K := K) (N := N)).ker

/-- Wild inertia is normal in inertia. -/
instance finiteWildInertia_normal :
    (finiteWildInertia (K := K) (N := N)).Normal :=
  MonoidHom.normal_ker _

/-- The tame inertia quotient is cyclic because it embeds into the units of the finite residue
field. -/
theorem finiteInertia_quotient_wild_isCyclic :
    IsCyclic
      (finiteInertia (K := K) (N := N) ⧸
        finiteWildInertia (K := K) (N := N)) := by
  exact (QuotientGroup.quotientKerEquivRange
    (finiteTameCharacter (K := K) (N := N))).isCyclic.mpr
      (Subgroup.isCyclic _)

end LocalFieldBasics
