import Otriangle.LFB.Extension.FieldNorm
import Otriangle.LFB.GaloisAction.GaloisDeepUnits
import Otriangle.LFB.GaloisAction.NormQuotientOfCoeff

/-!
# Corestriction endpoints for the restriction-side Nakayama square

Degree-zero Tate corestriction in norm-quotient coordinates, together with the
coset-representative decomposition of the field norm.  These are the endpoint ingredients of
the restriction-side Nakayama square (N0 step 3): the degree-zero endpoint is the map
`Lˣ/N_{N/L} →* Kˣ/N_{N/K}` induced by `N_{L/K}`, and the chain-level bridge identifies the
coset-representative relative norm of an `L`-rational unit with the image of its field norm.

## Main results

* `LocalFieldBasics.normQuotientCorestriction` / `normQuotientCorestrictionModule` /
  `tateZeroUnitsCorestriction`: the degree-zero endpoint in norm-quotient coordinates.
* `LocalFieldBasics.relativeFixingSubgroup` / `relativeFixingSubgroupEquiv`: the subgroup
  fixing an intermediate field and its identification with the relative Galois group.
* `LocalFieldBasics.prod_quotient_out_algebraMap`: the coset-representative norm
  decomposition `∏ q, q.out (ι x) = ι (N_{L/K} x)`.
-/

open CategoryTheory Rep

noncomputable section

namespace LocalFieldBasics

universe u

section CorestrictionEndpoints

variable {K L N : Type u} [Field K] [Field L] [Field N]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K N] [FiniteDimensional K N]
  [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]

omit [FiniteDimensional K N] in
/-- 塔のノルムはノルム部分群の像を保つ: `N_{L/K}(N_{N/L}(y)) = N_{N/K}(y)`。 -/
theorem fieldNormUnits_comp_mem_range (y : Nˣ) :
    fieldNormUnits (k := K) (L := L) (fieldNormUnits (k := L) (L := N) y) ∈
      (fieldNormUnits (k := K) (L := N)).range := by
  refine ⟨y, ?_⟩
  apply Units.ext
  show (Algebra.norm K) ((y : Nˣ) : N) =
    (Algebra.norm K) ((Algebra.norm L) ((y : Nˣ) : N))
  rw [Algebra.norm_norm]

/-- **中間体ノルム商から基礎体ノルム商への corestriction**
`Lˣ/N_{N/L} →* Kˣ/N_{N/K}`（`N_{L/K}` 誘導）。 -/
noncomputable def normQuotientCorestriction :
    (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range) →*
      (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' _).comp (fieldNormUnits (k := K) (L := L)))
    (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact fieldNormUnits_comp_mem_range (K := K) (L := L) (N := N) y)

omit [FiniteDimensional K N] in
/-- コセットレベルの公式。 -/
@[simp] theorem normQuotientCorestriction_mk (x : Lˣ) :
    normQuotientCorestriction (K := K) (L := L) (N := N)
        ((QuotientGroup.mk' (fieldNormUnits (k := L) (L := N)).range) x) =
      (QuotientGroup.mk' (fieldNormUnits (k := K) (L := N)).range)
        (fieldNormUnits (k := K) (L := L) x) :=
  rfl

/-- corestriction の整線形化。 -/
noncomputable def normQuotientCorestrictionModule :
    ModuleCat.of ℤ
        (Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range)) ⟶
      ModuleCat.of ℤ
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range)) := by
  let q := normQuotientCorestriction (K := K) (L := L) (N := N)
  exact ModuleCat.ofHom {
    toFun := fun x => Additive.ofMul (q x.toMul)
    map_add' := by
      intro x y
      change Additive.ofMul (q (x.toMul * y.toMul)) =
        Additive.ofMul (q x.toMul * q y.toMul)
      rw [map_mul]
    map_smul' := by
      intro n x
      change Additive.ofMul (q (x.toMul ^ n)) =
        Additive.ofMul ((q x.toMul) ^ n)
      rw [map_zpow] }

end CorestrictionEndpoints

section CorestrictionTateEndpoints

variable {K L N : Type} [Field K] [Field L] [Field N]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K N] [FiniteDimensional K N]
  [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]

/-- **度 0 Tate corestriction**（norm-quotient 座標で定義）。 -/
noncomputable def tateZeroUnitsCorestriction
    [IsGalois K N] [IsGalois L N] :
    tateCohomology (galUnits L N) 0 ⟶
      tateCohomology (galUnits K N) 0 :=
  (tate_zero_units_iso_normQuotient (k := L) (L := N)).hom ≫
    normQuotientCorestrictionModule (K := K) (L := L) (N := N) ≫
    (tate_zero_units_iso_normQuotient (k := K) (L := N)).inv

/-- norm-quotient 座標では度 0 corestriction はノルム誘導の商写像そのもの。 -/
@[simp] theorem tateZeroUnitsCorestriction_normQuotient
    [IsGalois K N] [IsGalois L N]
    (x : tateCohomology (galUnits L N) 0) :
    (tate_zero_units_iso_normQuotient (k := K) (L := N)).hom
        (tateZeroUnitsCorestriction (K := K) (L := L) (N := N) x) =
      normQuotientCorestrictionModule (K := K) (L := L) (N := N)
        ((tate_zero_units_iso_normQuotient (k := L) (L := N)).hom x) := by
  let eL := tate_zero_units_iso_normQuotient (k := L) (L := N)
  let eK := tate_zero_units_iso_normQuotient (k := K) (L := N)
  change eK.hom (eK.inv
    (normQuotientCorestrictionModule (K := K) (L := L) (N := N)
      (eL.hom x))) = _
  exact eK.inv_hom_id_apply _

end CorestrictionTateEndpoints

/-! ## 度 0 corestriction（任意の整数係数環上） -/

section CorestrictionEndpointsOfCoeff

variable (R : Type u) [CommRing R] [IsIntegerCoeffRing R]
variable {K L N : Type u} [Field K] [Field L] [Field N]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K N] [FiniteDimensional K N]
  [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]

/-- corestriction の `R`-線形化。 -/
noncomputable def normQuotientCorestrictionModuleOfCoeff :
    ModuleCat.of R
        (Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range)) ⟶
      ModuleCat.of R
        (Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range)) :=
  ModuleCat.ofHom (coeffAddLinearMap
    (M := Additive (Lˣ ⧸ (fieldNormUnits (k := L) (L := N)).range))
    (N := Additive (Kˣ ⧸ (fieldNormUnits (k := K) (L := N)).range))
    (MonoidHom.toAdditive (normQuotientCorestriction (K := K) (L := L) (N := N))))

/-- **度 0 Tate corestriction**（任意の整数係数環上・norm-quotient 座標で定義）。 -/
noncomputable def tateZeroUnitsCorestrictionOfCoeff
    [IsGalois K N] [IsGalois L N] :
    tateCohomology (galUnitsOfCoeff R L N) 0 ⟶
      tateCohomology (galUnitsOfCoeff R K N) 0 :=
  (tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)).hom ≫
    normQuotientCorestrictionModuleOfCoeff R (K := K) (L := L) (N := N) ≫
    (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)).inv

/-- norm-quotient 座標では度 0 corestriction はノルム誘導の商写像そのもの。 -/
@[simp] theorem tateZeroUnitsCorestrictionOfCoeff_normQuotient
    [IsGalois K N] [IsGalois L N]
    (x : tateCohomology (galUnitsOfCoeff R L N) 0) :
    (tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)).hom
        (tateZeroUnitsCorestrictionOfCoeff R (K := K) (L := L) (N := N) x) =
      normQuotientCorestrictionModuleOfCoeff R (K := K) (L := L) (N := N)
        ((tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)).hom x) := by
  let eL := tate_zero_units_iso_normQuotientOfCoeff R (k := L) (L := N)
  let eK := tate_zero_units_iso_normQuotientOfCoeff R (k := K) (L := N)
  change eK.hom (eK.inv
    (normQuotientCorestrictionModuleOfCoeff R (K := K) (L := L) (N := N)
      (eL.hom x))) = _
  exact eK.inv_hom_id_apply _

end CorestrictionEndpointsOfCoeff

/-! ## 剰余類代表によるノルム分解（C2' — chain 橋の新規計算） -/

section CosetNorm

variable {K L N : Type u} [Field K] [Field L] [Field N]
  [Algebra K L] [FiniteDimensional K L]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [Algebra L N] [FiniteDimensional L N] [IsScalarTower K L N]

/-- `L` を固定する部分群（`L` の像の fixing subgroup）。 -/
noncomputable def relativeFixingSubgroup : Subgroup (N ≃ₐ[K] N) :=
  (IsScalarTower.toAlgHom K L N).fieldRange.fixingSubgroup

omit [FiniteDimensional K L] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N] in
/-- fixing subgroup の元は `L` の像を各点固定する。 -/
theorem relativeFixingSubgroup_fixes
    {σ : N ≃ₐ[K] N}
    (hσ : σ ∈ relativeFixingSubgroup (K := K) (L := L) (N := N)) (x : L) :
    σ (algebraMap L N x) = algebraMap L N x :=
  hσ ⟨algebraMap L N x, ⟨x, rfl⟩⟩

/-- fixing subgroup は相対 Galois 群と同型（descent 資産の公開版）。 -/
noncomputable def relativeFixingSubgroupEquiv :
    relativeFixingSubgroup (K := K) (L := L) (N := N) ≃* (N ≃ₐ[L] N) where
  toFun σ :=
    { toRingEquiv := σ.1.toRingEquiv
      commutes' := fun l => by
        simpa using σ.property ⟨algebraMap L N l, ⟨l, rfl⟩⟩ }
  invFun σ :=
    ⟨σ.restrictScalars K, by
      intro x
      obtain ⟨l, hl⟩ := x.property
      change σ (x : N) = x
      rw [← hl]
      exact σ.commutes l⟩
  left_inv σ := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' σ τ := by ext; rfl

/-- 有限 Galois 群の剰余類集合は有限。 -/
noncomputable local instance relativeFixingQuotientFintype :
    Fintype ((N ≃ₐ[K] N) ⧸ relativeFixingSubgroup (K := K) (L := L) (N := N)) :=
  Fintype.ofFinite _

omit [FiniteDimensional L N] in
/-- **剰余類代表によるノルム分解**: `L` の元の剰余類代表軌道の積は `N_{L/K}` の像。 -/
theorem prod_quotient_out_algebraMap (x : L) :
    (∏ q : (N ≃ₐ[K] N) ⧸ relativeFixingSubgroup (K := K) (L := L) (N := N),
        q.out (algebraMap L N x)) =
      algebraMap K N (Algebra.norm K x) := by
  classical
  letI : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L N
  letI : FiniteDimensional L N := FiniteDimensional.right K L N
  letI : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  let H := relativeFixingSubgroup (K := K) (L := L) (N := N)
  let E := AlgebraicClosure N
  let j : N →ₐ[K] E := IsScalarTower.toAlgHom K N E
  -- 埋め込みの族としての剰余類
  let β : ((N ≃ₐ[K] N) ⧸ H) → (L →ₐ[K] E) := fun q =>
    (j.comp q.out.toAlgHom).comp (IsScalarTower.toAlgHom K L N)
  have hβ_inj : Function.Injective β := by
    intro q q' h
    have hfix : q.out⁻¹ * q'.out ∈ H := by
      intro z
      obtain ⟨l, hl⟩ := z.property
      have := congrArg (fun f : L →ₐ[K] E => f l) h
      change j (q.out (algebraMap L N l)) = j (q'.out (algebraMap L N l))
        at this
      have hout : q.out (algebraMap L N l) = q'.out (algebraMap L N l) :=
        (algebraMap N E).injective this
      change (q.out⁻¹ * q'.out) (z : N) = z
      rw [← hl]
      change q.out⁻¹ (q'.out (algebraMap L N l)) = algebraMap L N l
      rw [← hout]
      exact q.out.symm_apply_apply _
    calc
      q = QuotientGroup.mk q.out := (QuotientGroup.out_eq' q).symm
      _ = QuotientGroup.mk q'.out := by
        rw [QuotientGroup.eq]
        exact hfix
      _ = q' := QuotientGroup.out_eq' q'
  have hβ_bij : Function.Bijective β := by
    refine (Fintype.bijective_iff_injective_and_card β).2 ⟨hβ_inj, ?_⟩
    -- 濃度: [G:H]·|H| = |G| と |H| = [N:L]・|G| = [N:K]・AlgHom.card
    have hG : Fintype.card (N ≃ₐ[K] N) = Module.finrank K N := by
      rw [Fintype.card_eq_nat_card]
      exact IsGalois.card_aut_eq_finrank K N
    have hH : Fintype.card H = Module.finrank L N := by
      rw [Fintype.card_eq_nat_card]
      rw [Nat.card_congr
        (relativeFixingSubgroupEquiv (K := K) (L := L) (N := N)).toEquiv]
      exact IsGalois.card_aut_eq_finrank L N
    have hGH : Fintype.card ((N ≃ₐ[K] N) ⧸ H) * Fintype.card H =
        Fintype.card (N ≃ₐ[K] N) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup H).symm
    have hE : Fintype.card (L →ₐ[K] E) = Module.finrank K L :=
      AlgHom.card K L E
    have hpos : 0 < Module.finrank L N := Module.finrank_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hE]
    calc
      Fintype.card ((N ≃ₐ[K] N) ⧸ H) * Module.finrank L N =
          Fintype.card (N ≃ₐ[K] N) := by rw [← hH, hGH]
      _ = Module.finrank K N := hG
      _ = Module.finrank K L * Module.finrank L N :=
        (Module.finrank_mul_finrank K L N).symm
  -- 主計算: E に埋めて埋め込み積公式
  apply (algebraMap N E).injective
  rw [map_prod]
  have hnorm : algebraMap N E (algebraMap K N (Algebra.norm K x)) =
      ∏ σ : L →ₐ[K] E, σ x := by
    rw [← IsScalarTower.algebraMap_apply K N E]
    exact Algebra.norm_eq_prod_embeddings K E x
  rw [hnorm]
  rw [← Fintype.prod_bijective β hβ_bij _ (fun σ => σ x) (fun q => rfl)]
  rfl

end CosetNorm

end LocalFieldBasics
