import Otriangle.LFB.Tate.FiniteBockstein

/-!
# Naturality of the finite Bockstein

This file proves that the integral finite Bockstein commutes with pullback along a group
homomorphism and with the standard coefficient scaling from `ZMod n` to `ZMod (n * d)`.

As in `Tate.FiniteBockstein`, the coefficients are an integer coefficient ring `R`
(`IsIntegerRing`) together with `ZMod n` coefficient groups (`IsZModGroup`).  Instantiating at
`(ℤ, ZMod n)` recovers every former statement verbatim, and `(ULift.{u} ℤ, ULift.{u} (ZMod n))`
makes them available for groups in an arbitrary universe.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

universe u

/-- Identity on integral coefficients after restriction of the acting group. -/
noncomputable def finiteBocksteinResIntHom
    {R : Type u} [CommRing R] {G H : Type u} [Group G] [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial R H R) ⟶ Rep.trivial R G R := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Identity on `ZMod n` coefficients after restriction of the acting group. -/
noncomputable def finiteBocksteinResModHom
    {R : Type u} [CommRing R] {G H : Type u} [Group G] [Group H] (f : G →* H) (n : ℕ)
    {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S] :
    Rep.res f (Rep.trivial R H S) ⟶
      Rep.trivial R G S := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Pullback of the finite Bockstein short complex along a group homomorphism, on cochains. -/
private noncomputable def finiteBocksteinCochainsHom
    {R : Type u} [CommRing R] [IsIntegerRing R] {G H : Type u} [Group G] [Group H] (f : G →* H)
    (n : ℕ) [NeZero n] {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S] :
    (finiteBocksteinShortComplex (R := R) (S := S) H n).map
        (groupCohomology.cochainsFunctor R H) ⟶
      (finiteBocksteinShortComplex (R := R) (S := S) G n).map
        (groupCohomology.cochainsFunctor R G) := by
  refine ShortComplex.Hom.mk
    (groupCohomology.cochainsMap f (finiteBocksteinResIntHom f))
    (groupCohomology.cochainsMap f (finiteBocksteinResIntHom f))
    (groupCohomology.cochainsMap f (finiteBocksteinResModHom f n)) ?_ ?_
  · ext q x
    rfl
  · ext q x
    rfl

/-- The coefficient map `a mod n ↦ d*a mod (n*d)`. -/
noncomputable def zmodScaleHom (n d : ℕ) : ZMod n →+ ZMod (n * d) := by
  let f : ℤ →+ ZMod (n * d) :=
    { toFun := fun z => z * (d : ZMod (n * d))
      map_zero' := by simp
      map_add' := by
        intro x y
        push_cast
        ring }
  refine ZMod.lift n ⟨f, ?_⟩
  change ((n : ℤ) : ZMod (n * d)) * (d : ZMod (n * d)) = 0
  simp [← Nat.cast_mul]

/-- Scaling after reduction is multiplication by the relative degree. -/
theorem zmodScaleHom_castHom (n d : ℕ) (x : ZMod (n * d)) :
    zmodScaleHom n d
        (ZMod.castHom (Nat.dvd_mul_right n d) (ZMod n) x) =
      (d : ZMod (n * d)) * x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp [zmodScaleHom]
  ring

/-- Scaling an integer reduction multiplies the integer by the relative degree. -/
theorem zmodScaleHom_intCast (n d : ℕ) (z : ℤ) :
    zmodScaleHom n d ((z : ZMod n)) = (((d : ℤ) * z : ℤ) : ZMod (n * d)) := by
  simp [zmodScaleHom]
  ring

/-- The scaling map between `ZMod n` and `ZMod (n * d)` coefficient groups. -/
def zmodScaleAddHom (n d : ℕ) {S T : Type u} [AddCommGroup S] [IsZModGroup n S]
    [AddCommGroup T] [IsZModGroup (n * d) T] : S →+ T :=
  ((zmodAddEquiv (n * d) T).symm.toAddMonoidHom.comp
    (zmodScaleHom n d)).comp (zmodAddEquiv n S).toAddMonoidHom

/-- The scaling map between coefficient groups factors through the chosen isomorphisms. -/
@[simp]
theorem zmodScaleAddHom_apply (n d : ℕ) {S T : Type u} [AddCommGroup S] [IsZModGroup n S]
    [AddCommGroup T] [IsZModGroup (n * d) T] (s : S) :
    zmodScaleAddHom n d (S := S) (T := T) s
      = (zmodAddEquiv (n * d) T).symm (zmodScaleHom n d (zmodAddEquiv n S s)) := rfl

/-- The scaling map as a morphism of trivial representations. -/
noncomputable def finiteBocksteinScaleMod
    {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n d : ℕ)
    {S T : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    [AddCommGroup T] [Module R T] [IsZModGroup (n * d) T] :
    Rep.trivial R G S ⟶ Rep.trivial R G T := by
  refine Rep.ofHom ⟨intRingLinearMap (R := R) (zmodScaleAddHom n d (S := S) (T := T)), ?_⟩
  intro g
  rfl

/-- The coefficient diagram from modulus `n` to modulus `n*d`. -/
noncomputable def finiteBocksteinScaleHom
    {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n d : ℕ)
    [NeZero n] [NeZero d]
    {S T : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    [AddCommGroup T] [Module R T] [IsZModGroup (n * d) T] :
    finiteBocksteinShortComplex (R := R) (S := S) G n ⟶
      finiteBocksteinShortComplex (R := R) (S := T) G (n * d) := by
  refine ShortComplex.Hom.mk (𝟙 _) (d • 𝟙 _) (finiteBocksteinScaleMod (R := R) G n d) ?_ ?_
  · simp [finiteBocksteinShortComplex, finiteBocksteinMul, mul_smul]
    rfl
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    have key : ∀ w : R, (zmodAddEquiv (n * d) T).symm
          ((intRingEquiv R ((d : ℕ) • w) : ℤ) : ZMod (n * d)) =
        zmodScaleAddHom n d (S := S) (T := T)
          ((zmodAddEquiv n S).symm ((intRingEquiv R w : ℤ) : ZMod n)) := by
      intro w
      rw [zmodScaleAddHom_apply, AddEquiv.apply_symm_apply, zmodScaleHom_intCast,
        map_nsmul, nsmul_eq_mul]
    exact key z

/-- Literal endpoint wrapper for the left identity map in the scaling diagram. -/
private theorem finiteBocksteinScaleHom_tauOne_apply
    {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n d : ℕ)
    [NeZero n] [NeZero d]
    {S T : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    [AddCommGroup T] [Module R T] [IsZModGroup (n * d) T]
    (x : ↑(groupCohomology.H2 (Rep.trivial R G R))) :
    (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
        (finiteBocksteinScaleHom (R := R) (S := S) (T := T) G n d).τ₁ 2)) x = x := by
  change (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
      (𝟙 (Rep.trivial R G R)) 2)) x = x
  rw [groupCohomology.map_id]
  rfl

/-- Literal form of the defining connecting-map application. -/
private theorem finiteBocksteinClass_eq_delta
    {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n : ℕ) [NeZero n]
    {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    (c : groupCohomology.cocycles₁ (Rep.trivial R G S)) :
    finiteBocksteinClass (R := R) (S := S) G n c =
      (ModuleCat.Hom.hom (groupCohomology.δ
        (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
        (groupCohomology.H1π (Rep.trivial R G S) c) := by
  rfl

/-- Modulus change for the finite Bockstein. -/
theorem finiteBocksteinClass_scale
    {R : Type u} [CommRing R] [IsIntegerRing R] (G : Type u) [Group G] (n d : ℕ)
    [NeZero n] [NeZero d]
    {S T : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    [AddCommGroup T] [Module R T] [IsZModGroup (n * d) T]
    (c : groupCohomology.cocycles₁ (Rep.trivial R G S)) :
    finiteBocksteinClass (R := R) (S := S) G n c =
      finiteBocksteinClass (R := R) (S := T) G (n * d)
        (groupCohomology.mapCocycles₁ (MonoidHom.id G)
          (finiteBocksteinScaleMod (R := R) G n d) c) := by
  have hnat := groupCohomology.δ_naturality
    (finiteBocksteinShortExact (R := R) (S := S) G n)
    (finiteBocksteinShortExact (R := R) (S := T) G (n * d))
    (finiteBocksteinScaleHom (R := R) (S := S) (T := T) G n d) 1 2 rfl
  have happ := congrArg
    (fun q => q (groupCohomology.H1π
      (Rep.trivial R G S) c)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at happ
  have happ' :
      (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
        (finiteBocksteinScaleHom (R := R) (S := S) (T := T) G n d).τ₁ 2))
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial R G S) c)) =
        (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact (R := R) (S := T) G (n * d)) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
            (finiteBocksteinScaleMod (R := R) (S := S) (T := T) G n d) 1))
            (groupCohomology.H1π (Rep.trivial R G S) c)) := by
    dsimp only [finiteBocksteinScaleHom] at happ
    convert happ using 1 <;> rfl
  have hH1 := ConcreteCategory.congr_hom
    (groupCohomology.H1π_comp_map
      (MonoidHom.id G) (finiteBocksteinScaleMod (R := R) (S := S) (T := T) G n d)) c
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hH1
  calc
    finiteBocksteinClass (R := R) (S := S) G n c =
        (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
          (groupCohomology.H1π (Rep.trivial R G S) c)) :=
      finiteBocksteinClass_eq_delta G n c
    _ =
        (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
          (finiteBocksteinScaleHom (R := R) (S := S) (T := T) G n d).τ₁ 2))
            ((ModuleCat.Hom.hom (groupCohomology.δ
              (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
              (groupCohomology.H1π (Rep.trivial R G S) c))) :=
      (finiteBocksteinScaleHom_tauOne_apply (R := R) (S := S) (T := T) G n d _).symm
    _ =
        (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact (R := R) (S := T) G (n * d)) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
            (finiteBocksteinScaleMod (R := R) (S := S) (T := T) G n d) 1))
            (groupCohomology.H1π (Rep.trivial R G S) c))) := happ'
    _ = (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact (R := R) (S := T) G (n * d)) 1 2 rfl))
          (groupCohomology.H1π (Rep.trivial R G T)
            (groupCohomology.mapCocycles₁ (MonoidHom.id G)
              (finiteBocksteinScaleMod (R := R) (S := S) (T := T) G n d) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H1
            (Rep.trivial R G T)) =>
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := T) G (n * d)) 1 2 rfl)) z)
        hH1
    _ = finiteBocksteinClass (R := R) (S := T) G (n * d)
          (groupCohomology.mapCocycles₁ (MonoidHom.id G)
            (finiteBocksteinScaleMod (R := R) (S := S) (T := T) G n d) c) :=
      (finiteBocksteinClass_eq_delta G (n * d) _).symm

/-- Naturality of the finite Bockstein under pullback along a group homomorphism. -/
theorem finiteBocksteinClass_map
    {R : Type u} [CommRing R] [IsIntegerRing R] {G H : Type u} [Group G] [Group H] (f : G →* H)
    (n : ℕ) [NeZero n]
    {S : Type u} [AddCommGroup S] [Module R S] [IsZModGroup n S]
    (c : groupCohomology.cocycles₁ (Rep.trivial R H S)) :
    groupCohomology.map f (finiteBocksteinResIntHom f) 2
        (finiteBocksteinClass (R := R) (S := S) H n c) =
      finiteBocksteinClass (R := R) (S := S) G n
        (groupCohomology.mapCocycles₁ f
          (finiteBocksteinResModHom f n) c) := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (finiteBocksteinCochainsHom (R := R) (S := S) f n)
    (groupCohomology.map_cochainsFunctor_shortExact
      (finiteBocksteinShortExact (R := R) (S := S) H n))
    (groupCohomology.map_cochainsFunctor_shortExact
      (finiteBocksteinShortExact (R := R) (S := S) G n)) 1 2 rfl
  have happ := congrArg
    (fun q => q (groupCohomology.H1π
      (Rep.trivial R H S) c)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at happ
  have happ' :
      (ModuleCat.Hom.hom (groupCohomology.map f
        (finiteBocksteinResIntHom f) 2))
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) H n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial R H S) c)) =
        (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map f
            (finiteBocksteinResModHom f n) 1))
            (groupCohomology.H1π (Rep.trivial R H S) c)) := by
    dsimp only [finiteBocksteinCochainsHom] at happ
    convert happ using 1 <;> rfl
  have hH1 := ConcreteCategory.congr_hom
    (groupCohomology.H1π_comp_map f (finiteBocksteinResModHom (R := R) (S := S) f n)) c
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hH1
  calc
    (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
      groupCohomology.map f (finiteBocksteinResIntHom f) 2
        (finiteBocksteinClass (R := R) (S := S) H n c)) =
      (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
        groupCohomology.map f (finiteBocksteinResIntHom f) 2
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) H n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial R H S) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H2 (Rep.trivial R H R)) =>
          groupCohomology.map f (finiteBocksteinResIntHom f) 2 z)
        (finiteBocksteinClass_eq_delta H n c)
    _ = (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
            ((ModuleCat.Hom.hom (groupCohomology.map f
              (finiteBocksteinResModHom f n) 1))
              (groupCohomology.H1π (Rep.trivial R H S) c))) := happ'
    _ = (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial R G S)
              (groupCohomology.mapCocycles₁ f
                (finiteBocksteinResModHom f n) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H1 (Rep.trivial R G S)) =>
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact (R := R) (S := S) G n) 1 2 rfl)) z)
        hH1
    _ = (show ↑(groupCohomology.H2 (Rep.trivial R G R)) from
          finiteBocksteinClass (R := R) (S := S) G n
            (groupCohomology.mapCocycles₁ f
              (finiteBocksteinResModHom f n) c)) :=
      (finiteBocksteinClass_eq_delta G n _).symm

end LocalFieldBasics
