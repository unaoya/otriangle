import Otriangle.LFB.Tate.FiniteBockstein

/-!
# Naturality of the finite Bockstein

This file proves that the integral finite Bockstein commutes with pullback along a group
homomorphism and with the standard coefficient scaling from `ZMod n` to `ZMod (n * d)`.

This file stays over `ℤ` at `Type 0`: its content is genuinely arithmetic (`ℤ` and `ZMod n`
coefficients), and `Rep ℤ G` forces `G : Type 0`.
-/

open CategoryTheory CategoryTheory.Limits Rep

noncomputable section

namespace LocalFieldBasics

/-- Identity on integral coefficients after restriction of the acting group. -/
noncomputable def finiteBocksteinResIntHom
    {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.res f (Rep.trivial ℤ H ℤ) ⟶ Rep.trivial ℤ G ℤ := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Identity on `ZMod n` coefficients after restriction of the acting group. -/
noncomputable def finiteBocksteinResModHom
    {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    Rep.res f (Rep.trivial ℤ H (ZMod n)) ⟶
      Rep.trivial ℤ G (ZMod n) := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro g
  rfl

/-- Pullback of the finite Bockstein short complex along a group homomorphism, on cochains. -/
private noncomputable def finiteBocksteinCochainsHom
    {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) [NeZero n] :
    (finiteBocksteinShortComplex H n).map
        (groupCohomology.cochainsFunctor ℤ H) ⟶
      (finiteBocksteinShortComplex G n).map
        (groupCohomology.cochainsFunctor ℤ G) := by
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

/-- The scaling map as a morphism of trivial representations. -/
noncomputable def finiteBocksteinScaleMod
    (G : Type) [Group G] (n d : ℕ) :
    Rep.trivial ℤ G (ZMod n) ⟶ Rep.trivial ℤ G (ZMod (n * d)) := by
  refine Rep.ofHom ⟨(zmodScaleHom n d).toIntLinearMap, ?_⟩
  intro g
  rfl

/-- The coefficient diagram from modulus `n` to modulus `n*d`. -/
noncomputable def finiteBocksteinScaleHom
    (G : Type) [Group G] (n d : ℕ) [NeZero n] [NeZero d] :
    finiteBocksteinShortComplex G n ⟶
      finiteBocksteinShortComplex G (n * d) := by
  refine ShortComplex.Hom.mk (𝟙 _) (d • 𝟙 _) (finiteBocksteinScaleMod G n d) ?_ ?_
  · simp [finiteBocksteinShortComplex, finiteBocksteinMul, mul_smul]
    rfl
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    change ℤ at z
    change ((((d : ℕ) : ℤ) * z : ℤ) : ZMod (n * d)) =
      zmodScaleHom n d ((z : ZMod n))
    simp [zmodScaleHom]
    ring

/-- Literal endpoint wrapper for the left identity map in the scaling diagram. -/
private theorem finiteBocksteinScaleHom_tauOne_apply
    (G : Type) [Group G] (n d : ℕ) [NeZero n] [NeZero d]
    (x : ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ))) :
    (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
        (finiteBocksteinScaleHom G n d).τ₁ 2)) x = x := by
  change (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
      (𝟙 (Rep.trivial ℤ G ℤ)) 2)) x = x
  rw [groupCohomology.map_id]
  rfl

/-- Literal form of the defining connecting-map application. -/
private theorem finiteBocksteinClass_eq_delta
    (G : Type) [Group G] (n : ℕ) [NeZero n]
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) :
    finiteBocksteinClass G n c =
      (ModuleCat.Hom.hom (groupCohomology.δ
        (finiteBocksteinShortExact G n) 1 2 rfl))
        (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c) := by
  rfl

/-- Modulus change for the finite Bockstein. -/
theorem finiteBocksteinClass_scale
    (G : Type) [Group G] (n d : ℕ) [NeZero n] [NeZero d]
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ G (ZMod n))) :
    finiteBocksteinClass G n c =
      finiteBocksteinClass G (n * d)
        (groupCohomology.mapCocycles₁ (MonoidHom.id G)
          (finiteBocksteinScaleMod G n d) c) := by
  have hnat := groupCohomology.δ_naturality
    (finiteBocksteinShortExact G n)
    (finiteBocksteinShortExact G (n * d))
    (finiteBocksteinScaleHom G n d) 1 2 rfl
  have happ := congrArg
    (fun q => q (groupCohomology.H1π
      (Rep.trivial ℤ G (ZMod n)) c)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at happ
  have happ' :
      (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
        (finiteBocksteinScaleHom G n d).τ₁ 2))
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact G n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c)) =
        (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact G (n * d)) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
            (finiteBocksteinScaleMod G n d) 1))
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c)) := by
    dsimp only [finiteBocksteinScaleHom] at happ
    convert happ using 1 <;> rfl
  have hH1 := ConcreteCategory.congr_hom
    (groupCohomology.H1π_comp_map
      (MonoidHom.id G) (finiteBocksteinScaleMod G n d)) c
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hH1
  calc
    finiteBocksteinClass G n c =
        (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact G n) 1 2 rfl))
          (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c)) :=
      finiteBocksteinClass_eq_delta G n c
    _ =
        (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
          (finiteBocksteinScaleHom G n d).τ₁ 2))
            ((ModuleCat.Hom.hom (groupCohomology.δ
              (finiteBocksteinShortExact G n) 1 2 rfl))
              (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c))) :=
      (finiteBocksteinScaleHom_tauOne_apply G n d _).symm
    _ =
        (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact G (n * d)) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map (MonoidHom.id G)
            (finiteBocksteinScaleMod G n d) 1))
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n)) c))) := happ'
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact G (n * d)) 1 2 rfl))
          (groupCohomology.H1π (Rep.trivial ℤ G (ZMod (n * d)))
            (groupCohomology.mapCocycles₁ (MonoidHom.id G)
              (finiteBocksteinScaleMod G n d) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H1
            (Rep.trivial ℤ G (ZMod (n * d)))) =>
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact G (n * d)) 1 2 rfl)) z)
        hH1
    _ = finiteBocksteinClass G (n * d)
          (groupCohomology.mapCocycles₁ (MonoidHom.id G)
            (finiteBocksteinScaleMod G n d) c) :=
      (finiteBocksteinClass_eq_delta G (n * d) _).symm

/-- Naturality of the finite Bockstein under pullback along a group homomorphism. -/
theorem finiteBocksteinClass_map
    {G H : Type} [Group G] [Group H] (f : G →* H)
    (n : ℕ) [NeZero n]
    (c : groupCohomology.cocycles₁ (Rep.trivial ℤ H (ZMod n))) :
    groupCohomology.map f (finiteBocksteinResIntHom f) 2
        (finiteBocksteinClass H n c) =
      finiteBocksteinClass G n
        (groupCohomology.mapCocycles₁ f
          (finiteBocksteinResModHom f n) c) := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (finiteBocksteinCochainsHom f n)
    (groupCohomology.map_cochainsFunctor_shortExact
      (finiteBocksteinShortExact H n))
    (groupCohomology.map_cochainsFunctor_shortExact
      (finiteBocksteinShortExact G n)) 1 2 rfl
  have happ := congrArg
    (fun q => q (groupCohomology.H1π
      (Rep.trivial ℤ H (ZMod n)) c)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at happ
  have happ' :
      (ModuleCat.Hom.hom (groupCohomology.map f
        (finiteBocksteinResIntHom f) 2))
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact H n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial ℤ H (ZMod n)) c)) =
        (ModuleCat.Hom.hom (groupCohomology.δ
          (finiteBocksteinShortExact G n) 1 2 rfl))
          ((ModuleCat.Hom.hom (groupCohomology.map f
            (finiteBocksteinResModHom f n) 1))
            (groupCohomology.H1π (Rep.trivial ℤ H (ZMod n)) c)) := by
    dsimp only [finiteBocksteinCochainsHom] at happ
    convert happ using 1 <;> rfl
  have hH1 := ConcreteCategory.congr_hom
    (groupCohomology.H1π_comp_map f (finiteBocksteinResModHom f n)) c
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hH1
  calc
    (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
      groupCohomology.map f (finiteBocksteinResIntHom f) 2
        (finiteBocksteinClass H n c)) =
      (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
        groupCohomology.map f (finiteBocksteinResIntHom f) 2
          ((ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact H n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial ℤ H (ZMod n)) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H2 (Rep.trivial ℤ H ℤ)) =>
          groupCohomology.map f (finiteBocksteinResIntHom f) 2 z)
        (finiteBocksteinClass_eq_delta H n c)
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact G n) 1 2 rfl))
            ((ModuleCat.Hom.hom (groupCohomology.map f
              (finiteBocksteinResModHom f n) 1))
              (groupCohomology.H1π (Rep.trivial ℤ H (ZMod n)) c))) := happ'
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact G n) 1 2 rfl))
            (groupCohomology.H1π (Rep.trivial ℤ G (ZMod n))
              (groupCohomology.mapCocycles₁ f
                (finiteBocksteinResModHom f n) c))) := by
      exact congrArg
        (fun z : ↑(groupCohomology.H1 (Rep.trivial ℤ G (ZMod n))) =>
          (ModuleCat.Hom.hom (groupCohomology.δ
            (finiteBocksteinShortExact G n) 1 2 rfl)) z)
        hH1
    _ = (show ↑(groupCohomology.H2 (Rep.trivial ℤ G ℤ)) from
          finiteBocksteinClass G n
            (groupCohomology.mapCocycles₁ f
              (finiteBocksteinResModHom f n) c)) :=
      (finiteBocksteinClass_eq_delta G n _).symm

end LocalFieldBasics
