import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic

/-!
# Integer coefficient rings and `ZMod n` coefficient groups

Mathlib's `Rep`, `groupCohomology` and `tateCohomology` are single-universe: the coefficient
ring, the group and the carrier module must live in one universe.  A statement about integral
coefficients for a group `G : Type u` therefore has to be phrased over a coefficient ring in
`Type u`.  This file introduces the typeclasses recording exactly the data making such a ring
"the integers" (and such a group "the integers modulo `n`"), together with the linearisation
helpers they support.  It is a leaf module importing only Mathlib, so that both the Tate layer
and the Galois-action layer can share the classes without importing each other.

## Main definitions

- `LocalFieldBasics.IsIntegerRing`: a commutative ring with a chosen ring isomorphism to `ℤ`
  (instances: `ℤ` and `ULift.{u} ℤ`), with helpers `intRingEquiv`, `intCast_intRingEquiv`,
  `smul_eq_intRingEquiv_zsmul` and the linearisation `intRingLinearMap`.
- `LocalFieldBasics.IsZModGroup`: an additive group with a chosen additive isomorphism to
  `ZMod n` (instances: `ZMod n` and `ULift.{u} (ZMod n)`), with the helper `zmodAddEquiv`.
- `LocalFieldBasics.IsIntegerCoeffRing`: an `IsIntegerRing` together with the module structures
  it induces on the additive group of every commutative group in the ambient universe, on the
  lifted integers, and on the finite cyclic groups `ZMod n` (instances: `ℤ` and `ULift.{u} ℤ`),
  with the low-priority instance forms and the linearisation helpers `coeffIntLinearMap`,
  `coeffIntLinearEquiv`, `coeffAddLinearMap`, `coeffAddLinearEquiv`.
-/

noncomputable section

namespace LocalFieldBasics

universe u v

section IntegerCoefficientRing

/-- A commutative ring equipped with a chosen ring isomorphism to `ℤ`.

Mathlib's `Rep`, `groupCohomology` and `tateCohomology` are single-universe: the coefficient
ring and the group must live in the same universe.  A statement about integral coefficients for
a group `G : Type u` therefore has to be phrased over a coefficient ring in `Type u`, and this
class records exactly the data making such a ring "the integers".  The two intended instances
are `ℤ` itself (for `u = 0`) and `ULift.{u} ℤ`. -/
class IsIntegerRing (R : Type u) [CommRing R] where
  /-- The chosen ring isomorphism with the integers. -/
  toIntRingEquiv : R ≃+* ℤ

/-- The integers themselves are an integer coefficient ring, via the identity isomorphism. -/
instance : IsIntegerRing ℤ := ⟨RingEquiv.refl ℤ⟩

/-- The lifted integers are an integer coefficient ring, via the lifting isomorphism. -/
instance : IsIntegerRing (ULift.{u} ℤ) := ⟨ULift.ringEquiv⟩

variable (R : Type u) [CommRing R] [IsIntegerRing R]

/-- The chosen ring isomorphism of an integer coefficient ring with `ℤ`. -/
abbrev intRingEquiv : R ≃+* ℤ := IsIntegerRing.toIntRingEquiv

variable {R}

/-- Every element of an integer coefficient ring is the integer cast of its image in `ℤ`. -/
theorem intCast_intRingEquiv (r : R) : ((intRingEquiv R r : ℤ) : R) = r := by
  apply (intRingEquiv R).injective
  rw [map_intCast, Int.cast_id]

/-- Scalar multiplication over an integer coefficient ring is the integral one, transported
along the chosen isomorphism. -/
theorem smul_eq_intRingEquiv_zsmul {M : Type v} [AddCommGroup M] [Module R M] (r : R) (x : M) :
    r • x = intRingEquiv R r • x := by
  conv_lhs => rw [← intCast_intRingEquiv r]
  exact Int.cast_smul_eq_zsmul R _ x

end IntegerCoefficientRing

section ZModCoefficientGroup

/-- An additive group equipped with a chosen additive isomorphism with `ZMod n`.

Mathlib's `Rep` is single-universe: coefficients of a representation of `G : Type u` must live in
`Type u`, so `ZMod n : Type 0` is unusable as such for `u > 0`.  This class records exactly the
data making a group in `Type u` "the integers modulo `n`".  The two intended instances are
`ZMod n` itself (for `u = 0`) and `ULift.{u} (ZMod n)`. -/
class IsZModGroup (n : ℕ) (S : Type u) [AddCommGroup S] where
  /-- The chosen additive isomorphism with `ZMod n`. -/
  toZModAddEquiv : S ≃+ ZMod n

/-- `ZMod n` itself is a `ZMod n` coefficient group, via the identity isomorphism. -/
instance instIsZModGroupZMod (n : ℕ) : IsZModGroup n (ZMod n) := ⟨AddEquiv.refl _⟩

/-- The lifted `ZMod n` is a `ZMod n` coefficient group, via the lifting isomorphism. -/
instance instIsZModGroupULift (n : ℕ) : IsZModGroup.{u} n (ULift.{u} (ZMod n)) :=
  ⟨AddEquiv.ulift⟩

/-- The chosen additive isomorphism of a `ZMod n` coefficient group with `ZMod n`. -/
abbrev zmodAddEquiv (n : ℕ) (S : Type u) [AddCommGroup S] [IsZModGroup n S] : S ≃+ ZMod n :=
  IsZModGroup.toZModAddEquiv

/-- On `ZMod n` itself the chosen additive isomorphism is the identity. -/
@[simp]
theorem zmodAddEquiv_zmod (n : ℕ) : zmodAddEquiv n (ZMod n) = AddEquiv.refl (ZMod n) := rfl

end ZModCoefficientGroup

section IntegerLinear

variable {R : Type u} [CommRing R] [IsIntegerRing R]

/-- Over an integer coefficient ring the scalar action is the integral one, so every additive
map between modules is automatically linear. -/
def intRingLinearMap {M : Type v} {N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →+ N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro r x
    simp only [RingHom.id_apply]
    rw [smul_eq_intRingEquiv_zsmul (R := R) r x,
      smul_eq_intRingEquiv_zsmul (R := R) r (f x), map_zsmul]

/-- The linearisation of an additive map leaves the underlying function unchanged. -/
@[simp]
theorem intRingLinearMap_apply {M : Type v} {N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →+ N) (x : M) :
    intRingLinearMap (R := R) f x = f x := rfl

/-- Over an integer coefficient ring `ℤ` itself is an integer coefficient ring, so the integral
linearisation of an additive map agrees with the general one. -/
theorem intRingLinearMap_int {M : Type v} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) : intRingLinearMap (R := ℤ) f = f.toIntLinearMap := rfl

end IntegerLinear

section CoefficientUnits

/-- **An integer coefficient ring for unit representations.**  This is an `IsIntegerRing`
together with the module structure it induces on the additive unit group of every field in the
ambient universe.  Both intended instances, `ℤ` and `ULift.{u} ℤ`, obtain that structure from the
canonical integral one; the class exists only because a universe-polymorphic family of module
structures cannot be produced from `IsIntegerRing` alone.

The units of a field form one commutative group among several that the unramified vanishing
chain has to represent — integer units, higher units and residue units are the others — so the
recorded family is the one indexed by an arbitrary commutative group in the ambient universe.
Two further families, on the lifted integers and on the finite cyclic groups `ZMod n`, are
recorded as well: those two carriers live in fixed universes and therefore cannot be reached by
the ambient-universe family. -/
class IsIntegerCoeffRing (R : Type u) [CommRing R] extends IsIntegerRing R where
  /-- The induced module structure on the additive group of a commutative group. -/
  additiveModule : ∀ (M : Type u) [CommGroup M], Module R (Additive M)
  /-- The induced module structure on the lifted integers. -/
  uliftIntModule : Module R (ULift.{u} ℤ)
  /-- The induced module structure on a finite cyclic group of integers. -/
  zmodModule : ∀ n : ℕ, Module R (ZMod n)

/-- The integers are an integer coefficient ring for unit representations; every recorded
module structure is the canonical integral one. -/
instance : IsIntegerCoeffRing ℤ where
  additiveModule _ _ := inferInstance
  uliftIntModule := inferInstance
  zmodModule _ := inferInstance

/-- The lifted integers are an integer coefficient ring for unit representations; every
recorded module structure is the canonical integral one transported along the lift. -/
instance : IsIntegerCoeffRing (ULift.{u} ℤ) where
  additiveModule _ _ := inferInstance
  uliftIntModule := inferInstance
  zmodModule _ := inferInstance

/-- The induced module structure on the additive unit group of a field.  This is the
commutative-group family of `IsIntegerCoeffRing` evaluated at the unit group. -/
@[reducible] def IsIntegerCoeffRing.unitsModule {R : Type u} [CommRing R] [IsIntegerCoeffRing R]
    (L : Type u) [Field L] : Module R (Additive Lˣ) :=
  IsIntegerCoeffRing.additiveModule Lˣ

/-- The module structure of an integer coefficient ring on the additive group of a commutative
group.  The priority is low so that the canonical integral module structure keeps precedence
for `ℤ`. -/
instance (priority := low) integerCoeffAdditiveModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (M : Type u) [CommGroup M] : Module R (Additive M) :=
  IsIntegerCoeffRing.additiveModule M

/-- The module structure of an integer coefficient ring on the lifted integers.  The priority is
low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffULiftIntModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] : Module R (ULift.{u} ℤ) :=
  IsIntegerCoeffRing.uliftIntModule

/-- The module structure of an integer coefficient ring on a finite cyclic group of integers.
The priority is low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffZModModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (n : ℕ) : Module R (ZMod n) :=
  IsIntegerCoeffRing.zmodModule n

/-- The module structure of an integer coefficient ring on the additive unit group of a field.
The priority is low so that the canonical integral module structure keeps precedence for `ℤ`. -/
instance (priority := low) integerCoeffUnitsModule (R : Type u) [CommRing R]
    [IsIntegerCoeffRing R] (L : Type u) [Field L] : Module R (Additive Lˣ) :=
  IsIntegerCoeffRing.unitsModule L

/-- Read an integral linear map as a linear map over an integer coefficient ring.  Scalar
multiplication over such a ring is the integral one transported along the chosen isomorphism, so
the underlying map is unchanged. -/
def coeffIntLinearMap {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[ℤ] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact f.map_smul _ x

/-- Read an integral linear equivalence as a linear equivalence over an integer coefficient
ring. -/
def coeffIntLinearEquiv {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[ℤ] N) : M ≃ₗ[R] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact e.map_smul _ x

/-- Read an additive map as a linear map over an integer coefficient ring. -/
def coeffAddLinearMap {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →+ N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact map_zsmul f _ x

/-- Read an additive equivalence as a linear equivalence over an integer coefficient ring. -/
def coeffAddLinearEquiv {R : Type u} [CommRing R] [IsIntegerRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃+ N) : M ≃ₗ[R] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := by
    rw [smul_eq_intRingEquiv_zsmul (R := R), smul_eq_intRingEquiv_zsmul (R := R)]
    exact map_zsmul e _ x

end CoefficientUnits

end LocalFieldBasics

end
