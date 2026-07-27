import Otriangle.LFB.Extension.UnramifiedLayer

/-!
# Global instances for canonical unramified layers

This file registers the local-field structures of every canonical unramified layer once, using
the corresponding projections of `canonicalUnramifiedLayer_package`.  Importers can consequently
use the literal layers without rebuilding package-specific local instance towers.

## Main results

* `LocalFieldBasics.canonicalLayerValuativeRel`: the valuation relation on a canonical layer.
* `LocalFieldBasics.canonicalLayerLocalField`: its nonarchimedean local-field structure.
* `LocalFieldBasics.canonicalLayerValuativeExtension`: compatibility with the base valuation.
-/

noncomputable section

namespace LocalFieldBasics

/-- The packaged valuation relation, globally registered for each canonical unramified layer. -/
noncomputable instance canonicalLayerValuativeRel
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    ValuativeRel ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).valuativeRel

/-- The packaged topology, globally registered for each canonical unramified layer. -/
noncomputable instance canonicalLayerTopologicalSpace
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    TopologicalSpace ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).topologicalSpace

/-- The packaged local-field structure, globally registered for each canonical unramified layer. -/
noncomputable instance canonicalLayerLocalField
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    IsNonarchimedeanLocalField
      ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).localField

/-- Canonical layers are finite-dimensional over the base field. -/
noncomputable instance canonicalLayerFiniteDimensional
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    FiniteDimensional k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).finiteDimensional

/-- Canonical layers are Galois over the base field. -/
noncomputable instance canonicalLayerIsGalois
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    IsGalois k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).isGalois

/-- The valuation of a canonical layer extends the valuation of the base field. -/
noncomputable instance canonicalLayerValuativeExtension
    {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : CanonicalUnramifiedDegree) :
    ValuativeExtension k ↥(canonicalUnramifiedLayer (k := k) n.val) :=
  (canonicalUnramifiedLayer_package (k := k) n).valuativeExtension

set_option allowUnsafeReducibility true in
attribute [irreducible] canonicalUnramifiedLayer

end LocalFieldBasics
