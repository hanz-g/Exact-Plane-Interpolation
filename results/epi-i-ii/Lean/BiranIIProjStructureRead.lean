import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties

/-! Canonical chart restriction as a pullback along Spec(A_f)_0 -> Proj A. The square with the
structure morphism supplies degree-zero linearity. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
noncomputable section
universe u
variable {C : Type u} {σ : Type*} [CommRing C] [SetLike σ C] [AddSubgroupClass σ C]
    (G : ℕ → σ) [GradedRing G] (f : C) {m : ℕ} (hf : f ∈ G m) (hm : 0 < m)

def projStructureDegreeZero : G 0 →+* Γ(Proj G, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ (Proj.toSpecZero G).appTop).hom

def projChartStructureRead : Γ(Proj G, ⊤) →+* Away G f :=
  ((Proj.awayι G f hf hm).appTop ≫ (Scheme.ΓSpecIso _).hom).hom

theorem projChartStructureRead_degreeZero :
    (projChartStructureRead G f hf hm).comp (projStructureDegreeZero G) =
      algebraMap (G 0) (Away G f) := by
  let j := Proj.awayι G f hf hm
  let π := Proj.toSpecZero G
  let u := CommRingCat.ofHom (fromZeroRingHom G (Submonoid.powers f))
  have e : j ≫ π = Spec.map u := Proj.awayι_toSpecZero G f hf hm
  have g : (Scheme.ΓSpecIso _).inv ≫ π.appTop ≫ j.appTop ≫ (Scheme.ΓSpecIso _).hom = u := by
    rw [← Category.assoc π.appTop, ← Scheme.Hom.comp_appTop, e, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom g

end
end BiranII
