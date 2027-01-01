import EPIPaperIBlowupCover

/-! The displayed chart schemes are genuine opens of their blowups, with the correct structure maps. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

abbrev Square.section (q : Square S i) :=
  Spec.map q.strict.toCommRingCatIso.inv ≫ curveOpen S i

abbrev Square.patch (q : Square S i) :=
  Spec.map (RingEquiv.toCommRingCatIso (R:=Surface i S) (S:=SurfaceChart S i) q.ambient).inv ≫ surfaceOpen S i

theorem Square.section_range (q : Square S i) :
    q.section.opensRange = (curveOpen S i).opensRange :=
  Scheme.Hom.opensRange_comp_of_isIso _ _

theorem Square.patch_range (q : Square S i) :
    q.patch.opensRange = (surfaceOpen S i).opensRange :=
  Scheme.Hom.opensRange_comp_of_isIso _ _

theorem covers (p : Square S .old) (q : Square S .bridge) :
    p.section.opensRange ⊔ q.section.opensRange = ⊤ ∧
    p.patch.opensRange ⊔ q.patch.opensRange = ⊤ := by
  rw [p.section_range,q.section_range,p.patch_range,q.patch_range]
  exact ⟨curve_cover S,ambient_cover S⟩

theorem Square.patch_over (q : Square S i) :
    q.patch ≫ Proj.toSpecCoeff (reesAlgebra.grade (baseCentre S)) =
      Spec.map (CommRingCat.ofHom (onSurface S i)) := by
  unfold Square.patch surfaceOpen chartOpen
  rw [Category.assoc,affineBlowupι_toSpecCoeff,← Spec.map_comp]
  congr 1
  apply ConcreteCategory.hom_ext
  intro b
  exact q.ambient.symm_apply_eq.mpr (q.ambient_map b).symm

theorem Square.section_over (q : Square S i) :
    q.section ≫ Proj.toSpecCoeff (reesAlgebra.grade (curveCentre S)) ≫
        Spec.map (CommRingCat.ofHom (hypMap (whole S))) =
      Spec.map (CommRingCat.ofHom (over S i)) := by
  unfold Square.section curveOpen chartOpen
  rw [Category.assoc,← Category.assoc (affineBlowupι _ _),affineBlowupι_toSpecCoeff,
    ← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply ConcreteCategory.hom_ext
  intro b
  exact q.strict.symm_apply_eq.mpr (q.strict_map b).symm

end
end EPI.Incidence.Coble.ModifiedChart
