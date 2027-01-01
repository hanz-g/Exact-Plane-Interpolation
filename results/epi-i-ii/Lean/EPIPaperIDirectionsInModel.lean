import EPIPaperIAxisOverlap

/-! Equality of actual directions can be tested on the single-point model, for maps as well as topological points. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

def side := inside L i ≫ RadialChart.restriction L i
def edge (K : Type u) [Field K] (i : Fin 2) := zeroLine K ≫ RadialChart.chart K i

theorem side_model : side L i ≫ compare L = edge K i := by
  rw [side,Category.assoc,restriction_compare,← Category.assoc,inside_within,edge]

theorem side_up : side L i ≫ upstairs d L = patch d L i ≫ incl U j := by
  rw [side,Category.assoc,patch_incl,RadialChart.entry]

theorem point_eq (x y : SpecOf (Linear K)) :
    patch d L 0 x = patch d L 1 y ↔ edge K 0 x = edge K 1 y := by
  have a := (incl U j).isClosedEmbedding.injective.eq_iff
    (a:=patch d L 0 x) (b:=patch d L 1 y)
  rw [← a,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← side_up,← side_up,
    ← side_model L 0,← side_model L 1]
  simp only [Scheme.Hom.comp_apply]
  exact (upstairs d L).isOpenEmbedding.injective.eq_iff.trans
    (compare L).isOpenEmbedding.injective.eq_iff.symm

theorem key {Y : Scheme.{u}} (f g : Y ⟶ SpecOf (Linear K)) :
    f ≫ patch d L 0 = g ≫ patch d L 1 ↔ f ≫ edge K 0 = g ≫ edge K 1 := by
  rw [← cancel_mono (incl U j),Category.assoc,Category.assoc,← side_up,← side_up,
    ← side_model L 0,← side_model L 1,← Category.assoc f (side L 0),← Category.assoc g (side L 1),
    ← Category.assoc f (side L 0),← Category.assoc g (side L 1),cancel_mono,cancel_mono]

end
end EPI.Incidence.Coble.MarkLine
