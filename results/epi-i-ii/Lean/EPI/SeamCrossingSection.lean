import EPI.SeamCrossingCommon

/-! The unmarked rational crossing lifts to a closed section of the blown-up surface. -/
namespace EPI.Incidence.Coble.Crossing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
theorem unmarked (d : Separated (coordsOf v)) (h : Single v a b f g z) :
    Set.range (markedPoint z) ⊆ Set.range (outside (coordsOf v)).ι := by
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  change markedPoint z x ∉ ((centre (coordsOf v)).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  rintro ⟨i,t⟩
  have n : z ≠ coordsOf v i := h.cross.1 i
  obtain ⟨k,u⟩ := Function.ne_iff.mp n
  have l : Apart z (coordsOf v i) := ⟨k,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm u))⟩
  exact Set.disjoint_left.mp (ProjectiveMarks.disjoint l) (Set.mem_range_self _) t

variable (d : Separated (coordsOf v)) (h : Single v a b f g z)

def inside : SpecOf K ⟶ (outside (coordsOf v)).toScheme :=
  IsOpenImmersion.lift _ (markedPoint z) (unmarked d h)

theorem inside_plane : inside d h ≫ (outside (coordsOf v)).ι = markedPoint z :=
  IsOpenImmersion.lift_fac _ _ _

def sectionAt : SpecOf K ⟶ general v := inside d h ≫ plain (coordsOf v)

theorem section_down : sectionAt d h ≫ down (coordsOf v) = markedPoint z := by
  rw [sectionAt,Category.assoc,plain_down,inside_plane]

theorem section_family : sectionAt d h ≫ family (coordsOf v) = 𝟙 _ := by
  rw [BlowCenter.family,← Category.assoc,section_down,to_base]

instance section_closed : IsClosedImmersion (sectionAt d h) := by
  have : IsClosedImmersion (sectionAt d h ≫ down (coordsOf v)) := by
    rw [section_down]
    infer_instance
  exact IsClosedImmersion.of_comp _ (down (coordsOf v))

end
end EPI.Incidence.Coble.Crossing
