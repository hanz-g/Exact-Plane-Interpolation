import EPI.SeamCrossingIdeal

/-! A closed immersion cutting out the sum of two ideal sheaves presents their categorical fibre product. -/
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
variable {X Z : Scheme.{u}}

theorem meet_square (I J : X.IdealSheafData) (s : Z ⟶ X) [IsClosedImmersion s]
    (h : I ⊔ J = s.ker) :
    ∃ (l : Z ⟶ I.subscheme) (r : Z ⟶ J.subscheme),
      l ≫ I.subschemeι = s ∧ r ≫ J.subschemeι = s ∧ IsPullback l r I.subschemeι J.subschemeι := by
  have left : I.subschemeι.ker ≤ s.ker := by rw [ker_subschemeι,← h];exact le_sup_left
  have right : J.subschemeι.ker ≤ s.ker := by rw [ker_subschemeι,← h];exact le_sup_right
  let l := IsClosedImmersion.lift I.subschemeι s left
  let r := IsClosedImmersion.lift J.subschemeι s right
  have a : l ≫ I.subschemeι = s := IsClosedImmersion.lift_fac _ _ _
  have b : r ≫ J.subschemeι = s := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (l ≫ I.subschemeι) := by rw [a];infer_instance
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l I.subschemeι
  refine ⟨l,r,a,b,isPullback_of_isClosedImmersion _ _ _ _ (a.trans b.symm) ?_⟩
  have t := pull_kernel (𝟙 _) I.subschemeι
  rw [Category.id_comp,ker_subschemeι,Scheme.Hom.ker_eq_bot_of_isIso] at t
  rw [← pull_kernel l I.subschemeι,a,← h,comap_sup,t,ker_subschemeι]
  simp

end
end EPI.Incidence.Coble.Crossing
