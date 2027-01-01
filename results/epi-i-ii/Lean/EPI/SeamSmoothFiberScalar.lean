import EPI.SeamSmoothFiberSmooth

/-! Normalization by a nonzero scalar preserves the entire closed subscheme in every degree. -/
namespace EPI.Incidence.Coble.SmoothFiber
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
variable {K : Type u} [Field K] {P : H 3 K} {n : ℕ}
variable {v : Ten → K × K} {F : Bin K} {a : Div}
variable {i : Patch} {z : Fin 2 → K}
theorem scale_form (c : K) (n : ℕ) (F : Bin K) :
    ValuedArc.form n (c • F) = C c * ValuedArc.form n F := by
  have q := CenterMeet.form_step 0 F c n
  rw [zero_add,CenterMeet.form_empty,zero_add,mul_comm F,mul_comm _ (C c)] at q
  rw [smul_eq_C_mul]
  exact q

theorem scale_member {c : K} (a : c ≠ 0) (n : ℕ) (F : Bin K) :
    FiberEquation.member n (c • F) = FiberEquation.member n F := by
  symm
  unfold FiberEquation.member
  apply Hypersurface.unique
  intro k
  rw [Hypersurface.restrict,Hypersurface.localIdeal,Hypersurface.localIdeal,
    scale_form,Hypersurface.equation,Hypersurface.equation,map_mul]
  exact Hypersurface.same (((isUnit_iff_ne_zero.mpr a).map MvPolynomial.C).map
    (ProjCoordinates.dehom K k).toRingHom) rfl

theorem scale_curve (v : Ten → K × K) {c : K} (a : c ≠ 0) (n : ℕ) (F : Bin K) :
    FiberEquation.curve v n (c • F) = FiberEquation.curve v n F :=
  congrArg (StrictCurve.transform (coordsOf v)) (scale_member a n F)

theorem proper_curve (v : Ten → K × K) (n : ℕ) (F : Bin K) :
    IsProper ((FiberEquation.curve v n F).subschemeι ≫ family (coordsOf v)) :=
  StrictCurve.proper _ _

end
end EPI.Incidence.Coble.SmoothFiber
