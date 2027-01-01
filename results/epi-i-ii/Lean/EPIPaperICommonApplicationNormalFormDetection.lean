import EPIPaperIScalarCentredPoleSurvives

/-! The invertible change to old marked coordinates preserves every nonzero section. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)


theorem normalized_form_detects [Infinite K] (b c : K) (hb : b ≠ 0)
    (F : BinaryForm K d) (h : homogeneousRulingChange d b c 0 1 F = 0) : F = 0 := by
  apply Subtype.ext
  change F.val = 0
  apply MvPolynomial.funext
  intro x
  let u := (x 0-c*x 1)/b
  have k : ![b*u+c*x 1,x 1] = x := by
    funext i
    fin_cases i
    · change b*((x 0-c*x 1)/b)+c*x 1 = x 0
      rw [mul_div_cancel₀ _ hb,sub_add_cancel]
    · rfl
  have t := normalized_eval b c F u (x 1)
  rw [h,k] at t
  change eval ![u,x 1] (0 : MvPolynomial (Fin 2) K) = _ at t
  exact t.symm.trans ((map_zero _).trans (map_zero _).symm)

theorem oldCubic_ne_zero [CharZero K] {s : Γ((oldTwist K 3).obj,⊤)} (h : s ≠ 0) :
    oldCubic e s ≠ 0 := by
  intro t
  have r := normalized_form_detects _ _ (Marked.opens e).top _ t
  have a := Classical.choose_spec (binary_form_exists (d:=3) s)
  apply h
  exact a.symm.trans ((congrArg (fun v : BinaryForm K 3 => form v) r).trans
    (_root_.map_zero _))

end
end EPI.Incidence.Coble.TwoWeights.Applications
