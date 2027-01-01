import EPIPaperICommonApplicationSexticMarkPolynomials

/-! Row four and row fifteen give the binary equation with the required two evaluations -/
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

open EPI.Elliptic.MarkedCubic (oldJet)

open EPI.Incidence.Coble.SlowContacts (endVector)


open EPI.Incidence.Marked (opens)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

open EPI.Incidence.Coble.FirstNormalNativeLine
open HomogeneousLocalization
open EPI.Incidence.Coble.FastCurve (indexOf)
open EPI.Incidence.Coble.NormalBase
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)

open EPI.Incidence.Marked (point_solves contact orbit_eq)
open EPI.Elliptic.MarkedCubic (bridgeValue bridge_values)
local notation "λ₁" => NormalBase.line (point e)
local notation "r₀" => indexOf 0
local notation "r₂" => indexOf 2
def auxiliaryForm : BinaryForm K 2 :=
  ⟨λ₁ r₀ false * λ₁ r₂ false,(mem_homogeneousSubmodule _ _).mpr
    ((linear_vanish _).mul (linear_vanish _))⟩

theorem auxiliaryForm_ne : (auxiliaryForm e).val ≠ 0 :=
  mul_ne_zero (line_prime ..).ne_zero (line_prime ..).ne_zero

theorem auxiliaryForm_value (b : Bool) :
    MvPolynomial.eval (Image.branch (point e) (none,b)) (auxiliaryForm e).val =
      bridgeValue e b := by
  change MvPolynomial.eval _ (λ₁ r₀ false * λ₁ r₂ false) = _
  rw [map_mul,NormalBase.line,NormalBase.line,Image.vanishing,Image.vanishing,
    param,param,FastCurve.ordered_index,FastCurve.ordered_index]
  cases b
  · rw [(bridge_values e).1]
    change (0*1 - 1*contact (point e) 4)*(0*1-1*contact (point e) 15) = 2
    simp only [zero_mul,one_mul,zero_sub,neg_mul_neg]
    exact orbit_eq (point_solves e) 4
  · rw [(bridge_values e).2]
    change (1*1 - 0*contact (point e) 4)*(1*1-0*contact (point e) 15) = 1
    simp

end
end EPI.Incidence.Coble.TwoWeights.Applications
