import EPIPaperICommonApplicationSexticMarkPolynomials
import EPIPaperIScalarComponentBaseChange

/-! Pull back the ratio of any two binary cuts of the same degree -/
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
local notation "axis" => actualOriginalPairZeroEndpointAxis
local notation "endB" => actualOriginalPairZeroBinaryEndpoint K e
open EPI.Incidence.Coble.NormalBase
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)
variable {X Y : Scheme.{u}} {I J : X.IdealSheafData} {D : TwoEnds K X Y (space K 1)}

theorem binary_transport (p : ∀ b, D.second b = endB b)
    (c : I.IsEffectiveCartier) (s : J.IsEffectiveCartier)
    (h : I.comap D.left = ⊤) (g : J.comap D.left = ⊤)
    {F G : BinaryForm K d}
    (f : Presents D.right I (binaryCut F)) (j : Presents D.right J (binaryCut G))
    {x y : Bool → K}
    (a : ∀ b, observed (endB b) (endpoint_patch e b) (binaryCut F)
      (inverseAxis (axis b) d) = x b)
    (k : ∀ b, observed (endB b) (endpoint_patch e b) (binaryCut G)
      (inverseAxis (axis b) d) = y b)
    (u : ∀ b, x b ≠ 0) :
    D.Transport (mk c.toInvertibleSheaf / mk s.toInvertibleSheaf) 1 (y/x) := by
  apply TwoEnds.Transport.swap
  refine TwoEnds.cuts (D:=D.swap) (a:=x) (b:=y) c s h g f j ?_ u
  intro b
  rw [show D.swap.first b = endB b from p b]
  exact ⟨_,endpoint_patch e b,inverseAxis (axis b) d,a b,k b⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
