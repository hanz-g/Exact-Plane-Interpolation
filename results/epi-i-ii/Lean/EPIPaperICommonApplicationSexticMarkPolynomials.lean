import EPIPaperICommonApplicationSexticCutRead
import EPIEllipticMarkedCubicReflectedCharacters

/-! The marked quadratic and plane sextic use the same local generator in each degree -/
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
local notation "Pv" => actualOriginalNativePlaneEndpointValue K e
local notation "Qv" => actualOriginalNativeFinitePairEndpointValue K e
def pairForm (i : Fin 9) : BinaryForm K 2 :=
  ⟨actualOriginalMarkedPairForm K e (indexOf i),
    (mem_homogeneousSubmodule _ _).mpr (pair_deg (point e) _)⟩

def sexticForm : BinaryForm K 6 :=
  ⟨markedSexticForm K e 0,markedSexticForm_grade K e 0⟩

theorem read_mark_quadratic (b : Bool) (i : Fin 9) :
    observed (endB b) (endpoint_patch e b) (binaryCut (pairForm e i))
      (inverseAxis (axis b) 2) = Qv b i :=
  (read_binary_cut e b (pairForm e i)).trans
    (actual_original_pair_zero_endpoint_dehom_eval K e b (pairForm e i).val).symm

theorem read_plane_sextic (b : Bool) :
    observed (endB b) (endpoint_patch e b) (binaryCut (sexticForm e))
      (inverseAxis (axis b) 6) = Pv b :=
  (read_binary_cut e b (sexticForm e)).trans
    (actual_original_pair_zero_endpoint_dehom_eval K e b (sexticForm e).val).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
