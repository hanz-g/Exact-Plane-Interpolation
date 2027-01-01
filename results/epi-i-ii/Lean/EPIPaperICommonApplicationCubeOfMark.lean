import EPIPaperICommonApplicationHomogeneousIdealPower
import EPIPaperICommonApplicationSexticPairComparison

/-! The reference pair cubed and the plane section have the same binary degree -/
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

open Hypersurface (principal ideal)
open SectionCurve (Oplus)
open Scheme.IdealSheafData
open ProjectiveMarks BlowCenter
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)
local notation "Qv" => actualOriginalNativeFinitePairEndpointValue K e

def pairCube (i : Fin 9) : BinaryForm K 6 :=
  ⟨(pairForm e i).val ^ 3, (mem_homogeneousSubmodule _ _).mpr
    ((pair_deg (point e) (indexOf i)).pow 3)⟩

theorem read_pair_cube (b : Bool) (i : Fin 9) :
    observed (endB b) (endpoint_patch e b) (binaryCut (pairCube e i))
      (inverseAxis (axis b) 6) = Qv b i ^ 3 := by
  rw [read_binary_cut]
  change eval (Image.branch (point e) (none,b)) ((pairForm e i).val ^ 3) = _
  rw [map_pow]
  exact congrArg (· ^ 3)
    (actual_original_pair_zero_endpoint_dehom_eval K e b (pairForm e i).val).symm

theorem cube_ideal (i : Fin 9) :
    actualOriginalMarkedPairIdeal K e (indexOf i) ^ 3 =
      Hypersurface.ideal ((mem_homogeneousSubmodule _ _).mp (pairCube e i).property) :=
  ideal_power (pair_deg (point e) (indexOf i)) 3
    ((mem_homogeneousSubmodule _ _).mp (pairCube e i).property)

theorem sextic_nonzero : (sexticForm e).val ≠ 0 := by
  have h := plane_value_ne e false
  rw [← read_plane_sextic,read_binary_cut] at h
  intro hz
  exact h (by rw [hz,map_zero])

end
end EPI.Incidence.Coble.TwoWeights.Applications
