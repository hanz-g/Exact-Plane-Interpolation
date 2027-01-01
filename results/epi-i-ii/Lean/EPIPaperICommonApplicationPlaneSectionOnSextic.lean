import EPIPaperICommonApplicationSexticMarkPolynomials
import EPIActualNativeAdjointTopSection
import EPIPaperIActualOriginalMarkedSexticTwistGlobalIso
import EPIPaperICommonApplicationMarkedZeroIso
import EPIPaperISectionCurveImage

/-! Read the original plane coordinate as an actual section on the marked normalization -/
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

open EPI.ActualNativePulledFrameUnit
open SectionCurve (Oplus)
open Scheme.IdealSheafData
open ProjectiveMarks BlowCenter
variable {R : Type u} [CommRing R]
local notation "ν₀" => actualOriginalMarkedSexticToPlane K e

def frontPoly (R : Type u) [CommRing R] : graded R 2 1 :=
  ⟨MvPolynomial.X 0,lin R 0⟩

def frontIdeal (R : Type u) [CommRing R] : (space R 2).IdealSheafData :=
  (Oplus R 2 1).zeroIdealSheaf (form (frontPoly R))

theorem target_one :
    markedTargetCoordinateFrame K 0 1 ⊤ = form (frontPoly K) := by
  exact congrArg (fun f : graded K 2 1 => SectionCurve.form f)
    (show (⟨(MvPolynomial.X 0)^1, by rw [pow_one];exact lin K 0⟩ : graded K 2 1) =
      frontPoly K from Subtype.ext (pow_one _))

theorem source_one :
    markedOriginalSexticSourcePowerFrame K e 0 1 ⊤ = form (sexticForm e) := by
  exact congrArg (fun f : BinaryForm K 6 => SectionCurve.form f)
    (show (⟨(markedSexticForm K e 0)^1,by rw [pow_one];exact markedSexticForm_grade K e 0⟩ :
      BinaryForm K 6) = sexticForm e from Subtype.ext (pow_one _))

variable [CharZero K]

theorem pull_plane_section :
    pullVia ν₀ (markedSexticNativeTwistIso K e 1) (form (frontPoly K)) =
      form (sexticForm e) := by
  rw [← target_one,← source_one]
  exact (actual_native_adjoint_apply_top_section ν₀
    (markedSexticTwistGlobalMap K e 1) (markedTargetCoordinateFrame K 0 1 ⊤)).trans
    (markedSexticTwistGlobalMap_on_global_coordinate K e 0 1)

theorem pull_plane_ideal :
    (frontIdeal K).comap ν₀ = Hypersurface.ideal
      ((mem_homogeneousSubmodule _ _).mp (sexticForm e).property) := by
  have t := transported_cut (M:=Oplus K 2 1) (E:=Oplus K 1 6)
    ν₀ (markedSexticNativeTwistIso K e 1) (form (frontPoly K))
  exact t.symm.trans ((congrArg (Oplus K 1 6).zeroIdealSheaf (pull_plane_section e)).trans
    (SectionCurve.zero_ideal (sexticForm e)))

end
end EPI.Incidence.Coble.TwoWeights.Applications
