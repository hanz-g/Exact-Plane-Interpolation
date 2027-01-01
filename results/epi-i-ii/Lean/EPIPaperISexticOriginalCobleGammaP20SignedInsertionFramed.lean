import EPIPaperISexticOriginalCobleGammaP20SignedInsertion
import EPIActualNativeSingleProductCommonCoefficient

/-! The actual signed P20^m multiplication has native frame data;
this file never brings the ideal-times product into elaboration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ProjSignedHomogeneousShift
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeFramedScalarData
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleGammaP20SignedInsertionFramedCoefficient (d m : ℕ)
    (U : (Proj (grade K)).Opens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U ≤ Proj.basicOpen (grade K) f) :
    NativeFramedCoefficient (originalCobleGammaP20PowerInsertion K d m) U
      ((originalCobleGammaJDegreeOneCoeff K U f hf hU)^m) :=
  framedCoefficient_of_section_readback
    (originalCobleGammaP20PowerInsertion K d m) U
    ((originalCobleGammaJDegreeOneCoeff K U f hf hU)^m)
    (signedNativeChartFrame (grade K) hf U hU (originalCobleGammaP20InDegree d m))
    (signedNativeChartFrame (grade K) hf U hU (originalCobleGammaP20OutDegree d))
    (epiThinChartGenerator (originalCobleGammaP20InDegree d m) f hf U hU)
    (epiThinChartGenerator (originalCobleGammaP20OutDegree d) f hf U hU)
    (signedNativeChartFrame_hom (grade K) hf U hU (originalCobleGammaP20InDegree d m))
    (signedNativeChartFrame_hom (grade K) hf U hU (originalCobleGammaP20OutDegree d))
    (original_Coble_Gamma_P20_power_insertion_on_degree_one_chart K d m U f hf hU)

end EPIPaperISexticProj.E0AlgebraicSpecialization
