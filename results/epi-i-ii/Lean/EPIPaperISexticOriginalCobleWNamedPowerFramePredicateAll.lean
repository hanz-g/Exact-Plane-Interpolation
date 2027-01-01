import EPIPaperISexticOriginalCobleWNamedPowerFramePredicateZero
import EPIPaperISexticOriginalCobleWNamedPowerFramePredicateSucc

/-! Induction on k using the family predicate, its base case and its successor step. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors EPI.SchemeNativeCoverFrameCocycle
open EPI.ActualNativeRegularIdealTensorPower
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_power_frame_predicate_all
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) (k : ℕ) :
    nativeTensorPowerFrameReadback (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU) (k) :=
  nativeTensorPowerFrameReadback_all (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU)
    (original_Coble_W_named_power_frame_predicate_zero K v p_z n q i U hU)
    (fun j hj => original_Coble_W_named_power_frame_predicate_succ K v p_z n q i U hU j hj) k

end EPIPaperISexticProj.E0AlgebraicSpecialization
