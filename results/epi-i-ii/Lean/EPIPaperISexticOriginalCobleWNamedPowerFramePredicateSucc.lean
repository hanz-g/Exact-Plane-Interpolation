import EPIPaperISexticOriginalCobleWNamedPowerFrameFamilyValueIff
import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPowerPureSucc

/-! The successor step for the family predicate follows from the successor frame identity. -/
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
theorem original_Coble_W_named_power_frame_predicate_succ
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) (k : ℕ)
    (hk : nativeTensorPowerFrameReadback (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU) (k)) :
    nativeTensorPowerFrameReadback (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU) (k+1) :=
  (original_Coble_W_named_power_frame_family_value_iff K v p_z n q i U hU (k+1)).2
    (original_Coble_W_named_bidegree_tensor_power_pure_succ_readback K v p_z n q i U hU k
      ((original_Coble_W_named_power_frame_family_value_iff K v p_z n q i U hU k).1 hk))

end EPIPaperISexticProj.E0AlgebraicSpecialization
