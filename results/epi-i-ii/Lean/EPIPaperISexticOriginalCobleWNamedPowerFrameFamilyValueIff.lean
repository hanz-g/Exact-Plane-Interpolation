import EPIPaperISexticOriginalCobleWNamedPowerFrameFamily

/-! The family predicate is equivalent to the chosen map identity at each k. -/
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
theorem original_Coble_W_named_power_frame_family_value_iff
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) (k : ℕ) :
    nativeTensorPowerFrameReadback (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU) (k) ↔
      Scheme.Modules.Hom.app (X := W K v)
      (originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q (k)).hom U
      (nativeSiteTensorPowerPureSection (Dn K v p_z n q) U ((F K v p_z n q).on i U hU) (k)) =
      (F K v p_z (((k:ℕ):ℤ)*n) ((k)*q)).on i U hU :=
  nativeTensorPowerFrameReadback_iff (originalCobleWNamedPowerFrameFamily K v p_z n q i U hU) k

end EPIPaperISexticProj.E0AlgebraicSpecialization
