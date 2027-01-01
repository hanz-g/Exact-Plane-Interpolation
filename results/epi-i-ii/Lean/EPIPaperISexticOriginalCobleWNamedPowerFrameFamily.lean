import EPIActualNativeTensorPowerFrameFamily
import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPower

/-! The family of lines, comparisons and frames indexed by k. No frame identity is assumed. -/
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
def originalCobleWNamedPowerFrameFamily
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    NativeTensorPowerFrameFamily (W K v) (Dn K v p_z n q) U
      ((F K v p_z n q).on i U hU) where
  line k := Dn K v p_z ((k:ℤ)*n) (k*q)
  comparison k := originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q k
  frame k := (F K v p_z ((k:ℤ)*n) (k*q)).on i U hU

end EPIPaperISexticProj.E0AlgebraicSpecialization
