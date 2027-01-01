import EPIPaperISexticOriginalCobleWNamedBidegreeZeroFrameIso

/-! Exact chosen structural zero-line unit generator value. This
specialization is independent of n,q, using the already verified actual
zero-frame comparison. No simplifier or power recursion is needed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_zero_frame_one_value
    (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    (originalCobleWNamedBidegreeZeroFrameIso K v p_z).hom.app U (1 : Γ(W K v,U)) =
      (F K v p_z 0 0).on i U hU :=
  (original_Coble_W_named_bidegree_zero_frame_readback K v p_z i U hU 1).trans (one_smul _ _)
end EPIPaperISexticProj.E0AlgebraicSpecialization
