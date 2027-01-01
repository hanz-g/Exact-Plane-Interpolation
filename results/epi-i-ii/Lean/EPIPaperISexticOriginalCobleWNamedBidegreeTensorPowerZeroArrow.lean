import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPower

/-! The zero recursive equation for the chosen arrow on W, before evaluating sections. -/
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
theorem original_Coble_W_named_bidegree_tensor_power_zero_arrow
    (n : ℤ) (q : ℕ) :
    let A : (W K v).Modules := nativeSiteTensorPower (W K v) (Dn K v p_z n q) 0
    let B : (W K v).Modules := Dn K v p_z (((0:ℕ):ℤ)*n) (0*q)
    ((originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q 0).hom : A ⟶ B) =
      ((originalCobleWNamedBidegreeZeroFrameIso K v p_z ≪≫
        originalCobleWNamedBidegreeDegreeTransport K v p_z
          (by simp : (0:ℤ)=((0:ℕ):ℤ)*n) (by simp : 0=0*q)).hom : A ⟶ B) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
