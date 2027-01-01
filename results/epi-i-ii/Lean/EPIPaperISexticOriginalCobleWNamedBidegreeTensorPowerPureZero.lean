import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPowerZeroArrow
import EPIPaperISexticOriginalCobleWNamedBidegreeZeroFrameOne
import EPIActualNativeTensorPowerFrameRecursiveStep

/-! Exact same chosen named W power formula, one native typed step
without unfolding the whole signed-degree induction in this module.
The original W and every signed degree / actual smaller open remain. -/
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
theorem original_Coble_W_named_bidegree_tensor_power_pure_zero_readback
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    Scheme.Modules.Hom.app (X := W K v)
      (originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q 0).hom U
      (nativeSiteTensorPowerPureSection (Dn K v p_z n q) U ((F K v p_z n q).on i U hU) (0)) =
      (F K v p_z (((0 : ℕ):ℤ)*n) ((0)*q)).on i U hU := by
  let M := Dn K v p_z n q
  let A : (W K v).Modules := nativeSiteTensorPower (W K v) M 0
  let B : (W K v).Modules := Dn K v p_z (((0:ℕ):ℤ)*n) (0*q)
  let s := (F K v p_z n q).on i U hU
  let z := nativeSiteTensorPowerPureSection M U s 0
  let e₀ := originalCobleWNamedBidegreeZeroFrameIso K v p_z
  let hn : (0:ℤ)=((0:ℕ):ℤ)*n := by simp
  let hq : 0=0*q := by simp
  let d := originalCobleWNamedBidegreeDegreeTransport K v p_z hn hq
  have hArrow : ((originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q 0).hom : A ⟶ B) =
      ((e₀ ≪≫ d).hom : A ⟶ B) :=
    original_Coble_W_named_bidegree_tensor_power_zero_arrow K v p_z n q
  have hValue : Scheme.Modules.Hom.app (X := W K v) ((e₀ ≪≫ d).hom : A ⟶ B) U z =
      (F K v p_z (((0:ℕ):ℤ)*n) (0*q)).on i U hU :=
    actual_native_tensor_power_frame_zero_readback (M := M)
      e₀ d U s ((F K v p_z 0 0).on i U hU)
      ((F K v p_z (((0:ℕ):ℤ)*n) (0*q)).on i U hU)
      (original_Coble_W_named_bidegree_zero_frame_one_value K v p_z i U hU)
      (original_Coble_W_named_bidegree_degree_transport_readback K v p_z hn hq i U hU)
  exact (congrArg (fun f : A ⟶ B => Scheme.Modules.Hom.app (X := W K v) f U z) hArrow).trans hValue

end EPIPaperISexticProj.E0AlgebraicSpecialization
