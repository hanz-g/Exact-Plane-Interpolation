import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPowerSuccArrow
import EPIPaperISexticOriginalCobleWNamedBidegreeTensorPureOne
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
theorem original_Coble_W_named_bidegree_tensor_power_pure_succ_readback
    (n : ℤ) (q : ℕ) (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) (k : ℕ)
    (ih :
    Scheme.Modules.Hom.app (X := W K v)
      (originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q (k)).hom U
      (nativeSiteTensorPowerPureSection (Dn K v p_z n q) U ((F K v p_z n q).on i U hU) (k)) =
      (F K v p_z (((k : ℕ):ℤ)*n) ((k)*q)).on i U hU) :
    Scheme.Modules.Hom.app (X := W K v)
      (originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q (k+1)).hom U
      (nativeSiteTensorPowerPureSection (Dn K v p_z n q) U ((F K v p_z n q).on i U hU) (k+1)) =
      (F K v p_z (((k+1 : ℕ):ℤ)*n) ((k+1)*q)).on i U hU := by
  let M := Dn K v p_z n q
  let A : (W K v).Modules := nativeSiteTensorPower (W K v) M (k+1)
  let B : (W K v).Modules := Dn K v p_z (((k+1:ℕ):ℤ)*n) ((k+1)*q)
  let Dk := Dn K v p_z ((k:ℤ)*n) (k*q)
  let s := (F K v p_z n q).on i U hU
  let t := (F K v p_z ((k:ℤ)*n) (k*q)).on i U hU
  let w := (F K v p_z ((k:ℤ)*n+n) (k*q+q)).on i U hU
  let z := (F K v p_z (((k+1:ℕ):ℤ)*n) ((k+1)*q)).on i U hU
  let u := nativeSiteTensorPowerPureSection M U s (k+1)
  let e := originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q k
  let eL : A ≅ siteTensor Dk M :=
    TauCeti.SheafOfModules.tensorProductCongrLeft (W K v).sheaf (N := M) e
  let eA := originalCobleWNamedBidegreeTensorIso K v p_z ((k:ℤ)*n) (k*q) n q
  let hn : (k:ℤ)*n+n=(((k+1:ℕ):ℤ)*n) := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  let hq : k*q+q=(k+1)*q := (Nat.succ_mul k q).symm
  let d := originalCobleWNamedBidegreeDegreeTransport K v p_z hn hq
  have hArrow : ((originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q (k+1)).hom : A ⟶ B) =
      ((eL ≪≫ eA ≪≫ d).hom : A ⟶ B) :=
    original_Coble_W_named_bidegree_tensor_power_succ_arrow K v p_z n q k
  have hValue : Scheme.Modules.Hom.app (X := W K v) ((eL ≪≫ eA ≪≫ d).hom : A ⟶ B) U u = z :=
    actual_native_tensor_power_frame_succ_readback k e eA d U s t w z ih
      (original_Coble_W_named_bidegree_tensor_pure_one_value K v p_z ((k:ℤ)*n) (k*q) n q i U hU)
      (original_Coble_W_named_bidegree_degree_transport_readback K v p_z hn hq i U hU)
  exact (congrArg (fun f : A ⟶ B => Scheme.Modules.Hom.app (X := W K v) f U u) hArrow).trans hValue

end EPIPaperISexticProj.E0AlgebraicSpecialization
