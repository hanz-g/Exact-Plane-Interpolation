import BiranIINativeClosedImmersionCohomology
import BiranIINativeAttachingBinaryHOneZero
import BiranIINativeClosedLineDiagram

/-! The actual selected intersection carries the exact original pulled
attaching twist. The one all-degree actual closed-immersion provider and
module iso give vanishing for its native push-pull line on the union.
The geometry/line comparisons are supplied by the original fixed-seam
provider, never by a choice made only from dimensions. -/
namespace BiranII.NativeCentralAttachingSeamHOneZero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeClosedLineDiagram BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveForms
open BiranII.NativeStandardProjectivePlaneIntegral BiranII.NativeAttachingBinaryHOneZero
open BiranII.NativeClosedImmersionCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_central_attaching_seam_pushpull_HOne_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (I J : X.IdealSheafData) (M : X.Modules) (_hM : HasNativeCofinalFrames M) (n : ℕ)
    (e : (I ⊔ J).subscheme ≅ Proj (attachingGrading k))
    (hGround : e.hom ≫ Proj.toSpecCoeff (R := k) (attachingGrading k) =
      (I ⊔ J).subschemeι ≫ rX)
    (eLine : (pullback (I ⊔ J).subschemeι).obj M ≅
      (pullback e.hom).obj (Proj.twistingSheaf (attachingGrading k) (n:ℤ))) :
    Subsingleton (Cohomology (nativePushPullLine (I ⊔ J).subschemeι M) 1) := by
  let P := Proj (attachingGrading k)
  let T := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  let R := (I ⊔ J).subscheme
  let j := (I ⊔ J).subschemeι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
  let _ : R.Over (Spec (CommRingCat.of k)) := ⟨j ≫ rX⟩
  let _ : j.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let B := (pullback e.hom).obj T
  let u := nativeCohomologyPushforwardBaseLinearEquiv j k ((pullback j).obj M) 1
  let v := cohomologyBaseLinearEquivOfIso k eLine 1
  let w := nativeCohomologyPushforwardBaseLinearEquiv e.hom k B 1
  let t := cohomologyBaseLinearEquivOfIso k (nativeActualIsoPushPullUnit e T) 1
  let F := u.trans (v.trans (w.symm.trans t.symm))
  let hP : Subsingleton (Cohomology T 1) := actual_native_attaching_binary_HOne_zero k n
  exact ⟨fun a b => F.injective (hP.elim _ _)⟩

end
end BiranII.NativeCentralAttachingSeamHOneZero
