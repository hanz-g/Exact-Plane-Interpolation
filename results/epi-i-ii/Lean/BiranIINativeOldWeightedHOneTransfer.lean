import BiranIINativeHOneGlobalCokernel
import BiranIINativeGenericPointLineFlasque
import BiranIINativeClosedIdealLineExact
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Actual weighted old-line H¹ transport: only the genuine generic-point
resolution row has to stay short exact under the actual pushforward.
Unlike the selected plane certificate this does not require H¹(D₀)=0.
The second theorem derives finite H¹ of the genuine weighted base line
from finite H⁰ of the actual thick-mark quotient and finite H¹ of D₀. -/
namespace BiranII.NativeOldWeightedHOneTransfer
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeGenericPointLineResolution BiranII.NativeGenericPointLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_generic_resolution_HOne_pushforward
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (N : Y.Modules) (hM : HasNativeCofinalFrames M)
    (hP : ((nativeGenericLineResolutionRow M).map (pushforward p)).ShortExact)
    (eImg : (pushforward p).obj M ≅ N) :
    Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology N 1) := by
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  let P := S.map (pushforward p)
  have hB₂ : Subsingleton (Cohomology S.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₂
      (actual_native_generic_line_middle_isFlasque M)
  have hE₂ : Subsingleton (Cohomology P.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton P.X₂
      (actual_native_generic_line_pushed_middle_isFlasque p M)
  let eB := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS hB₂
  let eE := actualNativeHOneGlobalCokernelOfAcyclicMiddle k P hP hE₂
  let eP := actualNativePushforwardGlobalSectionsCokernel k p S.g
  exact ⟨eB.symm.trans (eP.symm.trans (eE.trans
    (cohomologyBaseLinearEquivOfIso k eImg 1)))⟩

theorem actual_native_closed_weighted_line_HOne_finite
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (K : Y.IdealSheafData) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hJet : Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤))
    (hOld : FiniteDimensional k (Cohomology D₀ 1)) :
    FiniteDimensional k (Cohomology (siteTensor D₀ K.sheaf) 1) := by
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K D₀ hD₀
  let S := ShortComplex.mk (nativeIdealLineMultiplication K D₀)
    (nativePushPullLineUnit K.subschemeι D₀) hz
  let _ : Module.Finite k Γ(S.X₃,⊤) := hJet
  let _ : Module.Finite k (Cohomology S.X₃ 0) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Y S.X₃).symm
  let _ : Module.Finite k (Cohomology S.X₂ 1) := hOld
  exact finite_cohomology_X₁ k Y hS 0 1 rfl

end
end BiranII.NativeOldWeightedHOneTransfer
