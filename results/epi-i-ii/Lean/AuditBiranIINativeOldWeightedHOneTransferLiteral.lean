import BiranIINativeOldWeightedHOneTransfer
namespace BiranII.NativeOldWeightedHOneTransfer.Literal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeGenericPointLineResolution BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_native_generic_resolution_HOne_pushforward
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (N : Y.Modules) (hM : HasNativeCofinalFrames M)
    (hP : ((nativeGenericLineResolutionRow M).map (pushforward p)).ShortExact)
    (eImg : (pushforward p).obj M ≅ N) :
    Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology N 1) :=
  BiranII.NativeOldWeightedHOneTransfer.actual_native_generic_resolution_HOne_pushforward k p M N hM hP eImg

theorem literal_actual_native_closed_weighted_line_HOne_finite
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (K : Y.IdealSheafData) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hJet : Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤))
    (hOld : FiniteDimensional k (Cohomology D₀ 1)) :
    FiniteDimensional k (Cohomology (siteTensor D₀ K.sheaf) 1) :=
  BiranII.NativeOldWeightedHOneTransfer.actual_native_closed_weighted_line_HOne_finite k K D₀ hD₀ hJet hOld
end
end BiranII.NativeOldWeightedHOneTransfer.Literal
