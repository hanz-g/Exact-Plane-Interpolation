import BiranIINativeOldWeightedLineShift

/-! The actual old weighted line shifted by an actual included
ideal. All factors are named native modules on the same strict
surface; only object isomorphism is needed for the h⁰ formula. -/
namespace AuditBiranIINativeOldWeightedLineShiftLiteral
open BiranII.NativeOldWeightedLineShift
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeFrameTransport BiranII.NativeSiteTensorReassociation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem literal_actual_native_old_weighted_line_shift
    {Z S : Scheme.{u}} (j : S ⟶ Z) (D : S.Modules) (hD : HasNativeCofinalFrames D)
    (H W L : Z.IdealSheafData)
    (hH : RegularPrincipalAroundEveryPoint H) (hW : RegularPrincipalAroundEveryPoint W)
    (hL : L = H * W)
    (eW : (pullback j).obj W.sheaf ≅ (W.comap j).sheaf) :
    Nonempty (siteTensor (siteTensor D ((pullback j).obj H.sheaf)) (W.comap j).sheaf ≅
      siteTensor D ((pullback j).obj L.sheaf)) := actual_native_old_weighted_line_shift j D hD H W L hH hW hL eW
theorem literal_actual_native_labelled_weight_increment_product
    {ι : Type v} [Fintype ι] [DecidableEq ι] {Z : Scheme.{u}}
    (J : ι → Z.IdealSheafData) (n : ι → ℕ) (T : Finset ι) :
    (∏ i ∈ Finset.univ, J i ^ n i) * (∏ i ∈ T, J i) =
      ∏ i ∈ Finset.univ, J i ^ (n i + if i ∈ T then 1 else 0) :=
  actual_native_labelled_weight_increment_product J n T
end
end AuditBiranIINativeOldWeightedLineShiftLiteral
