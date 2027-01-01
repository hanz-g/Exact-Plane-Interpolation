import BiranIINativeWeightedLineKernel
import BiranIINativeWeightedLineDirectImage
import BiranIINativeIsoGroundGlobalSections

/-! Actual native H0 on the true selected vertical scheme: the same
weighted horizontal ideal, projected to the original finite weighted
closed marks on the same ground plane, computes the native kernel.
The result is independent of derived H1 or any dimension count. -/
namespace BiranII.NativeWeightedBlowupHZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeWeightedLineKernel BiranII.NativeWeightedLineDirectImage
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_blowup_hZero
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (H : X.IdealSheafData) (K : Y.IdealSheafData) (L : X.Modules)
    (eL : L ≅ siteTensor ((Scheme.Modules.pullback p).obj Q) H.sheaf)
    (eH : (Scheme.Modules.pushforward p).obj H.sheaf ≅ K.sheaf)
    {ι : Type v} (s : Finset ι) (J : ι → Y.IdealSheafData) (n : ι → ℕ)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥Y) ((J b).support : Set ↥Y))) :
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundWeightedTupleEval k s J n Q)) := by
  obtain ⟨eP⟩ := actual_native_weighted_line_direct_image p Q H K L hQ eL eH
  obtain ⟨eK,_⟩ := actual_native_finite_weighted_line_kernel k s J n K hK hd Q hQ
  let e0 := (nativeActualPushforwardGlobalSectionsEquiv k p L).symm
  let e1 := nativeActualModuleIsoGroundSections k eP
  exact ⟨e0.trans (e1.trans eK)⟩

end
end BiranII.NativeWeightedBlowupHZero
