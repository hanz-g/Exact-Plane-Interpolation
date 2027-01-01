import BiranIINativeWeightedBlowupHZero
import BiranIINativeLinearKernelCokernelSquare

/-! The actual weighted Γ-kernel comparison with its map-level
readback, for the given direct-image iso (the SAME eD used by the
actual seam trace). No second independent choice of direct image. -/
namespace BiranII.NativeGroundWeightedJetKernelForImage
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeWeightedLineKernel BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativeLinearKernelCokernelSquare
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_ground_weighted_jet_kernel_for_image
    (k : Type u) [Field k] {B E : Scheme.{u}}
    [B.Over (Spec (CommRingCat.of k))] [E.Over (Spec (CommRingCat.of k))]
    (b : B ⟶ E) [b.IsOver (Spec (CommRingCat.of k))]
    (Q : E.Modules) (L : B.Modules) (K : E.IdealSheafData) (hQ : HasNativeCofinalFrames Q)
    (eD : (pushforward b).obj L ≅ siteTensor Q K.sheaf)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ) (p : ι → k × k)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥E) ((J b).support : Set ↥E)))
    (d : ℕ)
    (eSource : Lower k (d+1) ≃ₗ[k] Γ(Q,⊤))
    (eTarget : (∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι Q,⊤))
      ≃ₗ[k] Targets k (fun a : s => n a.val))
    (hSquare : ∀ c : Lower k (d+1),
      eTarget (nativeGroundWeightedTupleEval k s J n Q (eSource c)) =
        atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1) c) :
    ∃ eB : Γ(L,⊤) ≃ₗ[k] LinearMap.ker
        (atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1)),
      ∀ t : Γ(L,⊤),
        (nativeIdealLineMultiplication K Q).app ⊤ (eD.hom.app ⊤ t) = eSource (eB t).val := by
  obtain ⟨eK,hKval⟩ := actual_native_finite_weighted_line_kernel k s J n K hK hd Q hQ
  let f := atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1)
  let g := nativeGroundWeightedTupleEval k s J n Q
  have h (c : Lower k (d+1)) : eTarget.symm (f c) = g (eSource c) := by
    rw [← hSquare c,eTarget.symm_apply_apply]
  let eF := nativeLinearKernelEquivOfSquare f g eSource eTarget.symm h
  let e0 := (nativeActualPushforwardGlobalSectionsEquiv k b L).symm
  let e1 := nativeActualModuleIsoGroundSections k eD
  let eB := e0.trans (e1.trans (eK.trans eF.symm))
  refine ⟨eB,?_⟩
  intro t
  let u : Γ(siteTensor Q K.sheaf,⊤) := eD.hom.app ⊤ t
  have hF : eF (eB t) = eK u := eF.apply_symm_apply (eK u)
  have hv := actual_native_linear_kernel_square f g eSource eTarget.symm h (eB t)
  exact (hKval u).symm.trans ((congrArg Subtype.val hF).symm.trans hv)

end
end BiranII.NativeGroundWeightedJetKernelForImage
