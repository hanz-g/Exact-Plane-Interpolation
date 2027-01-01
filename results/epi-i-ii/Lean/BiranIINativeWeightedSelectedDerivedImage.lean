import BiranIINativeHOneGlobalCokernel
import BiranIINativeWeightedSelectedGeometryCertificate
import BiranIINativeGenericPointLineFlasque

/-! Uses the actual selected marked blowdown, actual line and actual
native pushforward exactness certificate. The two actual generic-point
resolution rows have the same Γ cokernel over the SAME selected k.
The plane line's genuine quotient-section lift implies its derived H¹ vanishes.
No properness-implies-vanishing and no substitution by model dimensions. -/
namespace BiranII.NativeWeightedSelectedDerivedImage
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeGenericPointLineResolution BiranII.NativeGenericPointLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_selected_derived_image_HOne
    {k : Type u} [Field k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (p : B ⟶ E) (M : B.Modules) (Q : E.Modules) (I : E.IdealSheafData)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ)
    (h : NativeWeightedSelectedGeometry rB rE p M Q I s J n) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
    Nonempty (Cohomology M 1 ≃ₗ[k] Cohomology (siteTensor Q I.sheaf) 1) := by
  intro bOver eOver
  let _ : B.Over (Spec (CommRingCat.of k)) := bOver
  let _ : E.Over (Spec (CommRingCat.of k)) := eOver
  let _ : p.IsOver (Spec (CommRingCat.of k)) := ⟨h.overGround⟩
  let _ : IsIntegral B := h.integralSource
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M h.lineFrames
  let P := S.map (pushforward p)
  have hP : P.ShortExact := h.exactPushforward S hS ⟨Iso.refl M⟩
  have hB₂ : Subsingleton (Cohomology S.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₂
      (actual_native_generic_line_middle_isFlasque M)
  have hE₂ : Subsingleton (Cohomology P.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton P.X₂
      (actual_native_generic_line_pushed_middle_isFlasque p M)
  let eB := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS hB₂
  let eE := actualNativeHOneGlobalCokernelOfAcyclicMiddle k P hP hE₂
  let eP := actualNativePushforwardGlobalSectionsCokernel k p S.g
  obtain ⟨eImg⟩ := h.lineImage
  exact ⟨eB.symm.trans (eP.symm.trans (eE.trans
    (cohomologyBaseLinearEquivOfIso k eImg 1)))⟩

theorem actual_native_plane_quotient_lift_HOne_zero
    (k : Type u) [Field k] {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    [IsIntegral E] (Q : E.Modules) (hQ : HasNativeCofinalFrames Q)
    (hLift : NativeUniversalQuotientLift Q) : Subsingleton (Cohomology Q 1) := by
  let S := nativeGenericLineResolutionRow Q
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact Q hQ
  have h₂ : Subsingleton (Cohomology S.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton S.X₂ (actual_native_generic_line_middle_isFlasque Q)
  have hSur : Function.Surjective (nativeActualGroundSectionsMap k S.g) :=
    hLift S.f S.g S.zero hS
  let f := nativeActualGroundSectionsMap k S.g
  let e := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS h₂
  have hZero (x : Γ(S.X₃,⊤) ⧸ LinearMap.range f) : x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) x
    exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mpr
      (LinearMap.mem_range.mpr (hSur y))
  exact ⟨fun a b => e.symm.injective ((hZero (e.symm a)).trans (hZero (e.symm b)).symm)⟩

end
end BiranII.NativeWeightedSelectedDerivedImage
