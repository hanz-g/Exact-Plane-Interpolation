import BiranIINativeWeightedSelectedDerivedImage

/-! The original selected weighted line's actual derived H¹, identified
with the cokernel of the genuine closed weighted evaluation arrow on its
selected plane. The selected field comes only from the actual rB,rE.
The proof first transports across the exact p_* comparison, then uses
the actual closed ideal-line native row and the genuine plane vanishing. -/
namespace BiranII.NativeWeightedSelectedDerivedCokernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeWeightedSelectedDerivedImage
open BiranII.NativeHOneGlobalCokernel BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedIdealLineExact BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_selected_derived_HOne_closed_evaluation_cokernel
    {k : Type u} [Field k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (p : B ⟶ E) (M : B.Modules) (Q : E.Modules) (I : E.IdealSheafData)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ)
    (h : NativeWeightedSelectedGeometry rB rE p M Q I s J n) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
    Nonempty (Cohomology M 1 ≃ₗ[k]
      (Γ(nativePushPullLine I.subschemeι Q,⊤) ⧸ LinearMap.range
        (nativeActualGroundSectionsMap k (nativePushPullLineUnit I.subschemeι Q)))) := by
  intro bOver eOver
  let _ : B.Over (Spec (CommRingCat.of k)) := bOver
  let _ : E.Over (Spec (CommRingCat.of k)) := eOver
  let _ : IsIntegral E := h.integralPlane
  obtain ⟨eB⟩ := actual_native_weighted_selected_derived_image_HOne rB rE p M Q I s J n h
  have hQ : Subsingleton (Cohomology Q 1) :=
    actual_native_plane_quotient_lift_HOne_zero k Q h.planeFrames h.planeQuotientLift
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact I Q h.planeFrames
  let S := ShortComplex.mk (nativeIdealLineMultiplication I Q)
    (nativePushPullLineUnit I.subschemeι Q) hz
  let e := actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS hQ
  exact ⟨eB.trans e.symm⟩

end
end BiranII.NativeWeightedSelectedDerivedCokernel
