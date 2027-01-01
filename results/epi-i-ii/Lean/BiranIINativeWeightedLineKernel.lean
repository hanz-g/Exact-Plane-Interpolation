import BiranIINativeGroundSectionsKernel
import BiranIINativeClosedIdealLineExact
import BiranIINativeWeightedLineEvaluationGround

/-! The actual finite weighted closed evaluation map is the simultaneous
tuple of literal adjunction units. Its kernel is the actual sections of
the named native ideal-tensored line, over the same ground morphism. -/
namespace BiranII.NativeWeightedLineKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeGroundSectionsKernel BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

def nativeGroundWeightedTupleEval (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] {ι : Type v}
    (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ) (M : X.Modules) :
    Γ(M,⊤) →ₗ[k] (∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) :=
  LinearMap.pi (fun a : s =>
    nativeActualGroundSectionsMap k (nativePushPullLineUnit (J a.val ^ n a.val).subschemeι M))

theorem actual_native_finite_weighted_line_kernel
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ e : Γ(siteTensor M K.sheaf,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundWeightedTupleEval k s J n M),
      ∀ x : Γ(siteTensor M K.sheaf,⊤), (e x).val = (nativeIdealLineMultiplication K M).app ⊤ x := by
  obtain ⟨hZ,hExact⟩ := actual_native_closed_ideal_line_shortExact K M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication K M)
    (nativePushPullLineUnit K.subschemeι M) hZ
  obtain ⟨e,he⟩ := actual_native_ground_sections_kernel k S hExact
  let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M)
  let t := nativeGroundWeightedTupleEval k s J n M
  let L := fun a : s => J a.val ^ n a.val
  obtain ⟨hI,hD⟩ := actual_native_finite_weighted_line_ideal_inputs s J n K hK hd
  let hle : ∀ a : s, K ≤ L a := fun a => hI.le.trans (iInf_le L a)
  let E := nativeClosedLineEvaluationCRTLinearEquiv K L hI hle hD M hM ⊤
  have hsq (x : Γ(M,⊤)) : E (g x) = t x :=
    actual_native_closed_line_evaluation_tuple_square K L hI hle hD M hM ⊤ x
  have hz (x : Γ(M,⊤)) : g x = 0 ↔ t x = 0 := by
    constructor
    · intro hx
      exact (hsq x).symm.trans ((congrArg E hx).trans (map_zero E))
    · intro hx
      apply E.injective
      exact (hsq x).trans (hx.trans (map_zero E).symm)
  let f : LinearMap.ker g →ₗ[k] LinearMap.ker t :=
    (LinearMap.ker g).subtype.codRestrict (LinearMap.ker t)
      (fun x => LinearMap.mem_ker.mpr ((hz x.val).mp (LinearMap.mem_ker.mp x.property)))
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker t => z.val) h
    · intro y
      let x : LinearMap.ker g := ⟨y.val, LinearMap.mem_ker.mpr
        ((hz y.val).mpr (LinearMap.mem_ker.mp y.property))⟩
      exact ⟨x,Subtype.ext rfl⟩
  let q := LinearEquiv.ofBijective f hf
  exact ⟨e.trans q,fun x => he x⟩

end
end BiranII.NativeWeightedLineKernel
