import BiranIINativeWeightedLineKernel

/-! Preserve the target isomorphism on the ground field and its
evaluation square before passing to the kernel or cokernel. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation BiranII.NativeWeightedLineKernel
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem ground_tuple_square
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ e : Γ(nativePushPullLine K.subschemeι M,⊤) ≃ₗ[k]
        (∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)),
      ∀ x, e (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M) x) =
        nativeGroundWeightedTupleEval k s J n M x := by
  let L := fun a : s => J a.val ^ n a.val
  obtain ⟨hI,hD⟩ := actual_native_finite_weighted_line_ideal_inputs s J n K hK hd
  let hle : ∀ a : s, K ≤ L a := fun a => hI.le.trans (iInf_le L a)
  let E := nativeClosedLineEvaluationCRTLinearEquiv K L hI hle hD M hM ⊤
  let e : Γ(nativePushPullLine K.subschemeι M,⊤) ≃ₗ[k]
      (∀ a : s, Γ(nativePushPullLine (L a).subschemeι M,⊤)) := {
    toEquiv := E.toEquiv
    map_add' := E.map_add
    map_smul' := by
      intro c x
      change E (c • x) = c • E x
      rw [base_smul_globalSections]
      funext a
      change (E ((baseRingToGlobalSections k X c) • x)) a = c • (E x) a
      rw [base_smul_globalSections]
      exact congrArg (fun y => y a) (E.map_smul (baseRingToGlobalSections k X c) x) }
  exact ⟨e,actual_native_closed_line_evaluation_tuple_square K L hI hle hD M hM ⊤⟩

end
end EPI.ActualNormalConnecting
