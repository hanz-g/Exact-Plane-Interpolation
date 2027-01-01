import BiranIINativeWeightedLineKernel

/-! Cokernels of the actual closed native evaluation and actual finite
weighted tuple of closed evaluations, for one literal Over Spec k
structure. This is the exact native k-linear companion of the strict
kernel theorem, avoiding any scalar-action identification by dimension. -/
namespace BiranII.NativeGroundWeightedLineCokernel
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
theorem actual_native_ground_weighted_line_cokernel
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    Nonempty ((Γ(nativePushPullLine K.subschemeι M,⊤) ⧸ LinearMap.range
      (nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M))) ≃ₗ[k]
      ((∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) ⧸
        LinearMap.range (nativeGroundWeightedTupleEval k s J n M))) := by
  let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι M)
  let t := nativeGroundWeightedTupleEval k s J n M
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
  have hsq (x : Γ(M,⊤)) : e (g x) = t x :=
    actual_native_closed_line_evaluation_tuple_square K L hI hle hD M hM ⊤ x
  have hRange : (LinearMap.range g).map e.toLinearMap = LinearMap.range t := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(hsq x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨g x,⟨x,rfl⟩,hsq x⟩
  exact ⟨Submodule.Quotient.equiv (LinearMap.range g) (LinearMap.range t) e hRange⟩

end
end BiranII.NativeGroundWeightedLineCokernel
