import BiranIINativeClosedLineEvaluationCRT

/-! The finite active original mark roster, with its exact weighted
ideal (not a new centre), gives a tuple evaluation and a quotient
linear equivalence over the actual ambient structure coefficients.
Inactive labels are omitted by the literal Finset subtype; active
weight zero still denotes the empty closed subscheme. -/
namespace BiranII.NativeFiniteWeightedLineEvaluation
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeDisjointWeightedClosedLineCRT
open BiranII.NativeClosedLineEvaluationCRT
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_finite_weighted_line_ideal_inputs
    {X : Scheme.{u}} {ι : Type v} (s : Finset ι)
    (J : ι → X.IdealSheafData) (n : ι → ℕ) (K : X.IdealSheafData)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X))) :
    K = (⨅ a : s, J a.val ^ n a.val) ∧
      Pairwise (fun (a b : s) => J a.val ^ n a.val ⊔ J b.val ^ n b.val = ⊤) := by
  classical
  have hdis (a b : s) (hab : a ≠ b) :
      Disjoint ((J a.val).support : Set ↥X) ((J b.val).support : Set ↥X) :=
    hd (fun h => hab (Subtype.ext h))
  obtain ⟨hP,hD⟩ := actual_weighted_disjoint_power_ideal_product
    (fun a : s => J a.val) (fun a : s => n a.val) hdis
  have hprod : (∏ a : s, J a.val ^ n a.val) = ∏ a ∈ s, J a ^ n a := by
    exact Finset.prod_attach s (fun a => J a ^ n a)
  exact ⟨hK.trans ((hP.trans hprod).symm),hD⟩

def actualNativeFiniteWeightedLineEvaluationCokernel
    {X : Scheme.{u}} {ι : Type v} (s : Finset ι)
    (J : ι → X.IdealSheafData) (n : ι → ℕ) (K : X.IdealSheafData)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :=
  let L := fun a : s => J a.val ^ n a.val
  let h := actual_native_finite_weighted_line_ideal_inputs s J n K hK hd
  let hle : ∀ a, K ≤ L a := fun a => h.1.le.trans (iInf_le L a)
  nativeClosedLineEvaluationCokernelEquiv K L h.1 hle h.2 M hM ⊤

end
end BiranII.NativeFiniteWeightedLineEvaluation
