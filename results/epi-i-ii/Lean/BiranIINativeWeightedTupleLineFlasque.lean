import BiranIINativeFiniteWeightedLineEvaluation
import Mathlib.Topology.Sheaves.Flasque

/-! Flasqueness of the true weighted closed union line. Use the already
checked native CRT on EVERY open, not just the top-section dimension:
lift each actual thick component restriction and glue the tuple back
through the same native closed restriction equivalence. -/
namespace BiranII.NativeWeightedTupleLineFlasque
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_tuple_line_isFlasque
    {X : Scheme.{u}} {ι : Type v} (s : Finset ι)
    (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hEach : ∀ a : s, (nativePushPullLine (J a.val ^ n a.val).subschemeι M).presheaf.IsFlasque) :
    (nativePushPullLine K.subschemeι M).presheaf.IsFlasque := by
  classical
  let L := fun a : s => J a.val ^ n a.val
  obtain ⟨hI,hD⟩ := actual_native_finite_weighted_line_ideal_inputs s J n K hK hd
  let hle : ∀ a : s, K ≤ L a := fun a => hI.le.trans (iInf_le L a)
  constructor
  intro U V i
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  let EU := nativeClosedLineEvaluationCRTLinearEquiv K L hI hle hD M hM U.unop
  let EV := nativeClosedLineEvaluationCRTLinearEquiv K L hI hle hD M hM V.unop
  have hSur (a : s) :
      Function.Surjective ((nativePushPullLine (L a).subschemeι M).presheaf.map i) := by
    let _ : (nativePushPullLine (L a).subschemeι M).presheaf.IsFlasque := hEach a
    rw [← AddCommGrpCat.epi_iff_surjective]
    infer_instance
  have hLift (a : s) : ∃ z : Γ(nativePushPullLine (L a).subschemeι M,U.unop),
      (nativePushPullLine (L a).subschemeι M).presheaf.map i z = EV y a :=
    hSur a (EV y a)
  choose x hx using hLift
  refine ⟨EU.symm x,?_⟩
  apply EV.injective
  funext a
  let r := actualClosedLineRestriction (hle a) M
  have hEU : r.app U.unop (EU.symm x) = x a :=
    congrFun (EU.apply_symm_apply x) a
  change r.app V.unop ((nativePushPullLine K.subschemeι M).presheaf.map i (EU.symm x)) = EV y a
  have h₁ : r.app V.unop ((nativePushPullLine K.subschemeι M).presheaf.map i (EU.symm x)) =
      (nativePushPullLine (L a).subschemeι M).presheaf.map i (r.app U.unop (EU.symm x)) :=
    PresheafOfModules.naturality_apply r.val i (EU.symm x)
  have h₂ : (nativePushPullLine (L a).subschemeι M).presheaf.map i (r.app U.unop (EU.symm x)) =
      (nativePushPullLine (L a).subschemeι M).presheaf.map i (x a) :=
    congrArg (fun z : Γ(nativePushPullLine (L a).subschemeι M,U.unop) =>
      (nativePushPullLine (L a).subschemeι M).presheaf.map i z) hEU
  have h₃ : (nativePushPullLine (L a).subschemeι M).presheaf.map i (x a) = EV y a :=
    hx a
  exact h₁.trans (h₂.trans h₃)

end
end BiranII.NativeWeightedTupleLineFlasque
