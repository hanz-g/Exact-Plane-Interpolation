import BiranIINativeDisjointWeightedClosedLineCRT
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Linearly compare the actual closed adjunction unit with the tuple
of actual labelled closed restrictions, on the original scheme. All
scalar actions here are from Γ(X,U), i.e. the true pushforward module
structures. A later chosen ground ring restricts them by the original
coefficient map; no residue field exchange is implicit. -/
namespace BiranII.NativeClosedLineEvaluationCRT
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.NativeClosedLineDiagram BiranII.NativeDisjointWeightedClosedLineCRT
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

def nativeClosedLineTupleRestriction {X : Scheme.{u}} {ι : Type v}
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (h : ∀ i, I ≤ J i)
    (M : X.Modules) (U : X.Opens) :
    Γ(nativePushPullLine I.subschemeι M,U) →ₗ[Γ(X,U)]
      (∀ i, Γ(nativePushPullLine (J i).subschemeι M,U)) where
  toFun z := fun i => (actualClosedLineRestriction (h i) M).app U z
  map_add' x y := funext fun i => map_add ((actualClosedLineRestriction (h i) M).app U).hom x y
  map_smul' c x := funext fun i => Scheme.Modules.Hom.app_smul (actualClosedLineRestriction (h i) M) c x

def nativeClosedLineTupleEvaluation {X : Scheme.{u}} {ι : Type v}
    (J : ι → X.IdealSheafData) (M : X.Modules) (U : X.Opens) :
    Γ(M,U) →ₗ[Γ(X,U)] (∀ i, Γ(nativePushPullLine (J i).subschemeι M,U)) where
  toFun s := fun i => (nativePushPullLineUnit (J i).subschemeι M).app U s
  map_add' x y := funext fun i => map_add ((nativePushPullLineUnit (J i).subschemeι M).app U).hom x y
  map_smul' c x := funext fun i => Scheme.Modules.Hom.app_smul (nativePushPullLineUnit (J i).subschemeι M) c x

def nativeClosedLineEvaluationCRTLinearEquiv
    {X : Scheme.{u}} {ι : Type v} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (hI : I = ⨅ i, J i) (h : ∀ i, I ≤ J i)
    (hD : Pairwise (fun i j => J i ⊔ J j = ⊤)) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (U : X.Opens) :
    Γ(nativePushPullLine I.subschemeι M,U) ≃ₗ[Γ(X,U)]
      (∀ i, Γ(nativePushPullLine (J i).subschemeι M,U)) :=
  LinearEquiv.ofBijective (nativeClosedLineTupleRestriction I J h M U) (by
    subst I
    exact actual_native_disjoint_closed_line_sections J hD M hM U)

theorem actual_native_closed_line_evaluation_tuple_square
    {X : Scheme.{u}} {ι : Type v} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (hI : I = ⨅ i, J i) (h : ∀ i, I ≤ J i)
    (hD : Pairwise (fun i j => J i ⊔ J j = ⊤)) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (U : X.Opens) (s : Γ(M,U)) :
    nativeClosedLineEvaluationCRTLinearEquiv I J hI h hD M hM U
      ((nativePushPullLineUnit I.subschemeι M).app U s) =
      nativeClosedLineTupleEvaluation J M U s := by
  funext i
  exact actual_closed_native_restriction_app_unit (h i) M U s

def nativeClosedLineEvaluationCokernelEquiv
    {X : Scheme.{u}} {ι : Type v} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (hI : I = ⨅ i, J i) (h : ∀ i, I ≤ J i)
    (hD : Pairwise (fun i j => J i ⊔ J j = ⊤)) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (U : X.Opens) :
    (Γ(nativePushPullLine I.subschemeι M,U) ⧸
      LinearMap.range ((nativePushPullLineUnit I.subschemeι M).val.app (op U)).hom) ≃ₗ[Γ(X,U)]
    ((∀ i, Γ(nativePushPullLine (J i).subschemeι M,U)) ⧸
      LinearMap.range (nativeClosedLineTupleEvaluation J M U)) :=
  let E := nativeClosedLineEvaluationCRTLinearEquiv I J hI h hD M hM U
  let F : Γ(M,U) →ₗ[Γ(X,U)] Γ(nativePushPullLine I.subschemeι M,U) :=
    ((nativePushPullLineUnit I.subschemeι M).val.app (op U)).hom
  let G := nativeClosedLineTupleEvaluation J M U
  let he : (LinearMap.range F).map E.toLinearMap = LinearMap.range G := by
    ext z
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨s,(actual_native_closed_line_evaluation_tuple_square I J hI h hD M hM U s).symm⟩
    · rintro ⟨s,rfl⟩
      exact ⟨F s,⟨s,rfl⟩,actual_native_closed_line_evaluation_tuple_square I J hI h hD M hM U s⟩
  Submodule.Quotient.equiv (LinearMap.range F) (LinearMap.range G) E he

end
end BiranII.NativeClosedLineEvaluationCRT
