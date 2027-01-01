import BiranIINativeClosedFramedLineGlobalEqualizer
import BiranIINativeFiniteSchematicUnionLineInputs

namespace BiranII.NativeFiniteSchematicUnionLineSections
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedFramedLineGlobalEqualizer
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_finite_schematic_union_native_line_sections
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (U : X.Opens) :
    let A := nativePushPullLine I.subschemeι M
    let B (i : ι) := nativePushPullLine (J i).subschemeι M
    let c (i : ι) := actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M
    let e (i : ι) := actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M
    ∀ (x : Γ(A,U)) (y : ∀ i : ι, Γ(B i,U)),
      (∀ i, (c i).app U x = (e i).app U (y i)) ↔
        ∃! s : Γ(M,U), (nativePushPullLineUnit I.subschemeι M).app U s = x ∧
          ∀ i, (nativePushPullLineUnit (J i).subschemeι M).app U s = y i := by
  intro A B c e x y
  let D := ⨅ i, J i
  let K := I ⊓ D
  let T := nativePushPullLine K.subschemeι M
  let q := nativePushPullLineUnit K.subschemeι M
  let a : T ⟶ A := actualClosedLineRestriction (show K ≤ I from inf_le_left) M
  let b (i : ι) : T ⟶ B i :=
    actualClosedLineRestriction ((show K ≤ D from inf_le_right).trans (iInf_le J i)) M
  have hG := actual_closed_finite_framed_line_global_equalizer
    I J h M (actual_native_cofinal_closed_frame_inputs M hM) U x y
  have hQ : Function.Bijective (q.app U) :=
    actual_closed_native_unit_app_bijective_of_zero K hWhole M U
  let P (z : Γ(T,U)) : Prop := a.app U z = x ∧ ∀ i, (b i).app U z = y i
  have hLift : (∃! z : Γ(T,U), P z) ↔ ∃! s : Γ(M,U), P (q.app U s) :=
    hQ.existsUnique_iff
  refine hG.trans (hLift.trans (existsUnique_congr ?_))
  intro s
  let hI : K ≤ I := inf_le_left
  let hJ (i : ι) : K ≤ J i := (show K ≤ D from inf_le_right).trans (iInf_le J i)
  have hA : a.app U (q.app U s) = (nativePushPullLineUnit I.subschemeι M).app U s :=
    actual_closed_native_restriction_app_unit hI M U s
  have hB (i : ι) : (b i).app U (q.app U s) =
      (nativePushPullLineUnit (J i).subschemeι M).app U s :=
    actual_closed_native_restriction_app_unit (hJ i) M U s
  exact and_congr (congrArg (· = x) hA).to_iff
    (forall_congr' fun i => (congrArg (· = y i) (hB i)).to_iff)

end
end BiranII.NativeFiniteSchematicUnionLineSections
