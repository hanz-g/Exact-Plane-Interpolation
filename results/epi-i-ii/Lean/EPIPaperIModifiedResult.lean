import EPI.SeamCurveFieldResult
import EPIPaperIModifiedGeneric

/-! A single modification, with the two flat closures, the original geometric generic pair and their common projective seam on the old surface. -/
namespace EPI.Incidence.Coble.ModifiedFamily
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]

structure Simultaneous (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t) : Prop where
  fast : Model (alphaActualSecondCenter V t) (fastIdeal V W) (family W)
  slow : Model (alphaActualSecondCenter V t) (slowIdeal V W) (family W)
  original : Unchanged V t
  line : ∃ F : pullback (alphaActualSecondOldLift a h)
          (alphaActualSecondExceptionalIdeal V t).subschemeι ≅ ProjCoordinates.space K 1,
          alphaActualSecondOldLift a h ≫ alphaActualSecondProjection V t = t ∧
          IsClosedImmersion (alphaActualSecondOldLift a h) ∧
          (alphaActualSecondExceptionalIdeal V t).comap (alphaActualSecondOldLift a h) =
            FiberEquation.center V ∧
          F.hom ≫ ProjCoordinates.ground K 1 =
            pullback.fst (alphaActualSecondOldLift a h)
              (alphaActualSecondExceptionalIdeal V t).subschemeι ≫ family (specialList e)

theorem simultaneous (a : FiberEquation.Complete V W) (r : CurveField.Rational V)
    (h : Over W PowerSeries.constantCoeff (specialList e) t) : Simultaneous a h := by
  obtain ⟨F,hF⟩ := alpha_actual_second_seam_projective_line a h r
  exact ⟨(actual a t).1,(actual a t).2,unchanged a h,
    F,alpha_actual_old_lift_over_first a h,alpha_actual_old_lift_closed a h,
    alpha_actual_second_seam_ideal a h,hF⟩

theorem geometric (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ CurveField.Rational V ∧
        ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ Surface W)
          (h : Over W PowerSeries.constantCoeff (specialList e) t),
          (fastIdeal V W).comap t = oldLine e * center V ^ 11 * remaining e ∧
          (slowIdeal V W).comap t = center V * ExceptionalWeight.point (specialList e) 0 ∧
          Simultaneous a h := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,a,r,_⟩ := CurveField.geometric e
  obtain ⟨t,h,u,w⟩ := a.central.comparison
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,u,w,simultaneous a r h⟩

end
end EPI.Incidence.Coble.ModifiedFamily
