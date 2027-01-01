import EPIPaperIModifiedSeam
import EPIPaperIModifiedResult

/-! All special-fiber identities on the same modification, with no new choice of a center or generic curves. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

variable [CharZero K] [IsAlgClosed K]
variable (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t)

open CenterMeet

theorem geometric (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ CurveField.Rational V ∧
        ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ BlowCenter.Surface W)
          (h : Over W PowerSeries.constantCoeff (specialList e) t),
          (fastIdeal V W).comap t = oldLine e * center V ^ 11 * remaining e ∧
          (slowIdeal V W).comap t = center V * ExceptionalWeight.point (specialList e) 0 ∧
          ModifiedFamily.Simultaneous a h ∧ (∀ x, At V t x) ∧ Old a h ∧
          (fastIdeal V W).comap (alphaActualSecondProjection V t) =
            alphaActualSecondExceptionalIdeal V t ^ 11 * swiftStrict V t ∧
          (slowIdeal V W).comap (alphaActualSecondProjection V t) =
            alphaActualSecondExceptionalIdeal V t * gentleStrict V t := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,u,w,d⟩ := ModifiedFamily.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,u,w,d,atlas a h,old_components a h u w,totals a h⟩

end
end EPI.Incidence.Coble.ModifiedCentre
