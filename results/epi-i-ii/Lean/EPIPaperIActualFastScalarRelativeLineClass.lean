import EPIPaperIActualRelativeMarkedWholeLine
import EPIAlphaOriginalSecondBlowupSeam
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! Class of the actual original corrected fast line, independently of
the old and bridge restrictions. This retains arbitrary Cover T s; no
scaled slow input is introduced for the class computation. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

def actualFastScalarRelativeLine (a : FiberEquation.Complete V W)
    (t : central e ⟶ Surface W) (D : Div) : InvertibleSheaf (AlphaActualSecond V t) :=
  let L := actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D
  let E := (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  ((InvertibleSheaf.pullback (alphaActualSecondProjection V t)).obj L).tensorProduct
    (E.tensorZPow (Kdot D))


omit [IsAlgClosed K] in
theorem actual_fast_scalar_relative_mk (a : FiberEquation.Complete V W)
    (t : central e ⟶ Surface W) (D : Div) :
    mk (actualFastScalarRelativeLine a t D) =
      LineBundleClass.pullback (alphaActualSecondProjection V t)
        (mk (actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D)) *
      (mk ((alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf)) ^ Kdot D := by
  let p : AlphaActualSecond V t ⟶ Surface W := alphaActualSecondProjection V t
  let H : InvertibleSheaf (Surface W) :=
    actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D
  let E : InvertibleSheaf (AlphaActualSecond V t) :=
    (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  change mk (((InvertibleSheaf.pullback p).obj H).tensorProduct (E.tensorZPow (Kdot D))) =
    LineBundleClass.pullback p (mk H) * (mk E)^Kdot D
  exact (mk_tensorProduct _ _).trans
    (congrArg₂ (· * ·) (LineBundleClass.pullback_mk p H).symm (mk_tensorZPow E (Kdot D)))

end
end EPI.Incidence.Coble.ActualSecondGeometry
