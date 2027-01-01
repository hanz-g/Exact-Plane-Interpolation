import EPIPaperICommonApplicationSlowMatchingFromActualMarks
import EPIPaperICommonApplicationPrimitiveOnOriginalGerm

/-! On the original full pair the entire slow period condition and the exact discriminant order hold together -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open ActualSecondGeometry
open SectionCurve (SamePair)
open Thickness (SmoothingData)
open SpecialUnion (oldIdeal gentleJoin)
open BinaryFrame
attribute [local instance] overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] EPI.Incidence.Coble.Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : BlowBase.central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
open Branch
open SpecialUnion (gentlePiece)
open ModifiedCentre (seam)
open OldNodes (star)
attribute [local instance] CurveEuler.groundOver

open AlgebraicGerm
open EPI.Incidence.Coble.ModifiedCentre (Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
attribute [local instance] baseLaurent geometricAlgebraic
variable {P : Fin 2 → Geometric K}



theorem MarkedRows.slow_and_order (A : MarkedRows v f s)
    (n : μ ≠ 0) (w : FullPair (μ:=μ) (s:=s) P V W) :
    A.slowMatches ∧
    ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ Surface W)
      (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
      (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
          (baseMap (gentleStrict V t) (diskMap V t))),
      A.OverMarks a L.q ∧ L.Primitive ∧
      OrderTwo (EPI.Elliptic.MarkedCubic.curve L.δ).Δ := by
  obtain ⟨atlas,c,_,r,a,t,h,d,_,i,_,m₀,_,_,p,_,_,o,m,ψ,θ,g,_,data⟩ := w
  have z := CurveEuler.euler_unscaled o d n rfl r g
  obtain ⟨L,q,b⟩ := A.original_primitive o m g n d p.pair i m₀.slow z.2 data
  exact ⟨slow_on_family o g L data m q b atlas c,a,t,h,L,q,b,L.original_order o g data m b⟩

theorem MarkedRows.slow_on_full_pair (A : MarkedRows v f s)
    (n : μ ≠ 0) (w : FullPair (μ:=μ) (s:=s) P V W) : A.slowMatches :=
  (A.slow_and_order n w).1

end
end EPI.Incidence.Coble.TwoWeights.Applications
