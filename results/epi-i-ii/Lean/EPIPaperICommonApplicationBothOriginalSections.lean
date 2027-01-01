import EPIPaperICommonApplicationOriginalMarkSection

/-! The trace and residual points now lift as actual sections over the original disk. Both specialize to the old component away from the two labelled branches. -/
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
local notation "M₀" => actualOriginalGentleConormalBundle a h
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
local notation "κ" => Geometric K
open Branch
open SpecialUnion (gentlePiece)
open ModifiedCentre (seam)
open OldNodes (star)
attribute [local instance] CurveEuler.groundOver
variable (o : Old a h) (g : Diagram a h ψ θ)
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
local notation "old" => actualOriginalGentleOldComponent o
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}
local notation "Aₛ" => (D + (EPI.Mixed.Data.x (EPI.Mixed.numbers D)) • fast)
local notation "Pclass" => verticalOnCurve a t fast (Kdot fast)
local notation "Qclass" => (verticalOnCurve a t Aₛ (Kdot Aₛ) * LineBundleClass.mk M₀)
open Lift
variable {J : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver

include data in
theorem mark_trace (m : OldNodes.Marking o) (u : A.OverMarks a L.q) :
    ∃ p : RationalSection κ (traceIdeal A.G A.C.ideal),
      Nonempty (TwoGonMark o g L Pclass p) := by
  obtain ⟨z,n,r,_,w⟩ := mark_from_class o g L data (trace_extension o g L data m u) A.trace_degrees.2
  exact (A.trace_zero n) ▸ (show ∃ p : RationalSection κ (A.traceLine.zeroIdealSheaf z),
    Nonempty (TwoGonMark o g L Pclass p) from ⟨r,w⟩)

include data in
theorem mark_residual (m : OldNodes.Marking o) (u : A.OverMarks a L.q)
    (p : Nonnegative D) (x : 0 ≤ (EPI.Mixed.numbers D).x) :
    ∃ z : A.Auxiliary D, Nonempty (TwoGonMark o g L Qclass z.r) := by
  obtain ⟨w,n,r,y,j⟩ := mark_from_class o g L data
    (residual_extension o g L data m u p x) (A.residual_degree p x)
  exact ⟨⟨w,n,r,y⟩,j⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
