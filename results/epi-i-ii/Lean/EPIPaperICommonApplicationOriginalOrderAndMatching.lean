import EPIPaperICommonApplicationOriginalJetWitness
import EPIPaperICommonApplicationThreeActualMarkedSections

/-! The discriminant of the primitive cubic of the original family has order exactly two before any endpoint quotients are matched. -/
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
variable (o : Old a h) (g : Diagram a h ψ θ)
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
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
open Lift
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor
variable {P : RationalSection (Geometric K) (traceIdeal A.G A.C.ideal)}
    {Q : A.Auxiliary D}
    (p₀ : TwoGonMark o g L (verticalOnCurve a t fast (Kdot fast)) P)
    (q₀ : TwoGonMark o g L (verticalOnCurve a t (D + (EPI.Mixed.numbers D).x • fast)
      (Kdot (D + (EPI.Mixed.numbers D).x • fast)) * LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) Q.r)
open EPI.Elliptic.MarkedCubic
variable {I₀ : A.G.ideal.subscheme.IdealSheafData}
    {z₀ : RationalSection (Geometric K) (Z:=A.G.ideal.subscheme) I₀}
    (o₀ : TwoGonMark o g L
      (LineBundleClass.mk (actualOriginalGentleConormalBundle a h)) z₀)


include g data m in
theorem MarkedRows.RelativePole.original_order (prim : L.Primitive) :
    OrderTwo (EPI.Elliptic.MarkedCubic.curve L.δ).Δ := by
  obtain ⟨_,_,_,C,cert⟩ := L.origin_marked o g data m
  obtain ⟨_,d,_,_,_,c,_,_⟩ := C.actual_old_jets data m prim cert
  exact c.order L.unit

include data m in
theorem single_from_original_marks (prim : L.Primitive)
    (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x)
    {d : A.ThreeLines D} (w : d.Simple) (cert : o₀.point = L.O)
    (left : Matches e (EPI.Incidence.Coble.canonical-fast)
      (endpoint o₀.form) (endpoint p₀.form))
    (right : Matches e Aₛ (endpoint q₀.form) (endpoint o₀.form)) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  obtain ⟨_,hd,_,_,_,c,_,read⟩ := o₀.actual_old_jets data m prim cert
  exact single_from_three_marks o g L c p₀ q₀ o₀ pos nx w read cert left right

end
end EPI.Incidence.Coble.TwoWeights.Applications
