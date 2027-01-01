import EPIPaperICommonApplicationTwoGonPicardUniqueness
import EPIPaperIActualTateCorrectedRelativeLine

/-! Allow arbitrary signed classes and arbitrary vertical exponents on the same relative marked surface. The previous corrected line is the balanced special case. -/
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
local notation "s₀" => Lattice.signed (sites_injective e)

def verticalClass (a : FiberEquation.Complete V W)
    (t : BlowBase.central e ⟶ Surface W) (D : Div) (n : ℤ) : LineBundleClass (AlphaActualSecond V t) :=
  let d := ProjectiveMarks.lifted a.family.changes
  LineBundleClass.pullback (alphaActualSecondProjection V t) (mk (actualRelativeMarkedWholeLine d D)) * mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf ^ n

omit [IsAlgClosed K] in
theorem corrected_vertical (a : FiberEquation.Complete V W)
    (t : BlowBase.central e ⟶ Surface W) (D : Div) :
    let B := D + (EPI.Mixed.numbers D).x • fast
    mk (actualTateCorrectedRelativeLine a t D) = verticalClass a t B (Kdot B) := by
  intro B
  let d := ProjectiveMarks.lifted a.family.changes
  let H := actualRelativeMarkedWholeLine d B
  change mk (((InvertibleSheaf.pullback (alphaActualSecondProjection V t)).obj H).tensorProduct
    (((alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf).tensorZPow (Kdot B))) = _
  rw [mk_tensorProduct,mk_tensorZPow,← LineBundleClass.pullback_mk]
  rfl

omit [IsAlgClosed K] in
theorem relative_marked_special (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (D : Div) :
    LineBundleClass.pullback t
      (mk (actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D)) = s₀ D :=
  (actual_relative_whole_line_pullback_class (ProjectiveMarks.lifted a.family.changes)
    PowerSeries.constantCoeff t h D).trans (actual_relative_whole_field_class (sites_injective e) h.apart D)

end
end EPI.Incidence.Coble.TwoWeights.Applications
