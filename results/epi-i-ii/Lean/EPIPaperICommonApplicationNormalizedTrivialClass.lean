import EPIPaperICommonApplicationSexticTwoMaps
import EPIPaperICommonApplicationBridgeDegreeVertical
import EPIPaperIEulerTwoLines
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-! A degree-zero class on the marked bridge is trivial after the same binary normalization -/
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
local notation "Y₀" => Scheme.IdealSheafData.subscheme (gentleStrict V t)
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

local notation "br" => actualOriginalGentleBridgeComponent g
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor




variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.FirstNormalNativeLine
variable (normalIso : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hn : ∀ i : Bool, actualOriginalPairZeroBinaryEndpoint K e i ≫ normalIso.inv =
      OldNodes.slow V (FiberEquation.Over.apart h) i)
    (hν : (normalIso.inv ≫ (FiberEquation.center V).subschemeι) ≫
      BlowCenter.down (specialList e) = actualOriginalMarkedSexticToPlane K e)
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)

omit [CharZero K] [IsAlgClosed K] in
theorem projective_line_zero (C : LineBundleClass (projectiveLine K))
    (e : LineBundleClass.eulerDegree K C = 0) : C = 1 := by
  apply Additive.ofMul.injective
  apply (projectiveLine.picardDegreeEquiv K).injective
  change LineBundleClass.eulerDegree K C = projectiveLine.picardDegreeEquiv K 0
  rw [map_zero]
  exact e

omit [CharZero K] [IsAlgClosed K] in
theorem degree_zero_on_line {Z : Scheme.{u}} [Z.Over (Spec (.of K))]
    (q : Z ≅ projectiveLine K)
    (e : q.hom ≫ projectiveLine K ↘ Spec (.of K) = Z ↘ Spec (.of K))
    (C : LineBundleClass Z) (z : LineBundleClass.eulerDegree K C = 0) : C = 1 := by
  have f : q.inv ≫ (Z ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K) := by
    rw [← e, q.inv_hom_id_assoc]
  have w := projective_line_zero _ ((LineBundleClass.eulerDegree_pullback_of_isIso
    (k:=K) q.inv f C).trans z)
  have t := congrArg (LineBundleClass.pullback q.hom) w
  rw [LineBundleClass.pullback_comp, q.hom_inv_id, LineBundleClass.pullback_id,
    LineBundleClass.pullback_one] at t
  exact t

include hg in
theorem normalized_unit (C : LineBundleClass Y₀) (z : bridgeDegree g C = 0) :
    LineBundleClass.pullback (normalIso.inv ≫ br) C = 1 := by
  let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) :=
    ⟨SmoothFiber.centerMap V⟩
  let q := normalIso ≪≫ CurveEuler.standard K
  have e' : q.hom ≫ projectiveLine K ↘ Spec (.of K) =
      (FiberEquation.center V).subscheme ↘ Spec (.of K) := by
    rw [show q.hom = normalIso.hom ≫ (CurveEuler.standard K).hom from rfl,
      Category.assoc,CurveEuler.standard_ground,hg]
    rfl
  rw [← LineBundleClass.pullback_comp,degree_zero_on_line q e'
    (LineBundleClass.pullback br C) z, LineBundleClass.pullback_one]

include data hg in
theorem balanced_unit (m : OldNodes.Marking o) (B : Div) :
    LineBundleClass.pullback (normalIso.inv ≫ br) (verticalOnCurve a t B (Kdot B)) = 1 :=
  normalized_unit g normalIso hg _ ((balanced_iff o g data m _ _).mpr rfl)

end
end EPI.Incidence.Coble.TwoWeights.Applications
