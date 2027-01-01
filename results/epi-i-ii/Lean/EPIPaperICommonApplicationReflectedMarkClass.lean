import EPIPaperICommonApplicationSexticToCubicOnActualCurve
import EPIPaperICommonApplicationFirstBridgePicardLift

/-! The balanced class of a reflected marked ideal is the lifted negative sextic times the mark divided by the new exceptional ideal -/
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

attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "E₂" => IsEffectiveCartier.toInvertibleSheaf (alpha_actual_second_exceptional_cartier (V:=V) (t:=t))
local notation "J₆" => EPI.Incidence.Coble.J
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
local notation "I₁" => ExceptionalWeight.point W
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)
open MonoidalCategory
open BridgeComparison
local notation "L₁" => actualRelativeMarkedWholeLine d₁
local notation "P₂" => alphaActualSecondProjection V t

open EPI.Elliptic (oldClass)
local notation "Hᵢ" => (fun i : Ten => oldClass (oldIdealAt i))
variable (a)
omit [IsAlgClosed K] in
theorem reflection_on_atom (i : Ten) :
    markClass d₁ (Hᵢ i) = LineBundleClass.mk (L₁ (-J₆)) * markIdealClass d₁ i := by
  have c : oldClass (oldIdealAt i) - oldIdealAt i = -J₆ := by
    rw [oldClass,mark_degree,mul_one,add_sub_cancel_left,marked_J,neg_smul,neg_neg]
  rw [mark_whole,← mark_atom,← div_eq_iff_eq_mul,← mark_sub]
  exact congrArg (markClass d₁) c

omit [IsAlgClosed K] in
theorem atom_class (i : Ten) (u : ((I₁ i).comap P₂).IsEffectiveCartier) :
    verticalClass a t (Hᵢ i) (Kdot (Hᵢ i)) =
    (LineBundleClass.pullback P₂ (LineBundleClass.mk (L₁ (-J₆))) *
     LineBundleClass.mk u.toInvertibleSheaf) / LineBundleClass.mk E₂ := by
  unfold verticalClass
  dsimp only
  rw [mark_whole,reflection_on_atom a,reflect_deg,mark_degree,zpow_neg,zpow_one,
    LineBundleClass.pullback_mul,div_eq_mul_inv]
  have r := (ExceptionalWeight.one_component d₁ i).isEffectiveCartier
  rw [← r.pullback_mk_toInvertibleSheaf (g:=P₂) u]

end
end EPI.Incidence.Coble.TwoWeights.Applications
