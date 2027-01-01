import EPIPaperICommonApplicationNormalizedTwoEnds
import EPIPaperIActualOriginalMarkedPairNormalizedLine
import EPIPaperIModifiedDisjointOld
import EPIEllipticMarkedCubicOldFrameValues

/-! Both components project to their original maps on the first blowup -/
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

local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "pr₂" => alphaActualSecondProjection V t
local notation "iY" => Scheme.IdealSheafData.subschemeι (gentleStrict V t)
local notation "iC" => Scheme.IdealSheafData.subschemeι (FiberEquation.center V)
local notation "d₀" => SpecialUnion.direction (FiberEquation.Over.apart h) 0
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
local notation "π₁" => (iY ≫ pr₂)
local notation "I₁" => ExceptionalWeight.point W
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
theorem old_projection : old ≫ π₁ = d₀ ≫ t := by
  rw [← Category.assoc,actual_original_gentle_old_component_fac o,Category.assoc,
    alpha_actual_old_lift_over_first a h]

theorem bridge_projection : br ≫ π₁ = iC ≫ t := by
  rw [← Category.assoc,actual_original_gentle_bridge_component_fac g]
  exact g.gentle.2.1

omit [IsAlgClosed K] [CharZero K] in
theorem mark_special (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Ten) : (I₁ i).comap t = ExceptionalWeight.point (specialList e) i :=
  ExceptionalWeight.point_change (W:=W) (U:=specialList e) (PowerSeries.constantCoeff (R:=K))
    t h.plane.w.symm h.marks i

theorem old_misses_other (i : Fin 9) : (I₁ (indexOf i)).comap (old ≫ π₁) = ⊤ := by
  rw [old_projection o,comap_comp,mark_special h]
  have z := ModifiedCentre.disjoint_points h.apart (index_ne i)
  rw [← SpecialUnion.direction_kernel h.apart 0] at z
  have w := congrArg (fun I => Scheme.IdealSheafData.comap I d₀) z
  simpa only [comap_sup,Scheme.Hom.comap_ker_self,sup_bot_eq,comap_top] using w

include hν in
theorem bridge_pair (i : Fin 9) :
    (I₁ (indexOf i)).comap ((normalIso.inv ≫ br) ≫ π₁) =
      actualOriginalMarkedPairIdeal K e (indexOf i) := by
  rw [Category.assoc,bridge_projection g,← Category.assoc,comap_comp,mark_special h]
  exact actual_original_marked_pair_exceptional_comap K e normalIso hν (indexOf i)

end
end EPI.Incidence.Coble.TwoWeights.Applications
