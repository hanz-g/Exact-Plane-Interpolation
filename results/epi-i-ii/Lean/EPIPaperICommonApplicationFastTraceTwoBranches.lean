import EPIPaperICommonApplicationReflectionViaOneFastBridge
import EPIPaperICommonApplicationOnePairOfFastContacts
import EPINativeOriginalSwiftBridgeOldTrace

/-! Reduce the scheme trace to two labelled source points at the old marks -/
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
open MonoidalCategory
open BridgeComparison

open EPI.Elliptic (oldClass)

local notation "σ₁" => (fun j : Fin 11 => normalIso.inv ≫ ψ j)
open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Marked (contact)
open EPI.Incidence.Coble.NormalBase (param)
local notation "c₀" => (fun r : Fin 9 => contact (point e) (Image.label (r,false)))
local notation "pe" => (fun r : Fin 9 => MarkLine.rationalAt 1 (c₀ r))
local notation "older" => OldNodes.older V (FiberEquation.Over.apart h)
local notation "LN" => (fun r : Fin 9 => MarkLine.linear (param (point e) (indexOf r) false))
omit [CharZero K] [IsAlgClosed K] in
theorem mark_point_line (r : Fin 9) : (pe r).ker = LN r := by
  have u : param (point e) (indexOf r) false =
      ![c₀ r,1] := by rw [param,ordered_index]; rfl
  dsimp only
  rw [u, MarkLine.section_ideal 1 (show (![c₀ r,(1:K)] : Fin 2 → K) 1 ≠ 0 from one_ne_zero)]
  change _ = (MarkLine.rationalAt 1 (c₀ r / 1)).ker
  rw [div_one]

omit [CharZero K] [IsAlgClosed K] in
theorem auxiliary_product :
    Hypersurface.ideal ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (auxiliaryForm e).property) = LN 0 * LN 2 :=
  FiberEquation.times (Image.linear_vanish _) (Image.linear_vanish _)

include o g in
theorem auxiliary_trace (atlas : LabelFrame.Atlas V)
    (p : pe 0 ≫ normalIso.inv = older 0 false) (q : pe 2 ≫ normalIso.inv = older 2 false) :
    (oldIdeal a h).comap (σ₁ 4) =
      Hypersurface.ideal ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
        (auxiliaryForm e).property) := by
  have u := (actual_swift_bridge_old_trace o g.swift atlas 4).1
  change (oldIdeal a h).comap (ψ 4) =
    (OldNodes.fast V h.apart (Image.label (0,false))).ker *
    (OldNodes.fast V h.apart (Image.label (2,false))).ker at u
  rw [OldNodes.older_label,OldNodes.older_label,← p,← q] at u
  rw [comap_comp,u,comap_mul,ProjectiveMarks.pull_kernel,ProjectiveMarks.pull_kernel,
    auxiliary_product,mark_point_line,mark_point_line]

end
end EPI.Incidence.Coble.TwoWeights.Applications
