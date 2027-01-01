import EPIPaperICommonApplicationOriginalTwoEnds
import EPIPaperIScalarParameterTransport
import EPIPaperIActualOriginalPairZeroOldEndpointIdentity

/-! Use the physical zero and infinity on the same original normalization -/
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
local notation "π₀" => baseMap (gentleStrict V t) (diskMap V t)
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

local notation "P₀" => ProjCoordinates.space K 1
local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor




local notation "vB" => OldNodes.slow V (FiberEquation.Over.apart h)
variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.FirstNormalNativeLine
local notation "endB" => actualOriginalPairZeroBinaryEndpoint K e
variable (normalIso : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hn : ∀ i : Bool, actualOriginalPairZeroBinaryEndpoint K e i ≫ normalIso.inv =
      OldNodes.slow V (FiberEquation.Over.apart h) i)
include hn in
theorem normalized_meet (b : Bool) : N₀ b ≫ old = endB b ≫ normalIso.inv ≫ br := by
  let w := hn b
  exact (old_meets_bridge o g b).trans ((congrArg (fun u => u ≫ br) w.symm).trans
    (Category.assoc (endB b) normalIso.inv br))

def normalizedEnds (d : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
    (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (j : ∀ i, endB i ≫ normalIso.inv = vB i) : TwoEnds K Y₀ P₀ P₀ where
  left := old
  right := normalIso.inv ≫ br
  first := N₀
  second := endB
  meet := normalized_meet o g normalIso j
  scalarL := (originalEnds o g d).scalarL
  scalarR c b := by
    have : IsIntegral P₀ := proj_integral K 1
    have : IsProper (P₀ ↘ Spec (.of K)) := ProjCoordinates.proper K 1
    have r (i : Bool) : endB i ≫ ((normalIso.inv ≫ br) ≫ π₀) = k₀ := by
      rw [← Category.assoc,← normalized_meet o g normalIso j,Category.assoc,both_ends_closed o g d]
    exact at_point_constant ((normalIso.inv ≫ br) ≫ π₀) (r b) (r false) c

theorem recover_original {x y : Bool → K}
    (z : (normalizedEnds o g normalIso data hn).Transport H x y) :
    (originalEnds o g data).Transport H x y := by
  refine TwoEnds.Transport.recover normalIso.hom rfl ?_ (fun _ => rfl) ?_ z
  · change br = normalIso.hom ≫ normalIso.inv ≫ br
    simp
  · intro b
    change vB b ≫ normalIso.hom = endB b
    rw [← hn b]
    simp

end
end EPI.Incidence.Coble.TwoWeights.Applications
