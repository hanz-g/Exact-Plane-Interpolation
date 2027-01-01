import EPIPaperIScalarConstantOverClosed
import EPIPaperICommonApplicationOriginalJetWitness
import EPIPaperICommonNefProjectiveLine

/-! The two nodes in the original family give a single comparison of scalars on the two components over the same closed point. -/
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
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
local notation "P₀" => ProjCoordinates.space K 1
local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}
open Lift
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor



local notation "vB" => OldNodes.slow V (FiberEquation.Over.apart h)
variable {U : (gentleStrict V t).subscheme.Opens}

local notation "Bᵣ" => Scheme.IdealSheafData.subscheme (FiberEquation.center V)
open EPI.Incidence.Coble.GeometricNef

include g data in
theorem both_ends_closed (b : Bool) : N₀ b ≫ (old ≫ π₀) = k₀ := by
  rw [old_over_disk o g data,← Category.assoc,
    (OldNodes.tangent_cut (SlowContacts.separated (opens e))).ground,Category.id_comp]

def originalEnds (d : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
    (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    TwoEnds K Y₀ P₀ Bᵣ where
  left := old
  right := br
  first := N₀
  second := vB
  meet := old_meets_bridge o g
  scalarL c b := by
    have : IsIntegral P₀ := proj_integral K 1
    have : IsProper (P₀ ↘ Spec (.of K)) := ProjCoordinates.proper K 1
    exact at_point_constant (old ≫ π₀) (both_ends_closed o g d b) (both_ends_closed o g d false) c
  scalarR c b := by
    let _ : (Bᵣ).Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    have : IsIntegral Bᵣ := IntegralFiber.integral_center a
    have : IsProper (Bᵣ ↘ Spec (.of K)) := SmoothFiber.center_proper V
    have t (l : Bool) : vB l ≫ (br ≫ π₀) = k₀ := by
      rw [← Category.assoc,← old_meets_bridge o g,Category.assoc,both_ends_closed o g d]
    exact at_point_constant (br ≫ π₀) (t b) (t false) c

end
end EPI.Incidence.Coble.TwoWeights.Applications
