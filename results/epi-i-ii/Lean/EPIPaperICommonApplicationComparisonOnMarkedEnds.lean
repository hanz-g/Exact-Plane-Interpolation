import EPIPaperICommonApplicationReflectedMarkClass
import EPIPaperICommonApplicationLiftedQuadraticOnBlowup

/-! Cartier on the old lift and the degree-zero input on the other component for one marked ideal -/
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
local notation "E₂" => IsEffectiveCartier.toInvertibleSheaf (alpha_actual_second_exceptional_cartier (V:=V) (t:=t))
local notation "J₆" => EPI.Incidence.Coble.J
local notation "iC" => Scheme.IdealSheafData.subschemeι (FiberEquation.center V)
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
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
local notation "T₀" => (normalizedEnds o g normalIso data hn)
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
variable (hg : normalIso.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
open TauCeti.AlgebraicGeometry (projectiveLine)
open MonoidalCategory
open BridgeComparison
local notation "L₁" => actualRelativeMarkedWholeLine d₁
local notation "P₂" => alphaActualSecondProjection V t
local notation "Σ₀" => (TwoEnds.post T₀ iY)

open EPI.Elliptic (oldClass)
local notation "Hᵢ" => (fun i : Ten => oldClass (oldIdealAt i))

local notation "th₀" => (normalIso.inv ≫ iC)
local notation "aH" => (fun i : Fin 9 => Hᵢ (indexOf i))
local notation "IM" => (fun i : Fin 9 => atom_cartier (a:=a) (h:=h) i)
theorem old_cartier (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (oldIdeal a h).IsEffectiveCartier := by
  have r := first_cartier_pull a h (first_time_frame a h).1
  rw [first_time_product a h] at r
  exact r.of_mul_right

include o g hg data hn in
theorem balanced_atom (m : OldNodes.Marking o) (i : Fin 9) :
    LineBundleClass.pullback (Σ₀).right
      ((LineBundleClass.pullback P₂ (LineBundleClass.mk (L₁ (-J₆))) *
        LineBundleClass.mk (IM i).toInvertibleSheaf) / LineBundleClass.mk E₂) = 1 := by
  rw [← atom_class a (indexOf i)]
  change LineBundleClass.pullback ((normalIso.inv ≫ br) ≫ iY) _ = _
  rw [← LineBundleClass.pullback_comp]
  exact balanced_unit o g data normalIso hg m (aH i)

include g in
theorem over_marked_bridge :
    th₀ ≫ t = ((normalIso.inv ≫ br) ≫ iY) ≫ P₂ := by
  rw [Category.assoc _ iY P₂,Category.assoc normalIso.inv br π₁,
    bridge_projection g,Category.assoc]

end
end EPI.Incidence.Coble.TwoWeights.Applications
