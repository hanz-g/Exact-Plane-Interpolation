import EPIPaperICommonApplicationIntegralCutsOnOriginal

/-! The plane sextic and the third power of any one marked quadratic read on the same original two ends -/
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
local notation "Qv" => actualOriginalNativeFinitePairEndpointValue K e
local notation "Pv" => actualOriginalNativePlaneEndpointValue K e
local notation "π₁" => (iY ≫ pr₂)
local notation "I₁" => ExceptionalWeight.point W
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
local notation "T₀" => (normalizedEnds o g normalIso data hn)
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
open SectionCurve (Oplus)
local notation "A₁" => Scheme.IdealSheafData.comap (frontIdeal (PowerSeries K)) (π₁ ≫ down W)
variable [IsIntegral (gentleStrict V t).subscheme]

include hν data hn in
theorem sextic_over_cube (j : Fin 9) :
    (originalEnds o g data).Transport
      (LineBundleClass.pullback π₁ (markClass d₁ (planeRatio j))) 1
      (Pv / fun b => Qv b j ^ 3) := by
  apply recover_original o g data normalIso hn
  obtain ⟨c,hc⟩ := pulled_front o
  let m := pulled_mark o j
  let r := TauCeti.isEffectiveCartier_pow m 3
  rw [ratio_pulled o j c hc]
  refine binary_transport e (D:=T₀) (F:=pairCube e j) (G:=sexticForm e)
    (x:=fun b => Qv b j ^ 3) (y:=Pv) (fun _ => rfl) r c ?_ ?_ ?_ ?_
    (fun b => read_pair_cube e b j) (read_plane_sextic e)
    (fun b => pow_ne_zero _ (pair_value_ne e b j))
  · change (((I₁ (indexOf j)).comap π₁) ^ 3).comap old = ⊤
    rw [comap_pow,← comap_comp,old_misses_other o j,← one_eq_top,one_pow]
  · change (A₁).comap old = ⊤
    rw [comap_comp,← comap_comp,old_misses_front o]
  · apply present_binary r (F:=pairCube e j) (pow_ne_zero 3 (pair_ne (point e) (indexOf j)))
    change (((I₁ (indexOf j)).comap π₁) ^ 3).comap (normalIso.inv ≫ br) = _
    rw [comap_pow,← comap_comp,bridge_pair g normalIso hν j,cube_ideal]
  · apply present_binary c (sextic_nonzero e)
    change (A₁).comap (normalIso.inv ≫ br) = _
    rw [← comap_comp,← Category.assoc,comap_comp,bridge_front g normalIso hν]

theorem reads_ratio (p : ProperBridge.Complete V) (j : Fin 9) :
    ReadsVertical o g data (EPI.Elliptic.oldClass (planeRatio j)) := by
  obtain ⟨u,_,n⟩ := actual_original_first_sextic_normalized_plane_map K a p
  have h₀ := actual_original_pair_zero_binary_endpoint_same_old_mark K e u n h.apart
  rw [untwisted o g data (ratio_degree _),ratio_character]
  exact sextic_over_cube o g data u h₀ n j

end
end EPI.Incidence.Coble.TwoWeights.Applications
