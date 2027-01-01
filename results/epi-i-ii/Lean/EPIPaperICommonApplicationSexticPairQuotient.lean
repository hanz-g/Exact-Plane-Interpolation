import EPIPaperICommonApplicationSexticPairComparison
import EPIPaperICommonApplicationBinaryCutsTransport
import EPIPaperICommonApplicationRelativeSignedClass

/-! The actual class ratio of any two noncentral marked ideals on the two-gon -/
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
local notation "π₁" => (iY ≫ pr₂)
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
local notation "T₀" => (normalizedEnds o g normalIso data hn)
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
local notation "Ic" => markIdealClass d₁
include hν data hn in
theorem point_pair (i j : Fin 9) :
    (originalEnds o g data).Transport
      (LineBundleClass.pullback π₁ (Ic (indexOf i) / Ic (indexOf j))) 1
      ((fun b => Qv b j) / fun b => Qv b i) := by
  apply recover_original o g data normalIso hn
  apply TwoEnds.Transport.pull
  exact binary_transport e (D:=(T₀).post π₁)
    (F:=pairForm e i) (G:=pairForm e j) (x:=fun b => Qv b i) (y:=fun b => Qv b j) (fun _ => rfl)
    (ExceptionalWeight.one_component d₁ (indexOf i)).isEffectiveCartier
    (ExceptionalWeight.one_component d₁ (indexOf j)).isEffectiveCartier
    (old_misses_other o i) (old_misses_other o j)
    (present_pair g normalIso hν i) (present_pair g normalIso hν j)
    (fun b => read_mark_quadratic e b i) (fun b => read_mark_quadratic e b j)
    (fun b => pair_value_ne e b i)

end
end EPI.Incidence.Coble.TwoWeights.Applications
