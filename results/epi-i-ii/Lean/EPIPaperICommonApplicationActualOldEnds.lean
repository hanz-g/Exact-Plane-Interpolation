import EPIPaperICommonApplicationSelectedBridgeWindow
import EPIPaperIScalarTraitReduction

/-! Evaluation of the physical length-two markers and actual divisibility of the centred functions by the selected bridge parameter. -/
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
local notation "M₀" => actualOriginalGentleConormalBundle a h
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

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor



local notation "vB" => OldNodes.slow V (FiberEquation.Over.apart h)
variable {U : (gentleStrict V t).subscheme.Opens}
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
local notation "pf" => poleField M₀ L.z L.x L.y
variable (P : BridgeWindow o g L)
local notation "φₚ" => openCoeff π₀ P.D.val


def BridgeWindow.jet (b : Bool) : Γ(Y₀,P.D.val) →+* DualNumber K :=
  evalTrait (nodeJet e b ≫ old) (nodeJet_full e b old (P.point b))

theorem BridgeWindow.zero_on_bridge : (br).app P.D.val P.u = 0 := by
  have : IsClosedImmersion br := bridge_closed g
  have z := P.ideal
  rw [Scheme.Hom.ker_apply] at z
  rw [← RingHom.mem_ker,z,Ideal.mem_span_singleton]

theorem BridgeWindow.end_zero (b : Bool) :
    oldEndMap (P.jet b) P.u = 0 := by
  have d : PlaneBase.ofRing (eraseJet K) ≫ (nodeJet e b ≫ old) = vB b ≫ br := by
    rw [← Category.assoc,nodeJet_reduces,old_meets_bridge o g]
  exact reduction_kills (nodeJet e b ≫ old) (nodeJet_full e b old (P.point b)) (eraseJet K)
    (vB b) br d P.zero_on_bridge

include C data in
theorem BridgeWindow.centred (cO : C.point = L.O) (i : Fin 3) :
    ∃ (r : PowerSeries K) (x : Γ(Y₀,P.D.val)), pf P.frame i - φₚ r = P.u*x := by
  have : IsClosedImmersion br := bridge_closed g
  obtain ⟨r,k⟩ := C.bridge_centred data cO i
  have d := k P.D.val P.frame
  have z := P.ideal
  rw [Scheme.Hom.ker_apply] at z
  rw [← RingHom.mem_ker,z,Ideal.mem_span_singleton] at d
  exact ⟨r,d⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
