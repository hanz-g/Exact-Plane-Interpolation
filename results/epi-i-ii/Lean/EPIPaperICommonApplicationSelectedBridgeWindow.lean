import EPIPaperICommonApplicationCommonOldBridgeParameter
import EPIPaperICommonApplicationOriginalTimeIdeal
import EPIPaperIScalarSimpleBridgeTime

/-! The one open at both nodes carries a simple prime bridge factor of the original time parameter. -/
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
local notation "F₀" => gentleStrict V t ⊔ SpecialUnion.special V t
local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
local notation "i₀" => actualGentleCentralToTotal V t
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
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor



local notation "vB" => OldNodes.slow V (FiberEquation.Over.apart h)
variable {U : (gentleStrict V t).subscheme.Opens}
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
local notation "closedK" => IsLocalRing.closedPoint K
local notation "ζ₀" => PowerSeries.X (R:=K)


variable (o g L)

structure BridgeWindow where
  D : (Y₀).affineOpens
  frame : D.val ≤ (M₀).obj.nonvanishingLocus L.z
  point : ∀ b : Bool, (N₀ b ≫ old) closedK ∈ D.val
  u : Γ(Y₀,D.val)
  ideal : (br).ker.ideal D = Ideal.span {u}
  t : Γ(Y₀,D.val)
  prime : Prime u
  base : openCoeff π₀ D.val ζ₀ = u*t
  reduced : ¬ u ∣ t

variable {o g L}

include C data in
theorem TwoGonMark.window (cO : C.point = L.O) : Nonempty (BridgeWindow o g L) := by
  have on (b : Bool) : (N₀ b ≫ old) closedK ∈ (M₀).obj.nonvanishingLocus L.z := by
    rw [old_meets_bridge o g]
    exact C.bridge_full cO (TopologicalSpace.Opens.mem_top _)
  obtain ⟨D,k,y,u,h⟩ := original_pair_chart o g on
  have n : Nonempty (br ⁻¹ᵁ D.val) := by
    refine ⟨⟨vB false closedK,?_⟩⟩
    change (vB false ≫ br) closedK ∈ D.val
    rw [← old_meets_bridge o g]
    exact y false
  have : IsClosedImmersion br := bridge_closed g
  have : IsIntegral Y₀ := L.integral_total data
  have : AlgebraicGeometry.IsReduced (F₀).subscheme := g.reduced.2
  have : IsIntegral (FiberEquation.center V).subscheme := IntegralFiber.integral_center a
  obtain ⟨p,t,e,z⟩ := time_along_component π₀ L.O i₀ br (actualGentleCentralBridge o g)
    (actual_original_gentle_central_factors o g).2.1 L.overBase PowerSeries.X_ne_zero
    (central_time_ideal data) D u h n
  exact ⟨⟨D,k,y,u,h,t,p,e,z⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
