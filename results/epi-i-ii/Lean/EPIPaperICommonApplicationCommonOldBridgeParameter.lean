import EPIPaperIScalarAffineRoofGenerator
import EPIPaperICommonApplicationBridgeCoordinateIdeal
import EPIPaperIActualOriginalSlowOldThetaOverlapLabelledPoint

/-! The physical old-face collar of the original modification gives a single principal equation of the bridge at both labelled points, in any given neighbourhood. -/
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
local notation "iY" => Scheme.IdealSheafData.subschemeι (gentleStrict V t)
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



variable {U : (gentleStrict V t).subscheme.Opens}
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
open ModifiedChart RadialChart
local notation "closedK" => IsLocalRing.closedPoint K
variable (o g)


include g in
theorem original_pair_chart
    (on : ∀ b : Bool, (N₀ b ≫ old) closedK ∈ U) :
    ∃ D : (Y₀).affineOpens, D.val ≤ U ∧
      (∀ b : Bool, (N₀ b ≫ old) closedK ∈ D.val) ∧
      ∃ u : Γ(Y₀,D.val), (br).ker.ideal D = Ideal.span {u} := by
  obtain ⟨c⟩ := actual_original_old_gentle_collar_frame_data a h
  let d := ProjectiveMarks.lifted a.family.changes
  let l := chooseAll d 0
  let m := ModifiedCentre.initial a h d l 0
  let _ : IsOpenImmersion (RadialChart.entry d l 0) := m.left
  let _ : IsOpenImmersion (within l 0) := m.right
  let p := toModification c.roof (c.charts .old)
  let q := toFace c.roof (c.charts .old)
  have inChart (b : Bool) : iY ((N₀ b ≫ old) closedK) ∈ p.opensRange := by
    refine ⟨(actualOriginalSlowOldCollarLabelPoint c b ≫ c.chart) closedK,?_⟩
    change ((actualOriginalSlowOldCollarLabelPoint c b ≫ c.chart) ≫ p) closedK =
      ((N₀ b ≫ old) ≫ iY) closedK
    rw [Category.assoc,actual_original_slow_old_collar_label_image g b,
      old_meets_bridge o g,Category.assoc,actual_original_gentle_bridge_component_fac g]
  obtain ⟨A,k,f,t,j⟩ := roof_pair_generator p q iY (alphaActualSecondExceptionalIdeal V t)
    c.exceptionalIdealRead (inChart false) (inChart true) (on false) (on true)
  rw [bridge_kernel g] at j
  exact ⟨A,k,Bool.rec f t,j⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
