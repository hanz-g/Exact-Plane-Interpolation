import EPIPaperICommonApplicationActualOldEnds

/-! Both old cubics use one frame change at each infinitesimal marker. The multiplier may vary with the marker. -/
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



local notation "inK" => TrivSqZeroExt.inlHom K K
variable {U : (gentleStrict V t).subscheme.Opens}
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
variable (P : BridgeWindow o g L)
local notation "φₚ" => openCoeff π₀ P.D.val

variable (j₃ : (Scheme.Modules.pullback (actualOriginalGentleOldComponent o)).obj
    ((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj ≅ (oldTwist K 3).obj)
    {x y : Γ((gentleStrict V t).subscheme,P.D.val)} {r₁ r₂ : PowerSeries K}
    (h₁ : poleField (actualOriginalGentleConormalBundle a h) L.z L.x L.y P.frame 1 - openCoeff (baseMap (gentleStrict V t) (diskMap V t)) P.D.val r₁ = P.u*x)
    (h₂ : poleField (actualOriginalGentleConormalBundle a h) L.z L.x L.y P.frame 2 - openCoeff (baseMap (gentleStrict V t) (diskMap V t)) P.D.val r₂ = P.u*y)


include h₁ h₂ in
theorem BridgeWindow.compare_at (b : Bool) :
    ∃ a : (DualNumber K)ˣ,
      oldJet (L.oldEntry o j₃ 1 r₁) b = a.val * P.jet b (P.u*x) ∧
      oldJet (L.oldEntry o j₃ 2 r₂) b = a.val * P.jet b (P.u*y) := by
  obtain ⟨a,d⟩ := nodeJet_read e b old j₃ (affinePoleFrame M₀ L.z P.frame)
    (nodeJet_full e b old (P.point b))
  refine ⟨a,?_,?_⟩
  · unfold MarkedRows.RelativePole.oldEntry
    rw [d,read_centre,h₁]
    rfl
  · unfold MarkedRows.RelativePole.oldEntry
    rw [d,read_centre,h₂]
    rfl

include data h₁ h₂ in
theorem BridgeWindow.raw_chart :
    raw (φₚ ∘ L.δ) 1 (P.u*x+φₚ r₁) (P.u*y+φₚ r₂) = 0 ∧
    ∀ b z, P.jet b (φₚ z) = inK (PowerSeries.constantCoeff z) := by
  rw [← h₁,← h₂,sub_add_cancel,sub_add_cancel]
  refine ⟨?_,fun b z => old_jet_coeff o g data b (nodeJet_full e b old (P.point b)) z⟩
  exact PoleRelation.local_raw M₀ L.z L.x L.y π₀ P.frame L.relation

end
end EPI.Incidence.Coble.TwoWeights.Applications
