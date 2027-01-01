import EPIPaperICommonApplicationTwoOldJetComparisons

/-! Produce the old jets, the original Weierstrass relation and all the lift readbacks in the same affine coordinate ring. -/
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



variable {U : (gentleStrict V t).subscheme.Opens}
variable {o g L} {r₀ : RationalSection (Z:=A.G.ideal.subscheme) (Geometric K) Icut}
    (C : TwoGonMark o g L (J:=Icut) H r₀)
variable (P : BridgeWindow o g L)
local notation "φₚ" => openCoeff π₀ P.D.val

variable (j₃ : (Scheme.Modules.pullback (actualOriginalGentleOldComponent o)).obj
    ((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj ≅ (oldTwist K 3).obj)


include C data j₃ in
theorem BridgeWindow.chart (prim : L.Primitive) (cO : C.point = L.O) :
    ∃ (x y : Γ(Y₀,P.D.val)) (p : OldJets (K:=K) P.u x y) (c : p.Chart L.δ),
      p.origin = C.coordinate ∧ L.OldReads o c := by
  obtain ⟨r₁,x,h₁⟩ := P.centred data C cO 1
  obtain ⟨r₂,y,h₂⟩ := P.centred data C cO 2
  obtain ⟨n,f,t,v⟩ := C.cubic_conditions j₃ prim cO r₁ r₂
  let p : OldJets (K:=K) P.u x y := {
    X := L.oldEntry o j₃ 1 r₁
    Y := L.oldEntry o j₃ 2 r₂
    origin := C.coordinate
    unit := n
    nonzero := f
    zero := t
    basefree := v
    j := P.jet
    vanishes := P.end_zero
    compare := fun b => by
      obtain ⟨a,s⟩ := P.compare_at j₃ h₁ h₂ b
      exact ⟨a.val,s⟩ }
  obtain ⟨q,d⟩ := P.raw_chart data h₁ h₂
  let c : p.Chart L.δ := ⟨φₚ,P.t,P.prime,P.reduced,P.base,r₁,r₂,q,d⟩
  exact ⟨x,y,p,c,rfl,L.read_on_old o c j₃ rfl rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
