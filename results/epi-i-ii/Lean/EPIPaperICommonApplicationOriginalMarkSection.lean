import EPIPaperICommonApplicationActualResidualExtension

/-! Record an actual section of the original total curve together with its two specializations, Cartier class and avoidance of both nodes. -/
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
local notation "κ" => Geometric K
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
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
local notation "γη" => Spec.map (CommRingCat.ofHom (genericScalars K (Geometric K)))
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
variable {J : A.G.ideal.subscheme.IdealSheafData}

abbrev oldProjectiveOver (F : Type u) [Field F] :
    (ProjCoordinates.space F 1).Over (Spec (.of F)) := ⟨ProjCoordinates.ground F 1⟩

attribute [local instance] oldProjectiveOver

structure TwoGonMark (H : LineBundleClass Y₀)
    (r : RationalSection κ J) where
  point : Spec (.of (PowerSeries K)) ⟶ Y₀
  base : point ≫ π₀ = 𝟙 _
  cartier : point.ker.IsEffectiveCartier
  ideal : mk cartier.toInvertibleSheaf = H⁻¹
  disjoint : point.ker.comap br = ⊤
  away : ∀ b : Bool, (point.ker.comap old).comap
    (OldNodes.tangentPoint (SlowContacts.separated (opens e)) b) = ⊤
  onOld : RationalSection K (point.ker.comap old)
  closed : onOld.x ≫ old = k₀ ≫ point
  geometric : r.x ≫ L.q = γη ≫ point

include data in
theorem mark_from_class (u : L.ExtendsAs o g H E) (hd : E.eulerDegree κ = 1) :
    ∃ z : Γ(E.obj,⊤), z ≠ 0 ∧
      ∃ r : RationalSection κ (E.zeroIdealSheaf z),
        r.x (IsLocalRing.closedPoint κ) ∉ E.obj.nonvanishingLocus z ∧
        Nonempty (TwoGonMark o g L H r) := by
  obtain ⟨Q,p,⟨d,h⟩,f,w,⟨b,k⟩,z,n,r,v,j⟩ := class_lifts o g L data u hd
  exact ⟨z,n,r,v,⟨⟨Q,p,d,h,f,w,b,k,j⟩⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
