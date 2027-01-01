import EPIPaperIScalarReadOnCompleteCurve

/-! On the original bridge the distinguished section is everywhere a frame, and any scalar function there is constant. -/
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


include C in
theorem TwoGonMark.bridge_full (cO : C.point = L.O) :
    ⊤ ≤ br ⁻¹ᵁ ((M₀).obj.nonvanishingLocus L.z) := by
  have d := C.disjoint
  rw [cO,L.divisor] at d
  intro x _
  apply ((M₀).notMem_support_zeroIdealSheaf_iff L.z _).mp
  have hd := congrArg Scheme.IdealSheafData.support d
  rw [support_comap,support_top] at hd
  exact fun hx => (show x ∉ (⊥ : TopologicalSpace.Closeds (FiberEquation.center V).subscheme)
    from Set.notMem_empty x) ((SetLike.ext_iff.mp hd x).mp hx)

variable (o g)

include o data in
theorem bridge_coeff (w : ⊤ ≤ br ⁻¹ᵁ U) (s : Γ(Y₀,U)) :
    ∃ r : PowerSeries K, (br).appLE U ⊤ w (s - openCoeff π₀ U r) = 0 := by
  let B := (FiberEquation.center V).subscheme
  let _ : B.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  have : IsIntegral B := IntegralFiber.integral_center a
  have : IsProper (B ↘ Spec (.of K)) := SmoothFiber.center_proper V
  apply constant_along (vB false) br π₀ w _ s
  rw [← old_meets_bridge o g,Category.assoc,old_over_disk o g data,
    ← Category.assoc,(OldNodes.tangent_cut (SlowContacts.separated (opens e))).ground,
    Category.id_comp]

end
end EPI.Incidence.Coble.TwoWeights.Applications
