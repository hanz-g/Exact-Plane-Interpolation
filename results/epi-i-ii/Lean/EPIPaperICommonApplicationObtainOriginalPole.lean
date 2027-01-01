import EPIPaperICommonApplicationCommonLaurent
import EPIPaperICommonApplicationSameFibreDense
import EPIPaperIActualOriginalGentleDegreeThreeProjectiveMap
import EPIPaperIActualOriginalGentlePrimitiveChartCubicKernel
import EPIPaperIActualOriginalGentleOriginGeometricFieldPoint

/-! Choose the original relative divisor, the two primitive sections and the actual six constants, and keep their marked geometric projection fixed. -/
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
variable (A : MarkedRows v f s)
variable {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
local notation "G" => A.G.ideal.subscheme
local notation "Y₀" => Scheme.IdealSheafData.subscheme (gentleStrict V t)
local notation "π₀" => baseMap (gentleStrict V t) (diskMap V t)
local notation "M₀" => actualOriginalGentleConormalBundle a h
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
local notation "κ" => Geometric K
local notation "γ" => PlaneBase.ofRing (genericMap K)

attribute [local instance] baseLaurent
theorem MarkedRows.original_pole_on
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (q : G ⟶ Y₀)
    (sq : IsPullback q (G ↘ Spec (.of κ)) π₀ γ)
    (j : (Scheme.Modules.pullback q).obj (M₀).obj ≅ (conormalBundle A.G.cartier).obj) :
    ∃ L : A.RelativePole M₀ π₀, L.q = q := by
  obtain ⟨z,hz,hf,hI,_,O,hO,hk,x,hx,y,hy,_⟩ :=
    actual_original_gentle_degree_three_projective_map o m g hμ d N hi hs he data
  obtain ⟨c,_,l,eq,_⟩ :=
    actual_original_gentle_primitive_chart_cubic_kernel
      o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  obtain ⟨_,u,w,b⟩ :=
    actual_original_gentle_origin_geometric_field_point data z hf O hO hk x hx y hy
  have nz : z ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at hz
    exact hz rfl
  have inj := A.same_fibre_injective q sq data M₀
  rw [same_generic K] at sq u w b
  exact ⟨⟨q,sq,j,z,x,y,O,hO,hk,fun H => nz (inj (H.trans
    ((q.pullbackSections (M₀).obj ⊤).map_zero).symm)),u,w,b,c,l,eq⟩,rfl⟩

theorem MarkedRows.original_pole
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    Nonempty (A.RelativePole M₀ π₀) := by
  obtain ⟨q,sq,⟨j⟩⟩ := A.same_fibre hμ d N
  obtain ⟨L,_⟩ := A.original_pole_on o m g hμ d N hi hs he data q sq j
  exact ⟨L⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
