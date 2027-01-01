import EPIPaperICommonApplicationTransportConormal
import EPIPaperIActualOriginalGentleConormalGenericInjective

/-! The conormal isomorphism on the marked row curve, with its own defining ideal and the actual strict transform of the slow curve. -/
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

theorem MarkedRows.same_fibre (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SamePair v f s) :
    ∃ q : G ⟶ Y₀, IsPullback q (G ↘ Spec (.of (Geometric K))) π₀
        (PlaneBase.ofRing (genericMap K)) ∧
      Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback q).obj (M₀).obj ≅
        (conormalBundle A.G.cartier).obj) := by
  obtain ⟨q,hq,j⟩ := actual_original_gentle_generic_conormal a h hμ d N
  exact transport_conormal A.curveS.symm N.gentle.cartier A.G.cartier
    (BlowCenter.family (coordsOf v)) π₀ (PlaneBase.ofRing (genericMap K)) M₀ q hq j

end
end EPI.Incidence.Coble.TwoWeights.Applications
