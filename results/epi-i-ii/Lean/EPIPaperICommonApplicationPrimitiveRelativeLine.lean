import EPIPaperICommonApplicationOriginalLiftedPoint
import EPIPaperICommonApplicationFlatNonzero

/-! On the chosen slow family every extension of a degree-one line on the geometric fibre has a primitive section, before any multidegree computation. -/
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
local notation "i₀" => actualGentleCentralToTotal V t
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)

include data j in
theorem relative_primitive (hd : E.eulerDegree κ = 1) :
    ∃ z : Γ(M.obj,⊤), (i₀).pullbackSections M.obj ⊤ z ≠ 0 := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : IsProper π₀ := data.family.proper
  have : Flat π₀ := data.family.flat
  obtain ⟨p⟩ := rational_trace A.meet
  obtain ⟨s,u⟩ := degree_one_nonzero p.base A.genusS hd
  have : Module.Flat (PowerSeries K) κ := Module.Flat.trans (PowerSeries K) (Laurent K) κ
  have e : algebraMap (PowerSeries K) κ = genericMap K :=
    IsScalarTower.algebraMap_eq (PowerSeries K) (Laurent K) κ
  have sq : IsPullback L.q (A.G.ideal.subscheme ↘ Spec (.of κ)) π₀
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) κ))) := by
    rw [e,same_generic K]
    exact L.square
  obtain ⟨w,n⟩ := nonzero_before_base_change (E:=E) π₀ sq M j u
  exact primitive_on_fibre π₀ M
    (CurveEuler.central_square (e:=rfl) data.central (gentleStrict V t)) n

end
end EPI.Incidence.Coble.TwoWeights.Applications
