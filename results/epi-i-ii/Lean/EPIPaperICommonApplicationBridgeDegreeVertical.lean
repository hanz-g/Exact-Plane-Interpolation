import EPIPaperICommonApplicationBridgeClassVertical
import EPIPaperICommonApplicationOldDegreeVertical

/-! The actual bridge has degree twice the difference from the canonical correction. This characterizes the exponent uniquely. -/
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
local notation "J₆" => EPI.Incidence.Coble.J
local notation "D₀" => actualOldExceptionalIdealClass 0
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)

theorem marked_bridge_pair (D : Div) (n : ℤ) :
    pair (D - n • D₀) J₆ = 2 * (n - Kdot D) := by
  have e₀ : pair D₀ J₆ = -2 := by
    change 0 * 6 - ∑ i : Ten, (if i = 0 then (1 : ℤ) else 0)*2 = -2
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · norm_num
    · intro i _ hi
      simp [hi]
  rw [sub_eq_add_neg,pair_add,pair_neg,pair_scale,e₀,marked_J,scale_pair,Kdot]
  ring

include data in
theorem vertical_bridge_degree (m : OldNodes.Marking o) (D : Div) (n : ℤ) :
    bridgeDegree g (verticalOnCurve a t D n) = 2 * (n - Kdot D) := by
  let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  unfold bridgeDegree
  refine (congrArg (LineBundleClass.eulerDegree K) (vertical_bridge o g data m D n)).trans ?_
  exact (actual_original_old_center_signed_degree a h (D - n • D₀)).trans (marked_bridge_pair D n)

include data in
theorem balanced_iff (m : OldNodes.Marking o) (D : Div) (n : ℤ) :
    bridgeDegree g (verticalOnCurve a t D n) = 0 ↔ n = Kdot D := by
  rw [vertical_bridge_degree o g data m D n]
  omega

end
end EPI.Incidence.Coble.TwoWeights.Applications
