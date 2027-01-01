import EPIPaperICommonApplicationTwoGonOldCut
import EPIPaperIActualOriginalGentleCentralZeroScheme
import EPIPaperIActualSlowTwoGonNormalizedEdge

/-! Any primitive section of multidegree (1,0) on the actual strict family has a unique closed zero on the old ruling, disjoint from both original labelled nodes. -/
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
variable {V : Cover T s}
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
local notation "P₀" => ProjCoordinates.space K 1
local notation "F₀" => gentleStrict V t ⊔ SpecialUnion.special V t
local notation "old" => actualOriginalGentleOldComponent o
local notation "br" => actualOriginalGentleBridgeComponent g
local notation "i₀" => actualGentleCentralToTotal V t

theorem old_ground :
    actualGentleCentralOld o ≫ (F₀).subscheme ↘ Spec (.of K) =
      ProjCoordinates.ground K 1 := by
  let f := actualGentleCentralOld o
  have hf : f ≫ (F₀).subschemeι = gentlePiece a h := IsClosedImmersion.lift_fac _ _ _
  have b : f ≫ (F₀).subscheme ↘ Spec (.of K) = ProjCoordinates.ground K 1 := by
    change f ≫ (F₀).subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K) = _
    rw [← Category.assoc,hf,gentlePiece,Category.assoc,CurveEuler.old_ground,
      SpecialUnion.direction,MarkLine.directionMap,Category.assoc,MarkLine.ground]
  exact b

theorem actual_old_cut (nz : (i₀).pullbackSections M.obj ⊤ z ≠ 0) :
    let _ : (P₀).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback old).obj M).eulerDegree K = 1 →
    ((InvertibleSheaf.pullback br).obj M).eulerDegree K = 0 →
    let I := M.zeroIdealSheaf z
    IsIso ((I.comap i₀).subschemeι ≫ (F₀).subscheme ↘ Spec (.of K)) ∧
      Nonempty (RationalSection K (I.comap old)) ∧ I.comap br = ⊤ ∧
      ∀ b : Bool, (I.comap old).comap
        (OldNodes.tangentPoint (SlowContacts.separated (opens e)) b) = ⊤ := by
  intro aP aC da db I
  let C := (FiberEquation.center V).subscheme
  have : IsIntegral C := IntegralFiber.integral_center a
  have : IsProper (C ↘ Spec (.of K)) := SmoothFiber.center_proper V
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := SmoothFiber.center_smooth a
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have : IsIntegral P₀ := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have : IsProper (P₀ ↘ Spec (.of K)) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (P₀ ↘ Spec (.of K)) := ProperBridge.smooth_space K 1
  obtain ⟨ho,hb,hu,hw,hcov⟩ := actual_original_gentle_central_factors o g
  have b := old_ground o
  obtain ⟨l,r,hl,hs,inj⟩ := actual_original_gentle_component_nodes o g
  obtain ⟨j,k,hb',p⟩ := old_cut (star K) ho hb b hcov hl
    (fun H => Bool.false_ne_true (inj H)) da db nz
  refine ⟨j,p,k,fun d => ?_⟩
  have : IsClosedImmersion (gentlePiece a h) := (SpecialUnion.embeddings a h).2
  have H : l d = OldNodes.tangentPoint (SlowContacts.separated (opens e)) d := by
    apply (cancel_mono (gentlePiece a h)).mp
    have y : old ≫ (gentleStrict V t).subschemeι = gentlePiece a h :=
      IsClosedImmersion.lift_fac _ _ _
    exact ((congrArg (fun f => l d ≫ f) y.symm).trans ((Category.assoc _ _ _).symm.trans (hs d))).trans
      (RulingPoint.actual_slow_two_gon_edge_same_original_labels g d).2.symm
  rw [← H]
  exact hb' d

end
end EPI.Incidence.Coble.TwoWeights.Applications
