import EPIPaperICommonApplicationUniqueOneZeroClass

/-! Both component degrees are additive on the entire Picard group of the original total curve. The same conormal realizes the shift by (1,0). -/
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
local notation "P₀" => ProjCoordinates.space K 1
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

theorem old_degree_mul (C J : LineBundleClass Y₀) :
    oldDegree o (C*J) = oldDegree o C + oldDegree o J := by
  let _ : (P₀).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have : IsIntegral P₀ := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have : IsProper (P₀ ↘ Spec (.of K)) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (P₀ ↘ Spec (.of K)) := ProperBridge.smooth_space K 1
  unfold oldDegree
  rw [LineBundleClass.pullback_mul,LineBundleClass.eulerDegree_mul_of_smooth]

theorem bridge_degree_mul (C J : LineBundleClass Y₀) :
    bridgeDegree g (C*J) = bridgeDegree g C + bridgeDegree g J := by
  let B := (FiberEquation.center V).subscheme
  let _ : B.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
  have : IsIntegral B := IntegralFiber.integral_center a
  have : IsProper (B ↘ Spec (.of K)) := SmoothFiber.center_proper V
  have : SmoothOfRelativeDimension 1 (B ↘ Spec (.of K)) := SmoothFiber.center_smooth a
  unfold bridgeDegree
  rw [LineBundleClass.pullback_mul,LineBundleClass.eulerDegree_mul_of_smooth]

include data in
theorem conormal_extension (m : OldNodes.Marking o) :
    L.ExtendsAs o g (mk M₀) (conormalBundle A.G.cartier) := by
  refine ⟨(LineBundleClass.pullback_mk L.q M₀).trans (mk_eq_mk_iff.mpr ⟨L.iso⟩),?_,?_⟩
  · rw [oldDegree,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk]
    exact actual_original_gentle_old_conormal_degree o
  · rw [bridgeDegree,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk]
    exact actual_original_gentle_bridge_conormal_degree o m g data.family

end
end EPI.Incidence.Coble.TwoWeights.Applications
