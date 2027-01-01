import EPIPaperIActualFastScalarRelativeLineClass
import EPINativeOriginalSwiftBridgeSecondExceptionalDegree
import EPINativeActualOldCenterSignedRestrictionDegree
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! The same actual relative scalar line has degree zero on each original swift bridge. The
original center and bridge degrees and the actual diagram projection determine this directly. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.ModifiedCentre (Old)
open EPI.Incidence.Coble.RulingPoint
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

theorem actual_fast_scalar_bridge_degree
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (D : Div) (j : Fin 11) :
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback (ψ j)).obj
      (actualFastScalarRelativeLine a t D)).eulerDegree K = 0 := by
  intro overZ
  let Z := (FiberEquation.center V).subscheme
  let : Z.Over (Spec (.of K)) := overZ
  let : IsIntegral Z := IntegralFiber.integral_center a
  let : ConnectedSpace Z := inferInstance
  let : IsProper (Z ↘ Spec (.of K)) := SmoothFiber.center_proper V
  let : SmoothOfRelativeDimension 1 (Z ↘ Spec (.of K)) := SmoothFiber.center_smooth a
  let : RelativeDimensionLE 1 (Z ↘ Spec (.of K)) :=
    relativeDimensionLE_of_smoothOfRelativeDimension 1 (Z ↘ Spec (.of K))
  let L : InvertibleSheaf (Surface W) :=
    actualRelativeMarkedWholeLine (ProjectiveMarks.lifted a.family.changes) D
  let E : InvertibleSheaf (AlphaActualSecond V t) :=
    (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  let c₀ : Z ⟶ central e := (FiberEquation.center V).subschemeι
  let L₀ : LineBundleClass (Surface W) := mk L
  let S : LineBundleClass (central e) := Lattice.signed (sites_injective e) D
  let A : LineBundleClass Z := LineBundleClass.pullback (c₀ ≫ t) L₀
  let B : LineBundleClass Z := LineBundleClass.pullback (ψ j) (mk E)
  have hL : LineBundleClass.pullback t L₀ = S :=
    (actual_relative_whole_line_pullback_class (ProjectiveMarks.lifted a.family.changes)
      PowerSeries.constantCoeff t h D).trans
      (actual_relative_whole_field_class (sites_injective e) h.apart D)
  have hAclass : A = LineBundleClass.pullback c₀ S :=
    (LineBundleClass.pullback_comp c₀ t L₀).symm.trans
      (congrArg (LineBundleClass.pullback c₀) hL)
  have hPair : pair D EPI.Incidence.Coble.J = -2*Kdot D := by
    exact (congrArg (pair D) marked_J).trans (scale_pair D canonical (-2))
  have hA : eulerDegree K A = -2*Kdot D :=
    (congrArg (eulerDegree K) hAclass).trans
      ((actual_original_old_center_signed_degree a h D).trans hPair)
  have hB : eulerDegree K B = 2 := by
    change eulerDegree K (LineBundleClass.pullback (ψ j) (mk E)) = _
    rw [pullback_mk,eulerDegree_mk]
    exact actual_swift_bridge_second_exceptional_degree o l d r g j
  have hAbove : ψ j ≫ alphaActualSecondProjection V t = c₀ ≫ t :=
    g.swift.above j
  have hClass : LineBundleClass.pullback (ψ j) (mk (actualFastScalarRelativeLine a t D)) =
      A * B ^ Kdot D := by
    rw [actual_fast_scalar_relative_mk]
    change LineBundleClass.pullback (ψ j)
      (LineBundleClass.pullback (alphaActualSecondProjection V t) L₀ * (mk E) ^ Kdot D) = _
    rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_zpow,
      LineBundleClass.pullback_comp,hAbove]
  rw [← eulerDegree_mk,← pullback_mk,hClass,eulerDegree_mul_of_smooth,
    eulerDegree_zpow_of_isIntegral,hA,hB]
  ring

end
end EPI.Incidence.Coble.ActualSecondGeometry
