import EPIPaperICommonApplicationCartierFromOneOutsidePoint
import EPIPaperICommonApplicationPlaneRatioCharacters

/-! Two Cartier cuts on the actual total curve, using the very same old component -/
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

local notation "P₀" => ProjCoordinates.space K 1
local notation "old" => actualOriginalGentleOldComponent o
attribute [local instance] baseLaurent geometricAlgebraic
variable (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
local notation "pr₂" => alphaActualSecondProjection V t
local notation "iY" => Scheme.IdealSheafData.subschemeι (gentleStrict V t)
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor




variable {U : (gentleStrict V t).subscheme.Opens}

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.FirstNormalNativeLine
variable (normalIso : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hn : ∀ i : Bool, actualOriginalPairZeroBinaryEndpoint K e i ≫ normalIso.inv =
      OldNodes.slow V (FiberEquation.Over.apart h) i)
    (hν : (normalIso.inv ≫ (FiberEquation.center V).subschemeι) ≫
      BlowCenter.down (specialList e) = actualOriginalMarkedSexticToPlane K e)
local notation "π₁" => (iY ≫ pr₂)
local notation "I₁" => ExceptionalWeight.point W
local notation "d₁" => ProjectiveMarks.lifted a.family.changes
open EPI.Elliptic.MarkedCubic
open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
open SectionCurve (Oplus)
local notation "A₁" => Scheme.IdealSheafData.comap (frontIdeal (PowerSeries K)) (π₁ ≫ down W)
local notation "Pc" => LineBundleClass.pullback (π₁ ≫ down W)
  (LineBundleClass.mk (Oplus (PowerSeries K) 2 1))
variable [IsIntegral (gentleStrict V t).subscheme]

include o in
theorem pulled_front : ∃ c : (A₁).IsEffectiveCartier, mk c.toInvertibleSheaf = Pc⁻¹ := by
  have : IsIntegral P₀ := proj_integral K 1
  obtain ⟨y⟩ := (inferInstance : Nonempty P₀)
  have z : (frontIdeal (PowerSeries K)).comap (old ≫ π₁ ≫ down W) = ⊤ := by
    rw [← Category.assoc,comap_comp,old_misses_front o]
  exact pull_section (M:=Oplus (PowerSeries K) 2 1)
    (s:=SectionCurve.form (frontPoly (PowerSeries K))) y z

include o in
theorem pulled_mark (j : Fin 9) :
    ((I₁ (indexOf j)).comap π₁).IsEffectiveCartier := by
  have : IsIntegral P₀ := proj_integral K 1
  obtain ⟨y⟩ := (inferInstance : Nonempty P₀)
  exact pull_cartier y (ExceptionalWeight.one_component d₁ (indexOf j)).isEffectiveCartier
    (old_misses_other o j)

include o in
theorem ratio_pulled (j : Fin 9)
    (c : (A₁).IsEffectiveCartier) (hc : mk c.toInvertibleSheaf = Pc⁻¹) :
    LineBundleClass.pullback π₁ (markClass d₁ (planeRatio j)) =
      mk (TauCeti.isEffectiveCartier_pow (pulled_mark o j) 3).toInvertibleSheaf /
        mk c.toInvertibleSheaf := by
  rw [ratio_class,LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,
    LineBundleClass.pullback_pow,mk_toInvertibleSheaf_pow (pulled_mark o j) 3,hc,div_inv_eq_mul,mul_comm]
  exact congrArg (· ^ 3 * Pc)
    ((ExceptionalWeight.one_component d₁ (indexOf j)).isEffectiveCartier.pullback_mk_toInvertibleSheaf
      (pulled_mark o j))

end
end EPI.Incidence.Coble.TwoWeights.Applications
