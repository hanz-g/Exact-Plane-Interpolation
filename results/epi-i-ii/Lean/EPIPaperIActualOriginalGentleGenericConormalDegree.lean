import EPIPaperIActualOriginalGentleGenericConormal
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The actual conormal of the same gentle total has degree +1 on the original geometric generic fibre. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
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
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

theorem actual_original_gentle_generic_conormal_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0) :
    ∃ q : (FiberEquation.curve v 6 s).subscheme ⟶ (gentleStrict V t).subscheme,
      IsPullback q (curveMap v 6 s) (baseMap (gentleStrict V t) (diskMap V t))
        (PlaneBase.ofRing (genericMap K)) ∧
      (((InvertibleSheaf.pullback q).obj
        (conormalBundle (actual_gentle_strict_cartier a h))).eulerDegree (Geometric K)) = 1 := by
  obtain ⟨q,hq,hclass⟩ := actual_original_gentle_generic_conormal a h hμ d N
  let C := FiberEquation.curve v 6 s
  have : IsIntegral C.subscheme := hi.2
  have : IsProper (C.subscheme ↘ Spec (.of (Geometric K))) := hs.2
  have : SmoothOfRelativeDimension 1 (C.subscheme ↘ Spec (.of (Geometric K))) := hs.1
  have := LocallyOfFiniteType.isLocallyNoetherian (C.subscheme ↘ Spec (.of (Geometric K)))
  have := finite_cohomology_of_isProper (Geometric K) (InvertibleSheaf.trivial C.subscheme).obj 0
  have := finite_cohomology_of_isProper (Geometric K) (InvertibleSheaf.trivial C.subscheme).obj 1
  have hn := N.gentle.degree (a:=0) he
  change ((conormalBundle N.gentle.cartier).dual.eulerDegree (Geometric K)) =
    -(1 : ℤ) - 0 at hn
  rw [InvertibleSheaf.eulerDegree_dual] at hn
  have hdeg : (conormalBundle N.gentle.cartier).eulerDegree (Geometric K) = 1 := by omega
  refine ⟨q,hq,?_⟩
  have z := congrArg (LineBundleClass.eulerDegree (Geometric K)) hclass
  rw [LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,hdeg] at z
  exact z

end
end EPI.Incidence.Coble.ActualSecondGeometry
