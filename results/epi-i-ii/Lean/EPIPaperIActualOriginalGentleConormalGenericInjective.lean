import EPIPaperIActualOriginalGentleGenericConormalDegree
import EPIPaperIActualOriginalGentleBridgeConormalDegree
import EPIPaperIThicknessSmoothing
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.RingTheory.RegularLocalRing.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The original gentle total is integral: the same geometric generic fibre is integral and dominant by flat openness; the actual total is reduced by its proved regularity. Native conormal sections therefore inject into this very same geometric generic fibre. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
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

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

theorem actual_original_gentle_conormal_generic_injective
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    let M := actualOriginalGentleConormalBundle a h
    ∃ q : (FiberEquation.curve v 6 s).subscheme ⟶ (gentleStrict V t).subscheme,
      IsPullback q (curveMap v 6 s) (baseMap (gentleStrict V t) (diskMap V t))
        (PlaneBase.ofRing (genericMap K)) ∧
      IsIntegral (gentleStrict V t).subscheme ∧ IsDominant q ∧
      ((InvertibleSheaf.pullback q).obj M).eulerDegree (Geometric K) = 1 ∧
      Function.Injective (q.pullbackSections M.obj ⊤) := by
  intro M
  obtain ⟨q,hq,hdeg⟩ := actual_original_gentle_generic_conormal_degree a h hμ d N hi hs he
  let D := gentleStrict V t
  let C := FiberEquation.curve v 6 s
  let p := baseMap D (diskMap V t)
  have : IsProper p := data.family.proper
  have : Flat p := data.family.flat
  have : IsIntegral C.subscheme := hi.2
  have : IsDominant (PlaneBase.ofRing (genericMap K)) := by
    apply isDominant_iff_genericPoint_eq.mpr
    rw [genericPoint_eq_bot_of_affine (.of (Geometric K)),
      genericPoint_eq_bot_of_affine (.of (PowerSeries K))]
    apply PrimeSpectrum.ext
    change Ideal.comap (genericMap K) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (generic_inj K)
  have : IsDominant q := IsDominant.of_isPullback_of_isOpenMap hq.flip p.isOpenMap
  have : TauCeti.AlgebraicGeometry.IsRegular D.subscheme := data.regular
  have : ∀ x : D.subscheme, _root_.IsReduced (D.subscheme.presheaf.stalk x) :=
    fun x => inferInstance
  have : IsReduced D.subscheme := isReduced_of_isReduced_stalk D.subscheme
  have : IrreducibleSpace D.subscheme := q.irreducibleSpace_of_isDominant
  have : IsIntegral D.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D.subscheme M.obj := M.property
  exact ⟨q,hq,inferInstance,inferInstance,hdeg,
    q.pullbackSections_injective_of_isDominant (M := M.obj) ⊤⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
