import EPIPaperICommonApplicationSameFibre

/-! The chosen projection of the marked curve is dominant. This works for every invertible sheaf on the strict total and uses no second choice of projection. -/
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
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.Hartogs
variable (q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme)
    (hq : IsPullback q (A.G.ideal.subscheme ↘ Spec (.of (Geometric K)))
      (baseMap (gentleStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)

include hq data in
theorem MarkedRows.same_fibre_integral : IsIntegral Y₀ ∧ IsDominant q := by
  let p := π₀
  have : IsProper p := data.family.proper
  have : Flat p := data.family.flat
  have : IsIntegral G := A.integralS
  have : IsDominant (PlaneBase.ofRing (genericMap K)) := by
    apply isDominant_iff_genericPoint_eq.mpr
    rw [genericPoint_eq_bot_of_affine (.of (Geometric K)),
      genericPoint_eq_bot_of_affine (.of (PowerSeries K))]
    apply PrimeSpectrum.ext
    change Ideal.comap (genericMap K) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (generic_inj K)
  have : IsDominant q := IsDominant.of_isPullback_of_isOpenMap hq.flip p.isOpenMap
  have : TauCeti.AlgebraicGeometry.IsRegular Y₀ := data.regular
  have : ∀ x : Y₀, _root_.IsReduced ((Y₀).presheaf.stalk x) :=
    fun x => inferInstance
  have : IsReduced Y₀ := isReduced_of_isReduced_stalk _
  have : IrreducibleSpace Y₀ := q.irreducibleSpace_of_isDominant
  have : IsIntegral Y₀ := isIntegral_of_irreducibleSpace_of_isReduced _
  exact ⟨inferInstance,inferInstance⟩

include hq data in
theorem MarkedRows.same_fibre_injective (M : InvertibleSheaf Y₀) :
    Function.Injective (q.pullbackSections M.obj ⊤) := by
  obtain ⟨i,y⟩ := A.same_fibre_integral q hq data
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y₀ M.obj := M.property
  exact q.pullbackSections_injective_of_isDominant (M := M.obj) ⊤

end
end EPI.Incidence.Coble.TwoWeights.Applications
