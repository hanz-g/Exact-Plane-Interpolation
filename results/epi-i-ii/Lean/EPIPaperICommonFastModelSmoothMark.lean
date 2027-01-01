import EPIPaperICommonFastModelSmoothOffUnion
import EPIPaperIActualOriginalSwiftScalarCentral

/-! I, §7.1. On the prescribed 22-node model, find a smooth affine neighbourhood of the original crossing. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]

section
/-! I, §§2,7.1. The chosen horizontal crossing misses every other component of the special fibre. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}




open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}

theorem other_components (o : Old a h)
    (m : (alphaActualSecondExceptionalIdeal V t).comap (σ ≫ (swiftStrict V t).subschemeι) = ⊤)
    (j : Ten) (w : SpecOf K ⟶ ProjCoordinates.space K 1)
    (r : w ≫ swiftPiece a h j = origin K ≫ σ ≫ (swiftStrict V t).subschemeι) :
    ∃ R : (AlphaActualSecond V t).IdealSheafData,
      swiftStrict V t ⊔ SpecialUnion.special V t = (swiftPiece a h j).ker ⊓ R ∧
      (w ≫ swiftPiece a h j) (closedPoint K) ∉ R.support := by
  refine isolate (fun i => (swiftPiece a h i).ker) j (SpecialUnion.fibres o).1 ?_ ?_
  · intro i u v
    have : IsClosedImmersion (swiftPiece a h i) := (SpecialUnion.embeddings a h).1 _
    change _ ∈ ((swiftPiece a h i).ker.support : Set (AlphaActualSecond V t)) at v
    rw [Scheme.Hom.support_ker,(swiftPiece a h i).isClosedEmbedding.isClosed_range.closure_eq] at v
    exact Set.disjoint_left.mp (TwoBranches.separate_old a h i j u) v (Set.mem_range_self _)
  · intro v
    apply ((comap_eq_top_iff _ _).mp m).ge (Set.mem_univ (origin K (closedPoint K)))
    rw [r] at v
    exact support_antitone (show alphaActualSecondExceptionalIdeal V t ≤ swiftBridge V t
      from le_sup_right) v

theorem main_ground (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    swiftPiece a h (OldNodes.position none) ≫ diskMap V t ≫ CurveEuler.fieldMap K =
      ProjCoordinates.ground K 1 := by
  have hg : alphaActualSecondOldLift a h ≫ diskMap V t ≫ CurveEuler.fieldMap K =
      BlowCenter.family (specialList e) := CurveEuler.old_ground a h
  rw [OldNodes.at_first,swiftPiece,Category.assoc,hg,SpecialUnion.parametrization,ite_eq_left rfl]
  exact StrictLine.lifted_ground h.apart
end

section
/-! I, §7.1. There is an actual affine smooth chart around the entire marked section on the original fast smoothing. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}




open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
attribute [local instance] CurveEuler.groundOver
open SpecialUnion (oldIdeal swiftJoin)
open Thickness (SmoothingData)
variable (data : SmoothingData (diskMap V t) (swiftStrict V t) (oldIdeal a h)
  (alphaActualSecondExceptionalIdeal V t) (swiftJoin a h) (SpecialUnion.special V t) 22)
include data

theorem smooth_chart (o : Old a h)
    (m : (alphaActualSecondExceptionalIdeal V t).comap (σ ≫ (swiftStrict V t).subschemeι) = ⊤)
    (w : SpecOf K ⟶ ProjCoordinates.space K 1)
    (r : w ≫ swiftPiece a h (OldNodes.position none) = origin K ≫ σ ≫ (swiftStrict V t).subschemeι) :
    ∃ U : (swiftStrict V t).subscheme.affineOpens, ⊤ ≤ σ ⁻¹ᵁ U.val ∧
      SmoothOfRelativeDimension 1 (U.val.ι ≫ baseMap (swiftStrict V t) (diskMap V t)) := by
  have := data.family.proper
  have := data.family.flat
  have := data.regular
  let Y := swiftStrict V t ⊔ SpecialUnion.special V t
  let i := (swiftStrict V t).subschemeι
  let j := actualSwiftScalarCentralToTotal V t
  let l := swiftPiece a h (OldNodes.position none)
  have : IsClosedImmersion l := (SpecialUnion.embeddings a h).1 _
  have sq : IsPullback j (Y.subscheme ↘ Spec (.of K))
      (baseMap (swiftStrict V t) (diskMap V t)) (origin K) :=
    CurveEuler.central_square (e:=rfl) data.central _
  obtain ⟨R,e,k⟩ := other_components o m _ w r
  have z : j ≫ i = Y.subschemeι := inclusion_subschemeι _
  have eq : (j ≫ i).ker = l.ker ⊓ R := by rw [z,ker_subschemeι]; exact e
  have u : Y.subscheme ↘ Spec (.of K) = j ≫ i ≫ diskMap V t ≫ CurveEuler.fieldMap K := by
    rw [← Category.assoc,z]
    rfl
  obtain ⟨U,p,t,_⟩ := chart sq i l eq (diskMap V t) (main_ground a h) u w r k
  exact ⟨U,p,t⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
