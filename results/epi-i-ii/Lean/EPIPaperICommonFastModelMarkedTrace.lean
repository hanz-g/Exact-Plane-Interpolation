import EPIPaperICommonFastModelAllLines
import EPIPaperICommonFibreGeometricSubline
import EPINativeOriginalMarkedCrossingResidueLine

/-! I, §§2,7.1. Identify the horizontal crossing on the fast curve with the precise generic mark, scheme-theoretically. -/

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
/-! I, §§2,7. If the trace on the generic curve is a rational section, the horizontal mark recovers its ideal scheme-theoretically. -/
open TwoWeights.Branch
variable {X Z B : Scheme.{u}} [Z.Over (Spec (.of K))]
    {π : X ⟶ B} [IsSeparated π] {q : Z ⟶ X} {γ : Spec (.of K) ⟶ B}
    {σ : B ⟶ X} {I : X.IdealSheafData} {J : Z.IdealSheafData}

theorem marked_pullback (k : IsPullback q (Z ↘ Spec (.of K)) π γ)
    (s : σ ≫ π = 𝟙 _) (h : I.comap σ = ⊥)
    (e : I.comap q = J) (v : RationalSection K J) :
    σ.ker.comap q = J := by
  obtain ⟨p,t,r,u⟩ := pullback_mark q k σ s
  have : IsSeparated (Z ↘ Spec (.of K)) := MorphismProperty.of_isPullback k inferInstance
  have := v.x.isClosedImmersion_of_comp_eq_id v.base
  have a : v.x.ker ≤ p.ker := by
    rw [← v.cut,← e,le_ker_iff_comap_eq_bot,← comap_comp,r,comap_comp,h,comap_bot]
  let j := IsClosedImmersion.lift v.x p a
  have w : j ≫ v.x = p := IsClosedImmersion.lift_fac _ _ _
  have d : j = 𝟙 _ := by
    calc
      j = j ≫ (𝟙 _) := (Category.comp_id _).symm
      _ = 𝟙 _ := by rw [← v.base,← Category.assoc,w,t,v.base]
  rw [d,Category.id_comp] at w
  rw [← u,← w,← v.cut]
end

section
/-! I, §§2 and 7.1. The actual horizontal crossing on the distinguished component has exactly the generic trace required by the jet tests. -/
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

/-- The actual section meets the distinguished line, misses the bridge
divisor, and cuts precisely the original marked point on the fast curve. -/
theorem lifted_mark (o : Old a h) (c : Classified V P y W)
    {q : A.C.ideal.subscheme ⟶ (swiftStrict V t).subscheme}
    (b : IsPullback q (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) (baseMap (swiftStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K)))
    (e : ((gentleStrict V t).comap (swiftStrict V t).subschemeι).comap q = A.markAtThree)
    (p : Crossing.One v 67 f 6 s P) (u : SectionCurve.SamePair v f s)
    [IsSeparated (baseMap (swiftStrict V t) (diskMap V t))] :
    ∃ σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme,
      σ ≫ (baseMap (swiftStrict V t) (diskMap V t)) = 𝟙 _ ∧ σ.ker.comap q = A.markAtThree ∧
      (alphaActualSecondExceptionalIdeal V t).comap (σ ≫ (swiftStrict V t).subschemeι) = ⊤ ∧
      ∃ v : SpecOf K ⟶ ProjCoordinates.space K 1,
        v ≫ swiftPiece a h (OldNodes.position none) =
          PlaneBase.ofRing (PowerSeries.constantCoeff (R:=K)) ≫ σ ≫ (swiftStrict V t).subschemeι := by
  obtain ⟨x,hx,_⟩ := c.lift
  obtain ⟨_,_,z,σ,_,w,_,_,k,m,_,j,i,_,t₀,_⟩ :=
    actual_original_marked_crossing_both_sections_and_residue_line a h o hx
  have t₁ : σ ≫ (baseMap (swiftStrict V t) (diskMap V t)) = 𝟙 _ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ diskMap V t) i).trans k)
  obtain ⟨P₀⟩ := (A.fast_line_data p u).1
  refine ⟨σ,t₁,marked_pullback b t₁ ?_ e P₀,?_,w,?_⟩
  · rw [← comap_comp,i,j]
  · rw [i,m]
  rw [i,t₀]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
