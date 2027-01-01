import EPIPaperICommonFastModelSmoothMark
import EPIPaperIAlgebraicGermFullPair

/-! I, §§2,7.1. Proposition 2.1 on the given pair supplies the integral 22-node family, section, smooth chart, and all three generic identifications before contraction. -/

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
/-! I, §7.1. Density of the same fast comparison and integrality of the actual total curve. -/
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

theorem dense {q : A.C.ideal.subscheme ⟶ (swiftStrict V t).subscheme}
    (sq : IsPullback q (A.C.ideal.subscheme ↘ Spec (.of (Geometric K)))
      (baseMap (swiftStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K))) :
    IsIntegral (swiftStrict V t).subscheme ∧ IsDominant q := by
  let p := baseMap (swiftStrict V t) (diskMap V t)
  have : IsProper p := data.family.proper
  have : Flat p := data.family.flat
  have := A.integralF
  have : IsDominant (PlaneBase.ofRing (genericMap K)) := by
    apply isDominant_iff_genericPoint_eq.mpr
    rw [genericPoint_eq_bot_of_affine (.of (Geometric K)),
      genericPoint_eq_bot_of_affine (.of (PowerSeries K))]
    apply PrimeSpectrum.ext
    change Ideal.comap (genericMap K) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (generic_inj K)
  have : IsDominant q := IsDominant.of_isPullback_of_isOpenMap sq.flip p.isOpenMap
  have := data.regular
  have : ∀ x : (swiftStrict V t).subscheme, _root_.IsReduced
      ((swiftStrict V t).subscheme.presheaf.stalk x) := fun _ => inferInstance
  have : IsReduced (swiftStrict V t).subscheme := isReduced_of_isReduced_stalk _
  have : IrreducibleSpace (swiftStrict V t).subscheme := q.irreducibleSpace_of_isDominant
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _,inferInstance⟩
end

section
/-! I, §§2,7.1. The actual regular marked model before contraction, with one identification valid for all scalar lines. -/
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

/-- The regular semistable family before contraction. The degree arrays can
now be read on the original components while keeping the marked generic
identification fixed for every class in the two theorems. -/
structure MarkedFamily (A : MarkedRows v f s) (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) where
  smoothing : SmoothingData (diskMap V t) (swiftStrict V t) (oldIdeal a h)
    (alphaActualSecondExceptionalIdeal V t) (swiftJoin a h) (SpecialUnion.special V t) 22
  total : IsIntegral (swiftStrict V t).subscheme
  q : A.C.ideal.subscheme ⟶ (swiftStrict V t).subscheme
  sq : IsPullback q (A.C.ideal.subscheme ↘ Spec (.of (Geometric K)))
    (baseMap (swiftStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K))
  dominant : IsDominant q
  det : (Scheme.Modules.pullback q).obj (actual_swift_model_conormal a h).obj ≅
    (conormalBundle A.C.cartier).obj
  line : ∀ D : Div, Nonnegative D →
    ((Scheme.Modules.pullback q).obj (actualOriginalSwiftScalarBundle a t D).obj ≅
      (A.fastOn D).obj)
  section₀ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme
  base : section₀ ≫ baseMap (swiftStrict V t) (diskMap V t) = 𝟙 _
  mark : section₀.ker.comap q = A.markAtThree
  off : (alphaActualSecondExceptionalIdeal V t).comap
    (section₀ ≫ (swiftStrict V t).subschemeι) = ⊤
  specialPoint : SpecOf K ⟶ ProjCoordinates.space K 1
  through : specialPoint ≫ swiftPiece a h (OldNodes.position none) =
    origin K ≫ section₀ ≫ (swiftStrict V t).subschemeι
  U : (swiftStrict V t).subscheme.affineOpens
  inside : ⊤ ≤ section₀ ⁻¹ᵁ U.val
  smooth : SmoothOfRelativeDimension 1 (U.val.ι ≫ baseMap (swiftStrict V t) (diskMap V t))

include data in
theorem family (A : MarkedRows v f s) (m : μ ≠ 0)
    (d : ModifiedFamily.Simultaneous a h) (o : Old a h) (c : Classified V P y W)
    (p : Crossing.One v 67 f 6 s P) (u : SectionCurve.SamePair v f s) :
    Nonempty (MarkedFamily A a h) := by
  have := data.family.proper
  obtain ⟨q,sq,⟨det⟩,eq,lines⟩ := same_arrow A m d
  obtain ⟨tot,dom⟩ := dense data sq
  obtain ⟨σ,k,v,b,w,h₀⟩ := lifted_mark o c sq eq p u
  obtain ⟨U,x,y⟩ := smooth_chart data o b w h₀
  exact ⟨⟨data,tot,q,sq,dom,det,fun D t => (lines D t).some,σ,k,v,b,w,h₀,U,x,y⟩⟩
end

section
/-! I, §§2–7.1. Read the regular marked family directly from Proposition 2.1 on the chosen surface. -/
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

theorem from_pair (A : MarkedRows v f s)
    (m : μ ≠ 0) (c : Classified V P y W) (b : FullPair (s:=s) (μ:=μ) P V W) :
    ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ Surface W)
      (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
      (o : Old a h),
      LabelFrame.Atlas V ∧ CurveField.Rational V ∧ ModifiedFamily.Simultaneous a h ∧
      OldNodes.Marking o ∧ (∃ ψ θ, RulingPoint.Diagram a h ψ θ) ∧
      Nonempty (MarkedFamily A a h) := by
  obtain ⟨l,_,_,r,a,t,h,d,_,_,p,_,_,_,u,_,_,o,k,ψ,θ,g,data,_⟩ := b
  exact ⟨a,t,h,o,l,r,d,k,⟨ψ,θ,g⟩,family data A m d o c p u.pair⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
