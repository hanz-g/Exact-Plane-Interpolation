import EPIPaperICommonFastModelFlatPencil

/-! I, §7.1. Actual contracted model, same geometric fibre and marked ideal, smooth marked chart, and two affine opens. -/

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
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.1. The proper flat contracted family, retaining the original geometric fibre, its marked ideal and a smooth open through the whole section. -/
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))

theorem MarkedFamily.coarse :
    IsIntegral y.target ∧ IsProper y.base ∧ Flat y.base ∧
    (x.section₀ ≫ y.c) ≫ y.base = 𝟙 _ ∧
    IsPullback (x.q ≫ y.c) (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) y.base
      (PlaneBase.ofRing (genericMap K)) ∧
    (x.section₀ ≫ y.c).ker.comap (x.q ≫ y.c) = A.markAtThree ∧
    ∃ W : y.target.affineOpens, ⊤ ≤ (x.section₀ ≫ y.c) ⁻¹ᵁ W.val ∧
      y.c ⁻¹ᵁ W.val ≤ x.U.val ∧ IsIso (y.c ∣_ W.val) ∧
        SmoothOfRelativeDimension 1 (W.val.ι ≫ y.base) := by
  have := x.total
  have := x.smoothing.family.proper
  have := y.proper
  have := y.contraction
  obtain ⟨t,f⟩ := contracted_flat _ y.over x.base
  have s : (x.section₀ ≫ y.c) ≫ y.base = 𝟙 _ := by rw [Category.assoc,y.over,x.base]
  have b := x.unchanged y.c y.over _ y.outside
  refine ⟨t,y.proper,f,s,b,?_,smooth_marked_target y.c y.base y.over x.base y.outside
    (U := x.U) x.inside x.smooth⟩
  obtain ⟨i,u,v,w⟩ := pullback_mark x.q x.sq x.section₀ x.base
  obtain ⟨j,r,k,l⟩ := pullback_mark _ b _ s
  have a : i = j := by
    apply b.hom_ext
    · rw [k,← Category.assoc,v,Category.assoc]
    rw [u,r]
  rw [← l,← a,w,x.mark]
end

section
/-! I, §7.1. Choose the contraction and cover its target by the two actual finite affine charts. -/
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))

/-- Select the Stein model only after obtaining the generating pair from the trees. -/
def MarkedFamily.projection (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V) (g : Diagram a h ψ θ) :
    Contracted (quartic_pencil o l d r g x).some (baseMap (swiftStrict V t) (diskMap V t)) := by
  have := x.smoothing.family.proper
  exact Pencil.contract _ _

theorem MarkedFamily.cover_charts : (⨆ i : Fin 2, y.chart i) = ⊤ := by
  have := y.contraction
  apply top_unique
  intro z _
  obtain ⟨w,rfl⟩ := y.c.surjective z
  have m : w ∈ (⨆ i, (poleLine x.markedCartier 4).obj.nonvanishingLocus (p.s i)) :=
    p.cover.ge trivial
  obtain ⟨i,u⟩ := (TopologicalSpace.Opens.mem_iSup).mp m
  exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨i.down,(y.chart_eq i.down).ge u⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
