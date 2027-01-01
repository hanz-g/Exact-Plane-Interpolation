import EPIPaperICommonFastModelLabelledComponents
import EPIPaperICommonThicknessLabelledPowers
import EPIPaperICommonFastModelMarkedCoordinates

/-! I, §7.1. On the actual marked smoothing, the two completed equations and every multiplicity on the original chains are read on one labeled model. -/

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
/-! I, §7.1. Give the common model its actual root, original labelled components, normalization coordinates and marked point. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)

/-- Common marked model for the subsequent line and determinant comparisons. -/
structure OriginalFrame (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (k : Z ⟶ y.target) (b : Z ⟶ SpecOf K) where
  D : FourPoint (ground K 1) x.specialPoint b
  coord : Reciprocal D
  mark : (x.specialPoint ≫ D.ν).ker = (x.section₀ ≫ y.c).ker.comap k
  smooth : ∃ U : y.target.affineOpens, ⊤ ≤ (x.section₀ ≫ y.c) ⁻¹ᵁ U.val ∧
    SmoothOfRelativeDimension 1 (U.val.ι ≫ y.base) ∧ k ⁻¹ᵁ U.val ≤ D.O
  C : Configuration (space K 1) (baseMap (swiftStrict V t) (diskMap V t))
  model : Identified C y.c k D
  images : ∀ i, (C.line i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ i
  attachments : ∀ α, (swiftStrict V t).subschemeι (C.cut α) = swiftPoint a h α (closedPoint K)

include o l d r g x in
theorem original_frame (q : IsPullback k b y.base (origin K)) :
    Nonempty (OriginalFrame x y ψ k b) := by
  obtain ⟨z,⟨u⟩,mark,smooth,w,_,sq,i,ci,wi,eq,cut⟩ := marked_coordinates o l d r g x y q
  let B := swiftStrict V t ⊔ SpecialUnion.special V t
  let j := actualSwiftScalarCentralToTotal V t
  have e : j ≫ (swiftStrict V t).subschemeι = B.subschemeι := inclusion_subschemeι _
  have m : (i ≫ j) ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none) := by
    rw [Category.assoc,e]
    exact eq
  have : IsClosedImmersion (i ≫ j) := inferInstance
  obtain ⟨C,root,cuts,labels⟩ := configuration o l d r g _ m
  refine ⟨⟨z,u,mark,smooth,C,⟨contracted_vertices g x y cuts z.mark,?_,?_⟩,cuts,labels⟩⟩
  · rw [root,Category.assoc,← wi,Category.assoc]
    exact congrArg (i ≫ ·) sq.w
  intro a₀
  apply (swiftStrict V t).subschemeι.isClosedEmbedding.injective
  rw [root,labels,← cut]
  have t₀ := congrArg (fun f => (z.q a₀ ≫ i ≫ f) (closedPoint K)) e
  exact t₀
end

section
/-! I, §7.1. In the actual family, the two exponents and both ordered profiles follow from the very same labels and normalization arcs. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]

theorem OriginalFrame.measured (u : OriginalFrame x y ψ k b)
    (l : Lift k y.base u.coord.longPair) (r : Lift k y.base u.coord.shortPair) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    ∃ _i : IsIntegral (space K 1), Measured u.C longRoute y.c l ∧
      Measured u.C shortRoute y.c r := by
  intro
  have := x.total
  have := x.smoothing.family.flat
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have i : IsIntegral (space K 1) := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have p₁ : IsProper (ground K 1) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (ground K 1) := ProperBridge.smooth_space K 1
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (ground K 1) (n:=1)
  have : (space K 1).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨i,p₁,dim⟩
  have : AlgebraicGeometry.IsNoetherian (space K 1) := Scheme.IsCurveOver.isNoetherian K _
  have : SmoothOfRelativeDimension 1 (space K 1 ↘ SpecOf K) := ProperBridge.smooth_space K 1
  have : IsProper (space K 1 ↘ SpecOf K) := p₁
  exact ⟨i,u.model.both y.over u.coord l r⟩

theorem OriginalFrame.thickness (u : OriginalFrame x y ψ k b)
    (l : Lift k y.base u.coord.longPair) (r : Lift k y.base u.coord.shortPair) :
    (∃ w, IsUnit w ∧ l.c = PowerSeries.X^16 * w) ∧
    (∃ w, IsUnit w ∧ r.c = PowerSeries.X^6 * w) := by
  obtain ⟨_,a,b⟩ := u.measured x y l r
  exact ⟨a.1,b.1⟩
end

section
/-! I, §7.1. The two formal presentations with all marked endpoints and ordered profiles. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]

/-- The two measured presentations are tied to the same marked normalization. -/
structure OriginalNodes (u : OriginalFrame x y ψ k b) where
  first : Lift k y.base u.coord.longPair
  second : Lift k y.base u.coord.shortPair
  longIso : Presented (localBase y.base (k _)) first.u first.v first.c
  shortIso : Presented (localBase y.base (k _)) second.u second.v second.c
  profile : let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
            ∃ _i : IsIntegral (space K 1), Measured u.C longRoute y.c first ∧
              Measured u.C shortRoute y.c second

theorem OriginalFrame.nodes (u : OriginalFrame x y ψ k b)
    (q : IsPullback k b y.base (origin K)) : Nonempty (OriginalNodes x y u) := by
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  have : Flat y.base := (x.coarse y).2.2.1
  obtain ⟨⟨v,⟨h⟩⟩,w,⟨g⟩⟩ := EPI.FastChain.Plumbing.presented_nodes u.coord q
  exact ⟨⟨v,w,h,g,u.measured x y v w⟩⟩
end

section
/-! I, §7.1. Recover both completed local models and their measured thicknesses directly from the marked contraction. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)

include o l d r g x in
theorem original_nodes (q : IsPullback k b y.base (origin K)) :
    ∃ (_s : IsSeparated b) (_i : IsClosedImmersion k)
      (_t : IsLocallyNoetherian y.target) (_z : IsLocallyNoetherian Z)
      (u : OriginalFrame x y ψ k b), Nonempty (OriginalNodes x y u) := by
  have := y.proper
  have : IsProper b := MorphismProperty.of_isPullback q inferInstance
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion k := MorphismProperty.of_isPullback q.flip inferInstance
  have : IsLocallyNoetherian y.target := LocallyOfFiniteType.isLocallyNoetherian y.base
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian b
  obtain ⟨u⟩ := original_frame o l d r g x y q
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,u,u.nodes x y q⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
