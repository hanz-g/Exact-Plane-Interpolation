import EPIPaperICommonFastModelPresentedFibre
import EPIPaperICommonFastModelActualPairs

/-! I, §7.1. The actual central fibre of the Stein model with marked normalization and labelled attachment points. -/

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
/-! I, §7.1. The actual marked special fibre has this four-point presentation over the original residue field. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}

include o l d r g x in
theorem marked_normalization (q : IsPullback k b y.base (origin K)) :
    let B := swiftStrict V t ⊔ SpecialUnion.special V t
    ∃ z : FourPoint (ground K 1) x.specialPoint b,
      (x.specialPoint ≫ z.ν).ker = (x.section₀ ≫ y.c).ker.comap k ∧
      ∃ w : B.subscheme ⟶ Z, IsContraction w ∧
        IsPullback (actualSwiftScalarCentralToTotal V t) w y.c k ∧
        ∃ i : space K 1 ⟶ B.subscheme, IsClosedImmersion i ∧ i ≫ w = z.ν ∧
          i ≫ B.subschemeι = swiftPiece a h (OldNodes.position none) ∧
          (∀ u, z.q u ≫ i ≫ B.subschemeι = swiftPoint a h (ends u)) := by
  intro B
  obtain ⟨w,c,s,u⟩ := special_factor o l d r g x y q
  obtain ⟨t₀,m,n,a₀,h₀⟩ := paired_special o l d r g x y q s
  have := y.proper
  have : IsProper b := MorphismProperty.of_isPullback q inferInstance
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion k := MorphismProperty.of_isPullback q.flip inferInstance
  have h₁ := (root_curve x g).choose_spec.2.2.2.1
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have i : IsIntegral (space K 1) := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have p₁ : IsProper (ground K 1) := ProjCoordinates.proper K 1
  have : SmoothOfRelativeDimension 1 (ground K 1) := ProperBridge.smooth_space K 1
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (ground K 1) (n:=1)
  let : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  have : (space K 1).IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨i,p₁,dim⟩
  have : AlgebraicGeometry.IsNoetherian (space K 1) := Scheme.IsCurveOver.isNoetherian K _
  obtain ⟨z,f₀,hq⟩ := t₀.presentation dim.le u h₁ ((y.affine 0).preimage k) h₀
  refine ⟨z,?_,w,c,s,t₀.root,t₀.closed,f₀.symm,m,by rw [hq];exact n⟩
  have b₀ : (x.section₀ ≫ y.c) ≫ y.base = 𝟙 _ := by rw [Category.assoc,y.over,x.base]
  have w₀ : (x.specialPoint ≫ z.ν) ≫ k = origin K ≫ x.section₀ ≫ y.c := by
    rw [f₀,Paired.ν,Category.assoc,Category.assoc,← s.w,← Category.assoc t₀.root,
      ← Category.assoc x.specialPoint,a₀,Category.assoc]
  have := (x.section₀ ≫ y.c).isClosedImmersion_of_comp_eq_id b₀
  exact ker_eq_comap_of_isPullback _ (through_subcurve b₀ q.w w₀).2
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
