import EPIPaperICommonFastModelClosedChange
import EPIPaperICommonFastModelSpecialLift

/-! I, §7.1. The map of the actual 22-node central fibre onto the closed fibre of the Stein model is a contraction. -/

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
/-! I, §7.1. The central ideal in the actual family is framed by its global parameter. -/
open Scheme.Modules MonoidalCategory
variable (x : MarkedFamily A a h)

include x in
theorem principal_central :
    let j := actualSwiftScalarCentralToTotal V t
    let π := baseMap (swiftStrict V t) (diskMap V t)
    ∃ e : 𝟙_ (swiftStrict V t).subscheme.Modules ≅ j.ker.sheaf,
      e.hom ≫ j.ker.sheafι = globalSectionsSmul (𝟙_ (swiftStrict V t).subscheme.Modules)
        (disk_parameter π) := by
  let Q := swiftStrict V t
  let q := Q.subschemeι
  let j := actualSwiftScalarCentralToTotal V t
  let : Q.subscheme.Over (SpecOf (PowerSeries K)) := ⟨baseMap Q (diskMap V t)⟩
  have k : j.ker = (SpecialUnion.oldIdeal a h).comap q *
      (alphaActualSecondExceptionalIdeal V t).comap q := by
    have e : Q.comap q = ⊥ :=
      (Q.le_ker_iff_comap_eq_bot q).mp Q.ker_subschemeι.ge
    rw [show j.ker = (Q ⊔ SpecialUnion.special V t).comap q from ker_inclusion le_sup_left,
      comap_sup,e,bot_sup_eq,x.smoothing.central.symm.trans x.smoothing.family.divisor,comap_mul]
  dsimp only
  rw [k]
  exact x.smoothing.family.actual_parameter_product_frame
end

section
/-! I, §7.1. After reduction of the actual contracted family, the proper map of the nodal central fibre still preserves all regular functions. -/
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))

include o l d r g x in
theorem special_factor {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
    (q : IsPullback k b y.base (origin K)) :
    ∃ f : (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ Z, IsContraction f ∧
      IsPullback (actualSwiftScalarCentralToTotal V t) f y.c k ∧
      f ≫ b = (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ↘ Spec (.of K) := by
  let B := swiftStrict V t ⊔ SpecialUnion.special V t
  let i := actualSwiftScalarCentralToTotal V t
  have s : IsPullback i (B.subscheme ↘ Spec (.of K)) (y.c ≫ y.base) (origin K) := by
    rw [y.over]
    exact CurveEuler.central_square (e:=rfl) x.smoothing.central _
  have := y.contraction
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion k := MorphismProperty.of_isPullback q.flip inferInstance
  obtain ⟨e,w⟩ := principal_central x
  refine ⟨_,?_,s.of_bot' q,q.lift_snd _ _ _⟩
  refine closed_contraction (s.of_bot' q).w y.chart y.affine
    (x.cover_charts y) (disk_parameter y.base) (vanish_origin q.w) e ?_
    (chart_surjective o l d r g x y)
  rw [pull_parameter y.over]
  exact w
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
