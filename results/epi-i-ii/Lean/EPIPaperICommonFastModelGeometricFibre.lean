import EPIPaperICommonSteinMarkedCurve

/-! I, §7.1. A contraction separating the horizontal section preserves the original marked genus-two fibre. -/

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
/-! I, §7.1. A contraction separating the horizontal section preserves the original marked genus-two fibre. -/
open scoped nonZeroDivisors
open EPI.FastChain (Stein.at_mark)
variable (x : MarkedFamily A a h)

theorem generic_flat (K : Type u) [Field K] : Flat (PlaneBase.ofRing (genericMap K)) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Laurent K)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Laurent K) (PowerSeries K)⁰))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (Laurent K) (Geometric K)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance :
      Module.Flat (Laurent K) (Geometric K)))
  unfold PlaneBase.ofRing genericMap
  rw [CommRingCat.ofHom_comp,Spec.map_comp]
  infer_instance

omit [CharZero K] [IsAlgClosed K] in
theorem MarkedFamily.geometric_curve (A : MarkedRows v f s) :
    A.C.ideal.subscheme.IsCurveOver (Geometric K) := by
  have := A.integralF
  have := A.smoothF
  exact Scheme.isCurveOver_iff.mpr ⟨A.integralF,Disk.curve_proper A.C,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) (n:=1)⟩

theorem MarkedFamily.unchanged {Y : Scheme.{u}}
    (c : (swiftStrict V t).subscheme ⟶ Y) [IsContraction c]
    {p : Y ⟶ SpecOf (PowerSeries K)} (hp : c ≫ p = baseMap (swiftStrict V t) (diskMap V t))
    (U : Y.Opens) (cover : c ⁻¹ᵁ U = x.section₀.ker.support.compl) :
    IsPullback (x.q ≫ c) (A.C.ideal.subscheme ↘ Spec (.of (Geometric K))) p
      (PlaneBase.ofRing (genericMap K)) := by
  have := x.smoothing.family.proper
  have := generic_flat K
  have := MarkedFamily.geometric_curve A
  exact EPI.FastChain.Stein.at_mark x.sq hp x.base U cover
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
