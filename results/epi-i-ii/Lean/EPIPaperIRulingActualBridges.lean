import EPIPaperIRulingActualAtlas

/-! The actual second blowup: eleven marked fast sections and a single slow section over the proper smooth central curve. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

abbrev centerIn (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W) :=
  (FiberEquation.center V).subschemeι ≫ t

theorem actual (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (b : LabelFrame.Atlas V) :
    Both (oldIdeal a h) (swiftStrict V t) (gentleStrict V t) e (centerIn V t)
      (SmoothFiber.centerMap V) := by
  have := BlowCenter.noetherian W
  have := IntegralFiber.integral_center a
  have := SmoothFiber.center_proper V
  have d : centerIn V t ≫ BlowCenter.family W = SmoothFiber.centerMap V ≫ specialMap K := by
    rw [centerIn,Category.assoc,h.square.w,SmoothFiber.centerMap,Category.assoc]
    rfl
  exact global_both d le_rfl (available a h b)

theorem actual_copies (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (b : LabelFrame.Atlas V) :
    (∃ f : Repeat (FiberEquation.center V).subscheme 11 ≅ (swiftBridge V t).subscheme,
      f.hom ≫ (swiftBridge V t).subschemeι ≫ alphaActualSecondProjection V t =
        bundle (fun _ : Fin 11 => centerIn V t)) ∧
    (∃ g : Repeat (FiberEquation.center V).subscheme 1 ≅ (gentleBridge V t).subscheme,
      g.hom ≫ (gentleBridge V t).subschemeι ≫ alphaActualSecondProjection V t =
        bundle (fun _ : Fin 1 => centerIn V t)) := by
  have := BlowCenter.noetherian W
  have := alpha_actual_second_center_closed (V:=V) h
  exact (actual a h b).copies rfl

end
end EPI.Incidence.Coble.RulingPoint
