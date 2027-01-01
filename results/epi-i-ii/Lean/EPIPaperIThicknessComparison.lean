import EPIPaperIThicknessSmoothPair

/-! Use the curve as written, before rescaling the sextic. Record the old smooth comparison and the reduced intersection on the same family. -/
namespace EPI.Incidence.Coble.Thickness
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

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
variable (o : Old a h)

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
open EPI.Incidence.Coble.SpecialUnion (special)
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}


open EPI.Incidence.Coble.RulingPoint (Diagram SwiftSections)

open EPI.Incidence.Coble.TwoBranches
variable (d : ModifiedFamily.Simultaneous a h)

theorem compare_original {P : Fin 2 → Geometric K} (H : LocalModel e v f s P T)
    {μ : Geometric K} (n : μ ≠ 0) {A : Cover T (μ • s)} (a : FiberEquation.Complete A W) :
    IntegralFiber.IntegralPair v f s ∧ Crossing.One v 67 f 6 s P ∧
      SmoothFiber.Pair (μ:=μ) (Y:=T) v f s A W := by
  have r := SmoothFiber.pair H n a
  obtain ⟨_,w,_⟩ := r.comparison
  exact ⟨IntegralFiber.integral_pair (μ:=μ) H a,
    Crossing.one (K:=Geometric K) (a:=Cusp.fast) (b:=Cusp.slow) w.apart
      H.fast_smooth.actual H.smooth.actual H.single,r⟩

include o d in
theorem smooth_unscaled {u : Bin (Geometric K)} {μ : Geometric K} (n : μ ≠ 0)
    (e : s = μ • u) (r : CurveField.Rational V) (g : Diagram a h ψ θ) :
    Smooth ((FiberEquation.curve v 67 f).subschemeι ≫ BlowCenter.family (coordsOf v)) ∧
      Smooth ((FiberEquation.curve v 6 u).subschemeι ≫ BlowCenter.family (coordsOf v)) := by
  have p := smooth_pair o d r g
  rw [e,SmoothFiber.scale_curve v n] at p
  exact p

end
end EPI.Incidence.Coble.Thickness
