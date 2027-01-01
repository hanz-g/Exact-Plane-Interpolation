import EPIPaperIRulingLineOpen

/-! Recover the back-chart coordinates of the four line nodes on the power-series family. -/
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

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

theorem back_lift (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (l : x (star K) ∈ (factor V 0).support)
    (r : (x ≫ (FiberEquation.center V).subschemeι) ≫ down (specialList e) =
      atMark z ≫ ProjCoordinates.inclusion K (2 : Fin 3)) :
    ∃ w : SpecOf K ⟶ pullback (outside W).ι (ModifiedCentre.chart K .last),
      w ≫ pullback.snd _ _ = ofRing (CenterMeet.residue z) ∧
      w ≫ pullback.fst _ _ ≫ plain W = x ≫ centerIn V t := by
  obtain ⟨y,b⟩ := line_lift h l
  have j : y ≫ (outside W).ι = ofRing (CenterMeet.residue z) ≫ ModifiedCentre.chart K .last := by
    rw [← plain_down,← Category.assoc,b,Category.assoc (x ≫ _),← h.plane.w,← Category.assoc,r,
      Category.assoc]
    have g := PlaneBase.chart (PowerSeries.constantCoeff (R:=K)) (n:=2) (2 : Fin 3)
    rw [planeMap,g,← Category.assoc]
    have c : atMark z ≫ PlaneBase.affine PowerSeries.constantCoeff 2 = ofRing (CenterMeet.residue z) :=
      compose (MvPolynomial.map (σ:=Fin 2) (PowerSeries.constantCoeff (R:=K))) (MvPolynomial.eval z)
    rw [c]
    rfl
  refine ⟨pullback.lift y _ j,pullback.lift_snd ..,?_⟩
  rw [pullback.lift_fst_assoc,b,Category.assoc]

end
end EPI.Incidence.Coble.RulingPoint
