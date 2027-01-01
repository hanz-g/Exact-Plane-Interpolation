import EPIPaperIRulingEntry

/-! At the marked directions the two actual blowups have the same radial coordinates. -/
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

omit [CharZero K] [IsAlgClosed K] in
theorem entry_special (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (d : Separated W) (L : ProjectiveMarks.Window W j) {x : SpecOf K ⟶ central e}
    (l : OldNodes.OnRay h.apart x j i z) (r : z 0 = 0) :
    ∃ w : SpecOf K ⟶ SpecOf (RingOf L i),
      w ≫ within L i = ofRing (CenterMeet.residue z) ∧
      w ≫ RadialChart.entry d L i = x ≫ t := by
  obtain ⟨g,b,rfl⟩ := l
  obtain ⟨u,m⟩ := radius_lift L i r
  let M := chooseAll h.apart j
  let k := within M i ≫ PlaneBase.affine (PowerSeries.constantCoeff (R:=K)) 2
  have a : g ≫ k = u ≫ within L i := by
    unfold k
    rw [m,← Category.assoc,b]
    exact compose (MvPolynomial.map (σ:=Fin 2) (PowerSeries.constantCoeff (R:=K))) (MvPolynomial.eval z)
  let y := pullback.lift g u a
  have v := entry_agree h d L M i (pullback.fst k (within L i))
    (pullback.snd k (within L i)) pullback.condition
  have s := congrArg (fun m => y ≫ m) v
  dsimp only [y] at s
  rw [pullback.lift_fst_assoc,pullback.lift_snd_assoc] at s
  exact ⟨u,m,s.symm.trans (Category.assoc _ _ _).symm⟩

end
end EPI.Incidence.Coble.RulingPoint
