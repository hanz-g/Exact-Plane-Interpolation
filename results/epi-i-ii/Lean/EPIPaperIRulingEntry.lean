import EPIPaperIRulingCoordinateChange

/-! Compare the radial charts by the universal property of the blowup, including points on its exceptional lines. -/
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

section
omit [CharZero K] [IsAlgClosed K]
theorem radial_square (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (j : Ten) (i : Fin 2) :
    ofRing (radial (specialList e j) i) ≫ front K ≫ planeMap PowerSeries.constantCoeff =
      PlaneBase.affine PowerSeries.constantCoeff 2 ≫ ofRing (radial (W j) i) ≫
        front (PowerSeries K) := by
  have w : front K ≫ planeMap PowerSeries.constantCoeff =
      PlaneBase.affine PowerSeries.constantCoeff 2 ≫ front (PowerSeries K) :=
    PlaneBase.chart _ _
  rw [w,← Category.assoc,← Category.assoc]
  change (ofRing _ ≫ ofRing _) ≫ _ = (ofRing _ ≫ ofRing _) ≫ _
  rw [compose,compose,radial_map h]

theorem entry_agree (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (d : Separated W) (L : ProjectiveMarks.Window W j)
    (M : ProjectiveMarks.Window (specialList e) j) (i : Fin 2) {Z : Scheme.{u}}
    (g : Z ⟶ SpecOf (RingOf M i)) [Flat g] (u : Z ⟶ SpecOf (RingOf L i))
    (m : g ≫ within M i ≫ PlaneBase.affine PowerSeries.constantCoeff 2 = u ≫ within L i) :
    g ≫ RadialChart.entry h.apart M i ≫ t = u ≫ RadialChart.entry d L i := by
  apply (centre W).blowup_hom_ext
  · change (_ ≫ _ ≫ t) ≫ down W = (_ ≫ _) ≫ down W
    rw [Category.assoc,Category.assoc,← h.plane.w,← Category.assoc (RadialChart.entry h.apart M i),
      entry_down,Category.assoc,Category.assoc,Category.assoc u,entry_down]
    have r := radial_square h j i
    rw [ofRing,ofRing] at r
    rw [r,← Category.assoc (within M i),← Category.assoc g,m,Category.assoc]
  change ((centre W).comap ((_ ≫ _ ≫ t) ≫ down W)).IsEffectiveCartier
  rw [Category.assoc,Category.assoc,comap_comp,comap_comp,comap_comp]
  change (((BlowCenter.exceptional W).comap t).comap (RadialChart.entry h.apart M i) |>.comap g).IsEffectiveCartier
  rw [h.exceptional]
  exact ((centre (specialList e)).isEffectiveCartier_comap_blowupToBase.comap (RadialChart.entry h.apart M i)).comap g
end

end
end EPI.Incidence.Coble.RulingPoint
