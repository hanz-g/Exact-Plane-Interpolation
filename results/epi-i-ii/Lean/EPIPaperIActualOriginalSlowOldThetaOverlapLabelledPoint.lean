import EPIPaperIActualOriginalSlowThetaLocalizedChartData
import EPIPaperIActualOriginalOldGentleCollarFrameData

/-! Both labelled physical edges of the original slow two-gon are genuine
points of the actual common old-collar/theta-chart pullback. The old point
uses its exact raw direction chart, the theta point its exact calibrated
localized region. No point is selected again. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
open Scheme.IdealSheafData Scheme.Modules
open EPI.Incidence.Coble.ModifiedCentre (Old gentleStrict seam)
open EPI.Incidence.Coble.SpecialUnion (gentlePiece)
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Hypersurface (principal)
open TauCeti.AlgebraicGeometry
universe u
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FastContacts
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

omit [IsAlgClosed K] in
private theorem actual_old_end_axis_zero_represents
    (e : FieldOfDefinition →+* K) (b : Bool) :
    Represents (SlowContacts.endVector (point e) b) 0
      (![0,SlowContacts.endVector (point e) b 1 / SlowContacts.endVector (point e) b 0] : Fin 2 → K) := by
  let w := SlowContacts.endVector (point e) b
  let t := w 1 / w 0
  have hn : w 0 ≠ 0 := by
    cases b
    · norm_num [w,SlowContacts.endVector]
    · change point e 4 ≠ 0
      exact (opens e).top
  refine ⟨rfl,w 0,hn,?_⟩
  funext i
  fin_cases i
  · change w 0 = w 0 * PlaneBlowup.ray 0 t 0
    rw [PlaneBlowup.ray_eq,mul_one]
  · change w 1 = w 0 * PlaneBlowup.ray 0 t 1
    have ht : PlaneBlowup.ray 0 t 1 = t := PlaneBlowup.ray_rev 0 t
    rw [ht]
    change w 1 = w 0 * (w 1 / w 0)
    rw [mul_div_cancel₀ _ hn]

private def oldEndParam (e : FieldOfDefinition →+* K) (b : Bool) : K :=
  SlowContacts.endVector (point e) b 1 / SlowContacts.endVector (point e) b 0

private def oldEnd (e : FieldOfDefinition →+* K) (b : Bool) : SpecOf K ⟶ SpecOf (ExceptionalLine.Linear K) :=
  MarkLine.valueAt (oldEndParam e b) ≫ LineScheme.pull (ProjCoordinates.single K).toAlgHom

def actualOriginalSlowOldCollarLabelPoint (old : ActualOriginalOldGentleCollarFrame a h)
    (b : Bool) : SpecOf K ⟶ SpecOf (ActualOriginalOldGentleCollar a h 0) :=
  oldEnd e b ≫ ofRing old.evalOld

private def double_projection {A B C D E X : Scheme.{u}}
    {f : A ⟶ C} {g : B ⟶ C} {k : pullback f g ⟶ E} {j : D ⟶ E}
    (x : X ⟶ pullback k j) : X ⟶ A :=
  (x ≫ pullback.fst k j) ≫ pullback.fst f g

private theorem double_projection_comp {A B C D E X Y : Scheme.{u}}
    {f : A ⟶ C} {g : B ⟶ C} {k : pullback f g ⟶ E} {j : D ⟶ E}
    (x : X ⟶ pullback k j) (m : A ⟶ Y) (n : X ⟶ Y)
    (e : x ≫ pullback.fst k j ≫ pullback.fst f g ≫ m = n) :
    double_projection x ≫ m = n :=
  ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans e

def actualOriginalSlowThetaRegionLabelPoint (b : Bool) (c : ActualOriginalSlowThetaKChart a h θ b) :
    SpecOf K ⟶ region c.roof (c.charts .old) :=
  double_projection c.node

omit [IsAlgClosed K] in
private theorem oldEnd_image (e : FieldOfDefinition →+* K) (b : Bool) :
    oldEnd e b ≫ ProjCoordinates.inclusion K 0 =
      OldNodes.tangentPoint (SlowContacts.separated (opens e)) b := by
  let x := oldEndParam e b
  have t := OldNodes.tangent_chart (u:=SlowContacts.endVector (point e)) (b:=b) (i:=0)
    (z:=(![0,x] : Fin 2 → K)) (SlowContacts.separated (opens e))
    (actual_old_end_axis_zero_represents e b)
  rw [show (![0,x] : Fin 2 → K) 1 = x from rfl] at t
  exact (Category.assoc (MarkLine.valueAt x)
    (LineScheme.pull (ProjCoordinates.single K).toAlgHom) (ProjCoordinates.inclusion K 0)).trans t.symm

private theorem oldEnd_modification (g : Diagram a h ψ θ) (b : Bool) :
    oldEnd e b ≫ ProjCoordinates.inclusion K 0 ≫ gentlePiece a h =
      OldNodes.slow V h.apart b ≫ θ := by
  have t := actual_slow_two_gon_edge_same_original_labels g b
  exact (Category.assoc (oldEnd e b) (ProjCoordinates.inclusion K 0) (gentlePiece a h)).symm.trans
    ((congrArg (fun v => v ≫ gentlePiece a h) (oldEnd_image e b)).trans (t.2.trans t.1.symm))

private theorem old_restrict_axis (old : ActualOriginalOldGentleCollarFrame a h)
    (v : SpecOf K ⟶ SpecOf (ExceptionalLine.Linear K)) :
    (v ≫ ofRing old.evalOld) ≫ (old.chart ≫ toModification old.roof (old.charts .old)) =
      v ≫ ProjCoordinates.inclusion K 0 ≫ gentlePiece a h :=
  (Category.assoc v (ofRing old.evalOld) (old.chart ≫ toModification old.roof (old.charts .old))).trans
    (congrArg (fun j => v ≫ j) old.oldExceptionalArrow)

theorem actual_original_slow_old_collar_label_image
    (g : Diagram a h ψ θ) (b : Bool) (old : ActualOriginalOldGentleCollarFrame a h) :
    actualOriginalSlowOldCollarLabelPoint old b ≫
      (old.chart ≫ toModification old.roof (old.charts .old)) =
        OldNodes.slow V h.apart b ≫ θ :=
  (old_restrict_axis old (oldEnd e b)).trans (oldEnd_modification g b)

theorem actual_original_slow_theta_region_label_image
    (b : Bool) (c : ActualOriginalSlowThetaKChart a h θ b) :
    actualOriginalSlowThetaRegionLabelPoint b c ≫ toModification c.roof (c.charts .old) =
      OldNodes.slow V h.apart b ≫ θ :=
  double_projection_comp c.node (toModification c.roof (c.charts .old)) _ c.nodeMod

theorem actual_original_slow_old_theta_overlap_labelled_point
    (g : Diagram a h ψ θ) (b : Bool) (old : ActualOriginalOldGentleCollarFrame a h)
    (c : ActualOriginalSlowThetaKChart a h θ b) :
    let f := old.chart ≫ toModification old.roof (old.charts .old)
    let j := toModification c.roof (c.charts .old)
    let x := actualOriginalSlowOldCollarLabelPoint old b
    let y := actualOriginalSlowThetaRegionLabelPoint b c
    ∃ z : SpecOf K ⟶ pullback f j,
      z ≫ pullback.fst f j = x ∧ z ≫ pullback.snd f j = y ∧
      (z ≫ pullback.fst f j) ≫ f = OldNodes.slow V h.apart b ≫ θ := by
  intro f j x y
  have hx : x ≫ f = OldNodes.slow V h.apart b ≫ θ :=
    actual_original_slow_old_collar_label_image g b old
  have hy : y ≫ j = OldNodes.slow V h.apart b ≫ θ :=
    actual_original_slow_theta_region_label_image b c
  let z := pullback.lift x y (hx.trans hy.symm)
  exact ⟨z,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,
    (congrArg (fun q => q ≫ f) (pullback.lift_fst x y (hx.trans hy.symm))).trans hx⟩

end
end EPI.Incidence.Coble.RulingPoint
