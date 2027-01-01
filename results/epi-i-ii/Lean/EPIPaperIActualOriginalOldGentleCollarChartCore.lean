import EPIPaperIActualOriginalOldGentleCollarFaceCoordinates
import EPIPaperIRulingBoth
import EPIPaperIRulingAvoid
import EPIPaperIOldComponents

/-! The actual old-surface collar factors through the same selected
second-blowup old face. Pull back the actual included gentle equation
before restricting to the exceptional curve; it is the regular radial
generator on the collar, not merely the zero section on E0. The actual
second exceptional coefficient on E0 is the original tangent quadratic. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.ActualSecondGeometry EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentlePiece)
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.PlaneBase (ofRing)
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}
attribute [local instance 2100] Field.toCommRing

variable [CharZero K] [IsAlgClosed K]

open EPI.Incidence.Coble.BridgeProduct EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame EPI.Incidence.Coble.LabelFrame

/-- Keep the actual selected moving roof, both old-surface arrows,
the literal face coordinates, and the entire radius-zero cut. -/
structure OldChartAt
    {A : Type u} [CommRing A] {n : ℕ} {E : Expansion K n}
    {U Y : Scheme.{u}} {J : U.IdealSheafData}
    (p : Y ⟶ U) (q : Y ⟶ SpecOf (ReesChange.Plane K))
    (old : SpecOf A ⟶ J.blowup)
    (onE : SpecOf (ExceptionalLine.Linear K) ⟶ J.blowup)
    (δ : Polys K →+* A) (radius : A) (tangent : ExceptionalLine.Linear K) where
  roof : Roof J (baseCentre E) p q
  charts : Charts E
  readFace : SeamFlat.Surface .old E →+* A
  evalOld : A →+* ExceptionalLine.Linear K
  chart : SpecOf A ⟶ region roof (charts .old)
  oldArrow : chart ≫ toModification roof (charts .old) = old
  faceArrow : chart ≫ toFace roof (charts .old) = ofRing readFace
  oldCut : evalOld.comp δ = ExceptionalLine.cut K
  oldExceptionalArrow : ofRing evalOld ≫ chart ≫ toModification roof (charts .old) = onE
  equationRead : readFace (eqn E .old) = radius
  tangentRead : evalOld (readFace (rad E .old)) = tangent

abbrev ActualOriginalOldGentleCollarChartCore
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  OldChartAt (E:=V.slow.first 0) (J:=alphaActualSecondCenter V t)
    (RadialChart.entry (ProjectiveMarks.lifted a.family.changes)
      (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
    (within (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
    ((ofRing (actualOldGentleCollarα a h) ≫ RadialChart.entry h.apart (actualOldGentleM₀ h) 0) ≫
      alphaActualSecondOldLift a h)
    (ProjCoordinates.inclusion K 0 ≫ gentlePiece a h)
    ((actualOldGentleCollarα a h).comp (restrictRing (actualOldGentleM₀ h) 0))
    (actualOldGentleCollarα a h (radius (actualOldGentleM₀ h) 0))
    (ProjCoordinates.dehom K 0 (MarkLine.actualOriginalOldExceptionalTangentForm V))

omit [IsAlgClosed K] [CharZero K] in
private theorem factor_old
    {A : Type u} [CommRing A] {n : ℕ} {E : Expansion K n}
    {U Y Z : Scheme.{u}} {J D : U.IdealSheafData}
    {p : Y ⟶ U} {q : Y ⟶ SpecOf (ReesChange.Plane K)} [IsOpenImmersion p]
    {t : Z ⟶ U} [Mono t] (jOld : Z ⟶ J.blowup) [IsClosedImmersion jOld]
    (hov : jOld ≫ J.blowupToBase = t)
    (ent : Entire E) (op : J.comap p = (BlowCenter.sheaf (baseCentre E)).comap q)
    (pa : D.comap p = (principal (stepOnPlane K)).comap q)
    (tot : jOld.ker * ModifiedChart.exceptional J = D.comap J.blowupToBase)
    (r : Roof J (baseCentre E) p q) (C : Charts E) (i : Face) (off : rightCoord i (0 : A) = 0)
    {w : SpecOf A ⟶ Y} {ρ : ReesChange.Plane K →+* A} {xOld : SpecOf A ⟶ Z}
    (hwp : w ≫ p = xOld ≫ t) (hwq : w ≫ q = ofRing ρ)
    {φ : SeamFlat.Surface i E →+* A} (hφ : φ.comp (onSurface E i) = ρ)
    (hφX : φ (onFace i E Polynomial.X) = 0) :
    ∃ x : SpecOf A ⟶ region r (C i), x ≫ toModification r (C i) = xOld ≫ jOld ∧
      x ≫ toFace r (C i) = ofRing φ := by
  have hF : (ofRing φ ≫ (C i).patch) ≫ contract (baseCentre E) = w ≫ q := by
    have hOver : (C i).patch ≫ contract (baseCentre E) = ofRing (onSurface E i) :=
      (C i).patch_over
    rw [Category.assoc,hOver,RulingPoint.compose,hφ,hwq]
  let F := ofRing φ ≫ (C i).patch
  let x₀ := r.across.lift w F hF.symm
  let P' := x₀ ≫ r.ambient
  have hxa : x₀ ≫ r.affine = F := r.across.lift_snd _ _ _
  have hRead : Read r C w ρ P' i 0 :=
    ⟨φ,hφ,hφX,x₀,r.across.lift_fst _ _ _,rfl,hxa⟩
  have hBase : P' ≫ J.blowupToBase = xOld ≫ t := hRead.base.1.trans hwp
  have hO : jOld.ker ≤ P'.ker :=
    (hRead.old ent op pa tot).mpr off
  let fOld := IsClosedImmersion.lift jOld P' hO
  have hf : fOld ≫ jOld = P' := IsClosedImmersion.lift_fac _ _ _
  have hOld : fOld = xOld := by
    apply (cancel_mono t).mp
    calc
      _ = (fOld ≫ jOld) ≫ J.blowupToBase := by
        rw [Category.assoc,hov]
      _ = P' ≫ J.blowupToBase :=
        congrArg (fun k => k ≫ J.blowupToBase) hf
      _ = xOld ≫ t := hBase
  have hP : P' = xOld ≫ jOld :=
    hf.symm.trans (congrArg (fun k => k ≫ jOld) hOld)
  let x : SpecOf A ⟶ region r (C i) :=
    pullback.lift x₀ (ofRing φ) hxa
  have hxMod : x ≫ toModification r (C i) = xOld ≫ jOld :=
    (pullback.lift_fst_assoc ..).trans hP
  have hxFace : x ≫ toFace r (C i) = ofRing φ := pullback.lift_snd ..
  exact ⟨x,hxMod,hxFace⟩

set_option maxHeartbeats 750000 in
theorem actual_original_old_gentle_collar_chart_core
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    Nonempty (ActualOriginalOldGentleCollarChartCore a h) := by
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let M := actualOldGentleM₀ h
  let p := entry d L 0
  let q := within L 0
  let E := V.slow.first 0
  let J := alphaActualSecondCenter V t
  let ρ := actualOldGentleCollarρ a h
  let α := actualOldGentleCollarα a h
  obtain ⟨lam,ε,hLam,hEntry,hεArrow,hCut⟩ := actual_original_old_gentle_collar a h 0
  let w := ofRing lam
  let xOld := ofRing α ≫ RadialChart.entry h.apart M 0
  have hwp : w ≫ p = xOld ≫ t := hEntry.symm.trans (Category.assoc _ _ _).symm
  have hwq : w ≫ q = ofRing ρ :=
    (RulingPoint.compose (restrictRing L 0) lam).trans (congrArg (fun f => ofRing f) hLam)
  let m := ModifiedCentre.initial a h d L 0
  let l := from_actual a h m
  let _ : IsLocallyNoetherian (BlowCenter.Surface W) := BlowCenter.noetherian W
  let _ : IsOpenImmersion p := m.left
  let _ : IsOpenImmersion q := m.right
  obtain ⟨r⟩ := ModifiedChart.roof J (baseCentre E) m.other
  let C : Charts E := fun k => Classical.choice (ModifiedChart.square m.both.slow k)
  obtain ⟨φ,hφ,hφX,_,hEqn,hJ⟩ := actual_original_old_gentle_collar_face_coordinates a h ε hCut
  let jOld := alphaActualSecondOldLift a h
  let _ : IsClosedImmersion jOld := alpha_actual_old_lift_closed a h
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  obtain ⟨x,hxMod,hxFace⟩ := factor_old jOld (alpha_actual_old_lift_over_first a h)
    m.both.slow m.other l.span.parameter l.span.total r C .old rfl hwp hwq hφ hφX
  have hOldE : ProjCoordinates.inclusion K 0 ≫ MarkLine.directionMap h.apart
      (chooseAll h.apart) 0 = ExceptionalLine.inside M 0 ≫ entry h.apart M 0 := by
    change ProjCoordinates.inclusion K 0 ≫
      (MarkLine.projective h.apart (chooseAll h.apart) 0).hom ≫
        MarkLine.incl (specialList e) 0 = _
    rw [← Category.assoc,MarkLine.proj_patch,MarkLine.patch_incl]
  have e₀ : ofRing ε ≫ xOld = ProjCoordinates.inclusion K 0 ≫
      MarkLine.directionMap h.apart (chooseAll h.apart) 0 :=
    (Category.assoc (ofRing ε) (ofRing α) (RadialChart.entry h.apart M 0)).symm.trans
      ((congrArg (fun k => k ≫ RadialChart.entry h.apart M 0) hεArrow).trans hOldE.symm)
  have hE₀ : ofRing ε ≫ x ≫ toModification r (C .old) =
      ProjCoordinates.inclusion K 0 ≫ gentlePiece a h :=
    (congrArg (fun k => ofRing ε ≫ k) hxMod).trans
      ((Category.assoc (ofRing ε) xOld jOld).symm.trans
        ((congrArg (fun k => k ≫ jOld) e₀).trans (Category.assoc _ _ _)))
  exact ⟨OldChartAt.mk (E:=E) (J:=J) (A:=actualOldGentleCollarA a h) (p:=p) (q:=q)
    r C φ ε x hxMod hxFace hCut hE₀ hEqn hJ⟩

end
end EPI.Incidence.Coble.RulingPoint
