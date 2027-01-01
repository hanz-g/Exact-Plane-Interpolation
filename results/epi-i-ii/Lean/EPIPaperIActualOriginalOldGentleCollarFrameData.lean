import EPIPaperIActualOriginalOldGentleCollarChartCore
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

/-- Keep the whole original collar, actual moving roof, actual old face
and exact original strict and exceptional ideal equations. -/
structure OldFrameAt
    {A : Type u} [CommRing A] {n : ℕ} {E : Expansion K n}
    {U Y : Scheme.{u}} {J : U.IdealSheafData}
    (p : Y ⟶ U) (q : Y ⟶ SpecOf (ReesChange.Plane K))
    (old : SpecOf A ⟶ J.blowup)
    (onE : SpecOf (ExceptionalLine.Linear K) ⟶ J.blowup)
    (δ : Polys K →+* A) (radius : A) (tangent : ExceptionalLine.Linear K)
    (G H : J.blowup.IdealSheafData)
    extends OldChartAt (E:=E) (J:=J) p q old onE δ radius tangent where
  strictIdealRead : G.comap (toModification roof (charts .old)) =
    (principal (eqn E .old)).comap (toFace roof (charts .old))
  exceptionalIdealRead : H.comap (toModification roof (charts .old)) =
    (principal (rad E .old)).comap (toFace roof (charts .old))
  includedGentle : G.comap (chart ≫ toModification roof (charts .old)) = principal radius

abbrev ActualOriginalOldGentleCollarFrame
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  OldFrameAt (E:=V.slow.first 0) (J:=alphaActualSecondCenter V t)
    (RadialChart.entry (ProjectiveMarks.lifted a.family.changes)
      (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
    (within (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
    ((ofRing (actualOldGentleCollarα a h) ≫ RadialChart.entry h.apart (actualOldGentleM₀ h) 0) ≫
      alphaActualSecondOldLift a h)
    (ProjCoordinates.inclusion K 0 ≫ gentlePiece a h)
    ((actualOldGentleCollarα a h).comp (restrictRing (actualOldGentleM₀ h) 0))
    (actualOldGentleCollarα a h (radius (actualOldGentleM₀ h) 0))
    (ProjCoordinates.dehom K 0 (MarkLine.actualOriginalOldExceptionalTangentForm V))
    (gentleStrict V t) (alphaActualSecondExceptionalIdeal V t)

open EPI.Incidence.Coble.Saturation

omit [CharZero K] [IsAlgClosed K] in
private theorem read_at
    {A : Type u} [CommRing A] {n : ℕ} {E : Expansion K n}
    {U Y : Scheme.{u}} {J : U.IdealSheafData}
    {p : Y ⟶ U} {q : Y ⟶ SpecOf (ReesChange.Plane K)}
    {old : SpecOf A ⟶ J.blowup}
    {onE : SpecOf (ExceptionalLine.Linear K) ⟶ J.blowup}
    {δ : Polys K →+* A} {radius : A} {tangent : ExceptionalLine.Linear K}
    [IsLocallyNoetherian U] [IsOpenImmersion p] [IsOpenImmersion q]
    {D : U.IdealSheafData} (ent : Entire E)
    (op : J.comap p = (BlowCenter.sheaf (baseCentre E)).comap q)
    (slow : D.comap p = (principal (whole E)).comap q)
    (c : OldChartAt (E:=E) (J:=J) p q old onE δ radius tangent) :
    Nonempty (OldFrameAt (E:=E) (J:=J) p q old onE δ radius tangent
      (J.blowupMap D.subschemeι).ker (ModifiedChart.exceptional J)) := by
  let r := c.roof
  let C := c.charts
  let x := c.chart
  have hD := ModifiedChart.on_region (D:=D) r (C .old) ent op slow
  rw [closed_face ent] at hD
  have hExc : (ModifiedChart.exceptional J).comap (toModification r (C .old)) =
      (principal (rad E .old)).comap (toFace r (C .old)) := by
    rw [ModifiedChart.exceptional,← comap_comp,toModification_over,comap_comp J]
    have hRad : (BlowCenter.sheaf (baseCentre E)).comap (faceMap E .old) = principal (rad E .old) :=
      centre_principal ent .old
    rw [← hRad,← comap_comp (BlowCenter.sheaf _),toFace_over,comap_comp (BlowCenter.sheaf _)]
    exact congrArg (fun M => M.comap (toOriginal r (C .old))) op
  have hIn : (J.blowupMap D.subschemeι).ker.comap (x ≫ toModification r (C .old)) =
      principal radius := by
    rw [comap_comp,hD,← comap_comp,c.faceArrow,ofRing,Hypersurface.pull,c.equationRead]
  exact ⟨OldFrameAt.mk c hD hExc hIn⟩

theorem actual_original_old_gentle_collar_frame_data
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    Nonempty (ActualOriginalOldGentleCollarFrame a h) := by
  obtain ⟨c⟩ := actual_original_old_gentle_collar_chart_core a h
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let m := ModifiedCentre.initial a h d L 0
  let _ : IsLocallyNoetherian (BlowCenter.Surface W) := BlowCenter.noetherian W
  let _ : IsOpenImmersion (entry d L 0) := m.left
  let _ : IsOpenImmersion (within L 0) := m.right
  exact read_at (D:=EPI.Incidence.Coble.RelativeCurve.slowIdeal V W) m.both.slow m.other m.slow c

end
end EPI.Incidence.Coble.RulingPoint
