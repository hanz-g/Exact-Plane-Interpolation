import EPIPaperIRulingAtPeak
import EPIPaperIRulingDirections
import EPIPaperIModifiedMultiplicity

/-! On the actual original slow nodes, use the literal selected first
radial chart (axis 0 on both branches). The same physical point on the
second blowup is read in the OLD chart of the slow expansion. All
three actual ideal generators are retained on that region. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.ActualSecondGeometry EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.SeamAffine EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.ModifiedCentre (seam gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal)
open EPI.Incidence.Coble.CenterMeet (residue)
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}

theorem actual_original_slow_node_old_chart_read
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (b : Bool) :
    let u := SlowContacts.endVector (point e) b
    let z : Fin 2 → K := ![0,u 1 / u 0]
    let d := ProjectiveMarks.lifted a.family.changes
    let L := chooseAll d 0
    let p := entry d L 0
    let q := within L 0
    let E := V.slow.first 0
    let J := alphaActualSecondCenter V t
    let P := OldNodes.slow V h.apart b
    ∃ (w : SpecOf K ⟶ SpecOf (RingOf L 0))
      (r : Roof J (baseCentre E) p q) (C : Charts E),
      w ≫ q = ofRing (residue z) ∧ w ≫ p = P ≫ centerIn V t ∧
      Read r C w (residue z) (P ≫ seam a h) .old 0 ∧
      (oldIdeal a h).comap (toModification r (C .old)) =
        (principal (verticalRatio E .old)).comap (toFace r (C .old)) ∧
      (alphaActualSecondExceptionalIdeal V t).comap (toModification r (C .old)) =
        (principal (rad E .old)).comap (toFace r (C .old)) ∧
      (gentleStrict V t).comap (toModification r (C .old)) =
        (principal (eqn E .old)).comap (toFace r (C .old)) := by
  let u := SlowContacts.endVector (point e) b
  have hu : u 0 ≠ 0 := by
    cases b
    · norm_num [u,SlowContacts.endVector]
    · exact (opens e).top
  let z : Fin 2 → K := ![0,u 1 / u 0]
  have hz : z 0 = 0 := rfl
  have hRep : FastContacts.Represents u 0 z := by
    refine ⟨hz,u 0,hu,?_⟩
    funext k
    fin_cases k
    · simp [PlaneBlowup.ray]
    · change u 1 = u 0 * (u 1 / u 0)
      exact (mul_div_cancel₀ _ hu).symm
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let p := entry d L 0
  let q := within L 0
  let F := T.first 0
  let E := V.slow.first 0
  let J := alphaActualSecondCenter V t
  let P := OldNodes.slow V h.apart b
  have hLabel : P ≫ (FiberEquation.center V).subschemeι =
      MarkLine.rationalAt 0 (z 1) ≫ OldNodes.exceptional h.apart 0 := by
    have hP := (OldNodes.first_sections V h.apart).choose_spec.1 b
    have hT := OldNodes.tangent_chart (SlowContacts.separated (opens e)) hRep
    exact hP.trans (congrArg (fun f => f ≫ OldNodes.exceptional h.apart 0) hT)
  have hOn : OldNodes.OnRay h.apart (P ≫ (FiberEquation.center V).subschemeι) 0 0 z :=
    hLabel.symm ▸ OldNodes.on_ray h.apart 0 0 hz
  obtain ⟨w,hw,hwp⟩ := entry_special h d L hOn hz
  have hwp' : w ≫ p = P ≫ centerIn V t :=
    hwp.trans (Category.assoc _ _ _)
  let m := ModifiedCentre.initial a h d L 0
  let l := from_actual a h m
  have hc : J ≤ (P ≫ centerIn V t).ker :=
    Scheme.Hom.le_ker_comp P (centerIn V t)
  obtain ⟨γ,c⟩ := l.span.centered hwp' hc
  have hγ := faithful (A:=ReesChange.Plane K) (B:=K) (c.chart.symm.trans hw)
  rw [hγ] at c
  have lE : Span E p q (oldIdeal a h) t.ker :=
    ⟨m.left,m.right,m.both.slow,m.other,l.span.parameter,l.span.total⟩
  have cE : Centered E p q w (residue z) (P ≫ centerIn V t) := by
    refine ⟨c.chart,c.point,?_,c.time⟩
    rw [show E.base = F.base from m.both.same]
    exact c.centre
  let _ : IsOpenImmersion p := m.left
  let _ : IsOpenImmersion q := m.right
  let _ : IsLocallyNoetherian (BlowCenter.Surface W) := BlowCenter.noetherian W
  obtain ⟨r,C,_,_⟩ := lE.coordinates cE
  obtain ⟨P',hRead⟩ := realize r C cE.chart cE.centre cE.time .old (0 : K)
  have hPBase : (P ≫ seam a h) ≫ alphaActualSecondProjection V t = P ≫ centerIn V t := by
    rw [Category.assoc,seam_above]
  have hPOld : oldIdeal a h ≤ (P ≫ seam a h).ker :=
    (Scheme.Hom.le_ker_comp _ _).trans (Scheme.Hom.le_ker_comp _ _)
  have hEq : P' = P ≫ seam a h :=
    (peak_unique lE cE).unique
      ⟨hRead.base.1.trans cE.point,(hRead.old lE.entire lE.centre lE.parameter lE.total).mpr rfl⟩
      ⟨hPBase,hPOld⟩
  have hRead' : Read r C w (residue z) (P ≫ seam a h) .old 0 := hEq ▸ hRead
  have hOld := old_on_chart r (C .old) lE.entire lE.centre lE.parameter lE.total
  have hExc : (alphaActualSecondExceptionalIdeal V t).comap (toModification r (C .old)) =
      (principal (rad E .old)).comap (toFace r (C .old)) := by
    change (ModifiedChart.exceptional J).comap (toModification r (C .old)) = _
    rw [ModifiedChart.exceptional,← comap_comp,toModification_over,comap_comp J]
    have hRad : (sheaf (baseCentre E)).comap (faceMap E .old) = principal (rad E .old) :=
      centre_principal lE.entire .old
    rw [← hRad,← comap_comp (sheaf _),toFace_over,comap_comp (sheaf _)]
    exact congrArg (fun M => M.comap (toOriginal r (C .old))) lE.centre
  have hSlow : (gentleStrict V t).comap (toModification r (C .old)) =
      (principal (eqn E .old)).comap (toFace r (C .old)) := by
    exact (on_region r (C .old) lE.entire lE.centre m.slow).trans
      (congrArg (fun M => M.comap (toFace r (C .old))) (closed_face lE.entire .old))
  exact ⟨w,r,C,hw,hwp',hRead',hOld,hExc,hSlow⟩

end
end EPI.Incidence.Coble.RulingPoint
