import EPIPaperIPreferredCharts

/-! Fast nodes away from the exceptional curves can occur only on the unmarked part of the old line. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

theorem line_off [CharZero K] (e : FieldOfDefinition →+* K) (h : z 1 = 0) :
    ¬ OnMark (point e) (present z) := by
  intro p
  obtain ⟨j,w⟩ := mark_cover e _ p
  by_cases l : j = 0
  · subst j
    rw [first_site] at w
    have a := w 0 2
    simp [present,planePoint] at a
  apply coordinate_ne e j l
  have a := w 2 1
  simpa [present,planePoint,h] using a

theorem blocked_plane (b : PlanePatch K)
    (p : Allowed e (.plane b)) (g : Blocked (fast V (.plane b)) b.coord) :
    ∃ z, b = .back z := by
  cases b with
  | back z => exact ⟨z,rfl⟩
  | front w =>
    have u := g.1
    change eval (markCoordinate w) (MvPolynomial.map PowerSeries.constantCoeff
      (V.more.affineFast.layer 0)) = 0 at u
    rw [V.more.main.2.1,V.seed.base,eval_X] at u
    exact (p.2 (on_origin (P:=planePoint w) e u p.1)).elim
  | center z =>
    have u := g.1
    change eval z (MvPolynomial.map PowerSeries.constantCoeff
      (V.more.middleFast.layer 0)) = 0 at u
    rw [V.more.third.2.1,middleLayers,Function.comp_apply,sheet_zero V.seed.base,middle_X] at u
    simp at u

theorem unmarked [CharZero K] (a : AtContact PowerSeries.constantCoeff z
    T.line.base T.line.layer) : ¬ OnMark (point e) (present z) := by
  obtain ⟨k,rfl⟩ := (T.at_line.exhaustive z).mp a
  exact line_off e rfl

include V in
theorem first_clear [CharZero K] [IsAlgClosed K] (i : Fin 2) (h : z 0 = 0) :
    ¬ Blocked (T.first i) z := by
  intro b
  have t := (blocked_iff (V.first i h).2.1).mp b
  exact (T.at_first i).empty z h t.on_base t.on_lead

end
end EPI.Incidence.Coble.SpecialNode
