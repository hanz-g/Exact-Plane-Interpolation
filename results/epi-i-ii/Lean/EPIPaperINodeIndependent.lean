import EPIPaperINodeUniqueness

/-! Having no first-order lift is independent of chart. The two lists of failures are disjoint. -/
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

theorem back_only {q : Window K} (a : Allowed e q)
    (h : SamePoint (.plane (.back z)) q) : q = .plane (.back z) := by
  cases q with
  | plane b =>
    cases b with
    | front p =>
      have l : p.2 = 0 := a.1
      have c := h 2 0
      simp [PlanePatch.pt,present,planePoint,l] at c
    | center u =>
      have l : u = 0 := a.1
      have c := h 2 1
      simp [PlanePatch.pt,present,LocalDisk.represent,l] at c
    | back w => rw [present_same.mp h]
  | old | first => contradiction

variable [CharZero K] [IsAlgClosed K] {p q : Window K}

theorem fast_independent (a : Allowed e p) (b : Allowed e q) (h : SamePoint p q)
    (d : Blocked (fast V p) p.xy) : Blocked (fast V q) q.xy := by
  obtain ⟨P,l⟩ := fast_surj V ⟨p,a,d⟩
  have eq : fromFast P.val = p := congrArg Subtype.val l
  rw [← eq] at h d
  have g := read_spec P
  rcases P with ⟨u,c⟩
  change SamePoint (fromFast u) q at h
  cases u with
  | plane z => rw [back_only b h]; exact d
  | above r i z =>
    cases q with
    | old s j w =>
      have f := g.transfer (Q:=.above s j w) (same_fast.mpr h) b
      exact node_blocked (f.meets T).2
    | plane | first => contradiction

theorem slow_independent (a : Allowed e p) (b : Allowed e q) (h : SamePoint p q)
    (d : Blocked (slow V p) p.xy) : Blocked (slow V q) q.xy := by
  obtain ⟨i,z,rfl,l,_⟩ := slow_ends V ⟨p,a,d⟩
  cases q with
  | first j w =>
    have g := l.move_chart (w:=w) (i':=j) h b
    exact node_blocked ((V.slow.first_contact j w).mpr
      ⟨_,g,fun _ r => represented_unique (SlowContacts.separated (opens e)) r g⟩)
  | old | plane => contradiction

theorem exclusive (a : Allowed e p) (d : Blocked (slow V p) p.xy) :
    ¬ Blocked (fast V p) p.xy := by
  obtain ⟨i,z,rfl,_⟩ := slow_ends V ⟨p,a,d⟩
  exact first_clear V i a

end
end EPI.Incidence.Coble.SpecialNode
