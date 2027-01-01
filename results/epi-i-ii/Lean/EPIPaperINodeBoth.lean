import EPIPaperINodeStalk

/-! Both curves on one modified chart: exact restriction, simple crossings, and the unique common point away from the nodes. -/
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

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.Overlap
variable [CharZero K] [IsAlgClosed K]

variable {y : Input → PowerSeries K} {P : Fin 2 → Geometric K}
    {W : Ten → Fin 2 → PowerSeries K}

theorem restriction (a : LabelFrame.Atlas V) (p : Window K) (u : Allowed e p) :
    LocalGluing (fast V p) p.xy ∧ LocalGluing (slow V p) p.xy := by
  have t : Splice.Pair (fast V p) (slow V p) := by
    cases p with
    | plane b =>
      cases b with
      | front _ => exact a.spliceData.plane .front
      | back _ => exact a.spliceData.plane .last
      | center _ => exact a.spliceData.plane .middle
    | first i _ => exact a.spliceData.first i
    | old r i _ => exact a.spliceData.old r i
  have g := regular_both V p u
  exact ⟨glue_at g.2.1 t.fast,glue_at g.2.2 t.slow⟩

omit [CharZero K] [IsAlgClosed K] in
theorem common (c : Classified V P y W) (p : Window K) (u : Allowed e p) (a b : K) :
    Common (fast V p) (slow V p) p.xy a b ↔
      p = .first 1 0 ∧ a ≠ 0 ∧ b = 0 := by
  cases p with
  | plane l =>
    simp only [reduceCtorEq,false_and,iff_false]
    cases l with
    | front w => exact c.away .front (markCoordinate w) u.2 a b
    | back w => exact c.away .last w u.2 a b
    | center w => exact c.away .middle w u.2 a b
  | first i z =>
    simp only [fast,slow,Window.xy,c.first_mark i z u,Window.first.injEq,and_assoc]
  | old r i z =>
    simp only [reduceCtorEq,false_and,iff_false]
    exact c.older r i z u a b

theorem common_clear (c : Classified V P y W) {p : Window K}
    (u : Allowed e p) {a b : K} (w : Common (fast V p) (slow V p) p.xy a b) :
    ¬ Blocked (fast V p) p.xy ∧ ¬ Blocked (slow V p) p.xy := by
  obtain ⟨rfl,n,rfl⟩ := (common V c p u a b).mp w
  refine ⟨first_clear V 1 u,fun t => ?_⟩
  have k := (blocked_iff (regular_both V _ u).2.2).mp t
  have h : eval (0 : Fin 2 → K) (residualBase (T.first 1)) = 0 := by
    rw [residualBase,← ((framed_atlas c).spliceData.first 1).same]
    exact k.on_base
  exact first_clear V 1 u (node_blocked ((regular_both V _ u).2.1.contact h ((hit_axis n).mp w.2.2.1)))

end
end EPI.Incidence.Coble.SpecialNode
