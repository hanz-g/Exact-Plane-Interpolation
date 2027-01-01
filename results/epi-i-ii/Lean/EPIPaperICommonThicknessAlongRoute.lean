import EPIPaperICommonThicknessContactRoutes
import EPIPaperICommonThicknessComponentCuts

/-! I, §7.1. Recover the ordered walk, the node thickness and the two coordinate profiles from the ordinary fibre. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. All edges and interior lines in one loop have the same image under contraction. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
variable {π : X ⟶ Spec (.of (PowerSeries K))}
    {v w : Vertex} {α : Label}
variable {π' : Y ⟶ Spec (.of (PowerSeries K))} {c : X ⟶ Y} {y : Y}
variable {n : ℕ}

namespace Configuration
variable (d : Configuration E π) (a : Route n)

def Collapses (d : Configuration E π) (c : X ⟶ Y) : Prop :=
  ∀ v, v ≠ lineV → ∀ p q, c (d.line v p) = c (d.line v q)

theorem cuts_over (h : d.Collapses c) (e : c (d.cut (a.label 0)) = y) :
    ∀ i ≤ n, c (d.cut (a.label i)) = y := by
  intro i hi
  induction i with
  | zero => exact e
  | succ i ih =>
    obtain ⟨u,k⟩ := (d.meet (a.joins_next i (by omega))).2
    obtain ⟨v,b⟩ := (d.meet (a.joins_next (i+1) hi)).1
    rw [← b,h _ (a.internal (i+1) (by omega) hi) v u,k]
    exact ih (by omega)

theorem components_over (h : d.Collapses c) (e : c (d.cut (a.label 0)) = y)
    (i : ℕ) (u : 0 < i) (v : i ≤ n) (p : E) : c (d.line (a.v i) p) = y := by
  obtain ⟨w,t⟩ := (d.meet (a.joins_next i v)).1
  rw [h _ (a.internal i u v) p w,t]
  exact d.cuts_over a h e i v

theorem choose_ends [Nonempty E] :
    ∃ L R : ℕ → E, ∀ i ≤ n, d.line (a.v i) (R i) = d.cut (a.label i) ∧
      d.line (a.v (i+1)) (L (i+1)) = d.cut (a.label i) := by
  have e (i : ℕ) (h : i ≤ n) : ∃ p q, d.line (a.v i) p = d.cut (a.label i) ∧
      d.line (a.v (i+1)) q = d.cut (a.label i) := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := d.meet (a.joins_next i h)
    exact ⟨p,q,hp,hq⟩
  choose! R P h using e
  exact ⟨fun i => P (i-1),R,h⟩

end Configuration
end

section
/-! I, §7.1. Build the oriented walk from the single ordinary configuration and the original labels. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
variable {π : X ⟶ Spec (.of (PowerSeries K))}
    {v w : Vertex} {α : Label}
variable {π' : Y ⟶ Spec (.of (PowerSeries K))} {c : X ⟶ Y} {y : Y}
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))] [IsAlgClosed K]
    [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))] [Flat π]
variable [AlgebraicGeometry.IsIntegral X] {n : ℕ}

theorem Configuration.walk (d : Configuration E π) (a : Route n)
    (base : c ≫ π' = π) (h : d.Collapses c) (e : c (d.cut (a.label 0)) = y) :
    ∃ w : Walk K E c (atBase π' y PowerSeries.X) n,
      (∀ i, w.line i = d.line (a.v i)) ∧
      ∀ i, ∀ hi : i ≤ n, (w.joint i hi).x = d.cut (a.label i) := by
  obtain ⟨L,R,t⟩ := d.choose_ends a
  have f (i : ℕ) (v : i ≤ n) := d.attach base (a.joins_next i v)
    (t i v).1 (t i v).2 (d.cuts_over a h e i v)
  choose j hj using f
  have m (i : ℕ) (u : 0 < i) (v : i ≤ n) :
      Component K (d.line (a.v i)) (L i) (R i) c (atBase π' y PowerSeries.X) := by
    cases i with
    | zero => omega
    | succ i =>
      exact d.segment base (a.separate i v) (t i (by omega)).2 (t (i+1) v).1
        (a.only i v) (d.components_over a h e (i+1) u v)
  exact ⟨⟨a.pos,fun i => d.line (a.v i),fun _ => d.closed _,L,R,
    fun i u => (d.end_point (t i u).2).closed,fun i u => (d.end_point (t i u).1).closed,
    j,m⟩,fun _ => rfl,hj⟩
end

section
/-! I, §7.1. Thickness, ordered components and leading orders for the two specified arcs on the same labelled model. -/
open Specialization Plumbing EPI.Incidence.Coble.TwistedNode
variable {Z : Scheme.{u}} {z : Z} {i : Z ⟶ Y} {π' : Y ⟶ Spec (.of (PowerSeries K))}
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt z f g}
    [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
    {c : X ⟶ Y} {n : ℕ}
variable {π : X ⟶ Spec (.of (PowerSeries K))}

def Measured (d : Configuration E π) (a : Route n) (c : X ⟶ Y) (l : Lift i π' t) : Prop :=
  (∃ w, IsUnit w ∧ l.c = PowerSeries.X^(n+1) * w) ∧
  ∃ v : Walk K E c (atBase π' (i z) PowerSeries.X) n,
    (∀ j, v.line j = d.line (a.v j)) ∧
    (∀ j, ∀ h : j ≤ n, (v.joint j h).x = d.cut (a.label j)) ∧
    ∃ b b' : Y.presheaf.stalk (i z),
      l.u - algebraMap _ (formalRing _) b ∈ maximalIdeal _ ^ (n+2) ∧
      l.v - algebraMap _ (formalRing _) b' ∈ maximalIdeal _ ^ (n+2) ∧ v.Profile b b'

theorem measure [IsAlgClosed K] [Flat π] (d : Configuration E π) (a : Route n)
    (base : c ≫ π' = π) (s : d.Collapses c)
    (left : Through c (d.cut (a.label 0)) f i) (right : Through c (d.cut (a.label n)) g i)
    (l : Lift i π' t) : Measured d a c l := by
  have e : c (d.cut (a.label 0)) = i z := by
    obtain ⟨u,h,q⟩ := left
    rw [← h]
    exact (congrArg (fun j : Spec (.of (PowerSeries K)) ⟶ Y =>
      j (closedPoint (PowerSeries K))) q).trans (congrArg i t.left)
  obtain ⟨v,hv,eq⟩ := d.walk a base s e
  have L : Through c (v.joint 0 (Nat.zero_le n)).x f i := by rw [eq]; exact left
  have R : Through c (v.joint n le_rfl).x g i := by rw [eq]; exact right
  obtain ⟨w,h⟩ := on_walk l v L R
  exact ⟨w,v,hv,eq,h⟩
end

end
end EPI.FastChain.Thickness
