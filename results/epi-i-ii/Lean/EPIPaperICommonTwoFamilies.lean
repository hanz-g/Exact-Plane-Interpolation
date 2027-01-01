import EPIPaperICommonIndexWidth

/-! One section and an invertible square at each of two totals in degree 7182714 -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! Two explicit one-parameter families of orders, at and one below the maximum -/
variable {S T : ℕ}

open EPI.TenTotals

/-- The first two pairs have base b+1, the next two have base b. -/
def nextOrders (t : ℕ) : TenOrders := move 22713734 t 1999 89 71
def topOrders (t : ℕ) : TenOrders := move 22713735 t 0 1190 567

theorem move_example {i j k t : ℕ} (p : S = 22713734 ∨ S = 22713735)
    (a : i ≤ 2271374) (b : j ≤ 2271373) (c : k ≤ 2271373) (l : t ≤ 2271374) :
    (∑ n,move S t i j k n) = S ∧
    BiranII.jetLength (move S t i j k) = TenTotals.cost S+(t^2+i^2+j^2+k^2) := by
  have u : level S 2 = 2271374 ∧ level S 4 = 2271374 ∧
      level S 6 = 2271373 ∧ level S 8 = 2271373 := by
    rcases p with rfl|rfl <;> decide +kernel
  have y := changes (a:=level S 2) (b:=level S 4) (c:=level S 6) (e:=level S 8)
    (S/10+S%10%2) (S/10) (l.trans_eq u.1.symm) (a.trans_eq u.2.1.symm)
    (b.trans_eq u.2.2.1.symm) (c.trans_eq u.2.2.2.symm)
  refine ⟨y.1.trans (level_sum S),y.2.trans ?_⟩
  rw [← move_cost S]
  rfl

theorem next_values {t : ℕ} (l : t ≤ 2271374) :
    (∑ i,nextOrders t i) = 22713734 ∧
    BiranII.jetLength (nextOrders t)+1 = tri (7182714+1)+t^2 := by
  obtain ⟨m,k⟩ := move_example (S:=22713734) (i:=1999) (j:=89) (k:=71)
    (Or.inl rfl) (by decide) (by decide) (by decide) l
  have e := sample_counts.1
  rw [TenTotals.index] at e
  exact ⟨m,by unfold nextOrders;omega⟩

theorem top_values {t : ℕ} (l : t ≤ 2271374) :
    (∑ i,topOrders t i) = 22713735 ∧
    BiranII.jetLength (topOrders t)+1 = tri (7182714+1)+t^2 := by
  obtain ⟨m,k⟩ := move_example (S:=22713735) (i:=0) (j:=1190) (k:=567)
    (Or.inr rfl) (by decide) (by decide) (by decide) l
  have e := sample_counts.2.1
  rw [TenTotals.index] at e
  exact ⟨m,by unfold topOrders;omega⟩
end

section
/-! One section at zero and bijective jets at one for both explicit families -/
variable {S T : ℕ}

def ExampleLine (v : Ten → K × K) (Q : ℕ → TenOrders) : Prop :=
  (∀ t, t ≤ 2271374 → EPI.Ten.Sections (Q t) v 7182714 (1-t^2)) ∧
  Function.Surjective (atSites (Q 0) v (7182714+1)) ∧
  Function.Bijective (atSites (Q 1) v (7182714+1))

theorem line_exact (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v)
    {Q : ℕ → TenOrders} (a : 22713734 ≤ S)
    (h : ∀ {t}, t ≤ 2271374 → (∑ i,Q t i) = S ∧
      BiranII.jetLength (Q t)+1 = tri (7182714+1)+t^2) :
    ExampleLine v Q := by
  have eq (t : ℕ) (l : t ≤ 2271374) : planeExact (Q t) v (7182714+1) :=
    (g.minimum _ _).trans (illustration s a _ (h l).1).1
  refine ⟨fun t l => g.sections ((eq t l).trans ?_),?_,?_⟩
  · have y := (h l).2
    omega
  · have y := (h (t:=0) (by decide)).2
    exact space_onto _ _ _ (by omega) (eq _ (by decide))
  have y := (h (t:=1) (by decide)).2
  exact bijective_of_square (eq 1 (by decide)) (by omega)

theorem two_families (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v) :
    ExampleLine v topOrders ∧ ExampleLine v nextOrders :=
  ⟨line_exact (S:=22713735) s g (by decide) top_values,
    line_exact (S:=22713734) s g le_rfl next_values⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
