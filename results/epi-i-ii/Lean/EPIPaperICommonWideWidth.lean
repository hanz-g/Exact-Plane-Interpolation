import EPIPaperICommonWideGraph

/-! Exact common open rectangle for the two short lifts -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology

open EPI.Moment.Line
open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)
open Problem
variable {r : Problem} {t H : ℝ}


section
/-! Exact one-sided times to the next integer, including nominal ties -/
/-- When x is itself an integer the next wall is one full unit away. -/
def nextWall (x y : ℝ) :=
  if y < 0 then ((⌊-x⌋:ℝ)+1+x)/(-y) else ((⌊x⌋:ℝ)+1-x)/y

theorem nextWall_pos (x : ℝ) {y : ℝ} (h : y ≠ 0) : 0 < nextWall x y := by
  rcases h.lt_or_gt with p|p
  · rw [nextWall,ite_eq_left p]
    exact div_pos (by linarith only [Int.lt_floor_add_one (-x)]) (neg_pos.mpr p)
  rw [nextWall,ite_eq_right p.not_gt]
  exact div_pos (sub_pos.mpr (Int.lt_floor_add_one x)) p

theorem nextWall_iff (x : ℝ) {y h : ℝ} (a : y ≠ 0) (b : 0 < h) :
    Strict (x+h*y) (wall x y) ↔ h < nextWall x y := by
  rcases a.lt_or_gt with p|p
  · rw [nextWall,wall,ite_eq_left p,ite_eq_left p,lt_div_iff₀ (neg_pos.mpr p)]
    unfold Strict
    push_cast
    constructor
    · exact fun q => by linarith only [q.1]
    intro q
    exact ⟨by linarith only [q],by linarith only [Int.floor_le (-x),mul_neg_of_pos_of_neg b p]⟩
  rw [nextWall,wall,ite_eq_right p.not_gt,ite_eq_right p.not_gt,lt_div_iff₀ p]
  constructor
  · exact fun q => by linarith only [q.2]
  intro q
  exact ⟨(Int.floor_le x).trans_lt (lt_add_of_pos_right _ (mul_pos b p)),by linarith only [q]⟩

theorem strict_fract {x : ℝ} {k : ℤ} (h : Strict x k) : 0 < Int.fract x := by
  rw [Int.fract,h.floor]
  exact sub_pos.mpr h.1

namespace Window

/-- Largest common displacement for two columns with the same nonzero speed. -/
def pairTime (w : Window r H) (f g : ℕ → ℝ) :=
  (range r.a).inf' (nonempty_range_iff.mpr (by have := w.size; omega))
    (fun i => min (nextWall (f i) (r.c i)) (nextWall (g i) (r.c i)))

theorem pair_pos (w : Window r H) (f g : ℕ → ℝ) : 0 < w.pairTime f g := by
  rw [pairTime,lt_inf'_iff]
  exact fun i _ => lt_min (nextWall_pos _ (w.moving i)) (nextWall_pos _ (w.moving i))

theorem pair_iff (w : Window r H) (f g : ℕ → ℝ) {h : ℝ} (p : 0 < h) :
    h < w.pairTime f g ↔ ∀ i, i < r.a →
      Strict (f i+h*r.c i) (wall (f i) (r.c i)) ∧
      Strict (g i+h*r.c i) (wall (g i) (r.c i)) := by
  rw [pairTime,lt_inf'_iff]
  simp only [mem_range,lt_min_iff,nextWall_iff _ (w.moving _) p]

end Window
end

section
/-! Exact long and short intervals by directed wall distances -/
def pole3 (r : Problem) (ξ s : ℝ) (i : ℕ) := 9*(r.n:ℝ)/2-ξ+(1-s)*r.c i
def pole4 (r : Problem) (ξ s : ℝ) (i : ℕ) := ξ-s*r.c i
def p3 (r : Problem) (ξ : ℝ) (i : ℕ) := wall (pole3 r ξ (r.σ r.base) i) (r.c i)
def p4 (r : Problem) (ξ : ℝ) (i : ℕ) := wall (pole4 r ξ (r.σ r.base) i) (r.c i)

def short (r : Problem) (ξ s : ℝ) := 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
  Strict (pole3 r ξ s i) (p3 r ξ i) ∧ Strict (pole4 r ξ s i) (p4 r ξ i)

namespace Window

def longTime (w : Window r H) := min (1-r.lam)
  (w.pairTime (fun i => r.κ+r.lam*r.c i) (fun i => -r.κ+r.lam*r.c i))

def shortTime (w : Window r H) (ξ : ℝ) := min (r.σ r.base)
  (w.pairTime (pole3 r ξ (r.σ r.base)) (pole4 r ξ (r.σ r.base)))

theorem long_pos (w : Window r H) : 0 < w.longTime :=
  lt_min (by unfold lam; linarith only [w.cap]) (w.pair_pos _ _)

theorem short_pos (w : Window r H) (ξ : ℝ) : 0 < w.shortTime ξ :=
  lt_min w.slope.1 (w.pair_pos _ _)

theorem long_iff (w : Window r H) {l : ℝ} (u : r.lam < l) :
    l-r.lam < w.longTime ↔ r.Long l := by
  rw [longTime,lt_min_iff,w.pair_iff _ _ (sub_pos.mpr u)]
  have right (x : ℝ) (i : ℕ) : x+r.lam*r.c i+(l-r.lam)*r.c i = x+l*r.c i := by ring
  have a : 0 < l := by unfold lam at u; linarith only [u,w.slope.1,w.ratio]
  simp only [Long,right,a,true_and,sub_lt_sub_iff_right]
  rfl

theorem short_iff (w : Window r H) (ξ : ℝ) {s : ℝ} (u : s < r.σ r.base) :
    r.σ r.base-s < w.shortTime ξ ↔ short r ξ s := by
  rw [shortTime,lt_min_iff,w.pair_iff _ _ (sub_pos.mpr u)]
  have b (i : ℕ) : pole3 r ξ (r.σ r.base) i+(r.σ r.base-s)*r.c i = pole3 r ξ s i := by
    unfold pole3; ring
  have c (i : ℕ) : pole4 r ξ (r.σ r.base) i+(r.σ r.base-s)*r.c i = pole4 r ξ s i := by
    unfold pole4; ring
  have a : s < 1 := by linarith only [u,w.slope.2]
  simp only [short,b,c,a,true_and,sub_lt_self_iff]
  rfl

end Window
end

section
/-! A single sharp radius for both lifts and all four strict characters -/
def phase (r : Problem) (θ : ℝ) (μ : ℤ) := θ + μ*(r.n:ℝ)/2
def Lift (μ : ℤ) := μ = 0 ∨ μ = 1

namespace Window

def width (w : Window r H) (θ : ℝ) := min w.longTime
  (min (w.shortTime (phase r θ 0)) (w.shortTime (phase r θ 1)))

theorem width_pos (w : Window r H) (θ : ℝ) : 0 < w.width θ :=
  lt_min w.long_pos (lt_min (w.short_pos _) (w.short_pos _))

theorem diagonal (w : Window r H) (θ : ℝ) {h : ℝ} (v : 0 < h) :
    h < w.width θ ↔ r.Long (r.lam+h) ∧
      ∀ μ, Lift μ → short r (phase r θ μ) (r.σ r.base-h) := by
  rw [width,lt_min_iff,lt_min_iff,← w.long_iff (lt_add_of_pos_right _ v),add_sub_cancel_left]
  have e (μ : ℤ) := w.short_iff (phase r θ μ) (sub_lt_self _ v : r.σ r.base-h < r.σ r.base)
  simp only [sub_sub_cancel] at e
  simp only [e]
  exact and_congr_right fun _ => ⟨fun a μ h => by
    rcases h with rfl|rfl
    exact a.1
    exact a.2, fun a => ⟨a _ (Or.inl rfl),a _ (Or.inr rfl)⟩⟩

theorem inside (w : Window r H) (θ : ℝ) {l s : ℝ}
    (a : r.lam < l) (b : l-r.lam < w.width θ)
    (p : s < r.σ r.base) (q : r.σ r.base-s < w.width θ) :
    r.Long l ∧ ∀ μ, Lift μ → short r (phase r θ μ) s := by
  refine ⟨(w.long_iff a).mp ((lt_min_iff.mp b).1),fun μ h => (w.short_iff _ p).mp ?_⟩
  have t := lt_min_iff.mp (lt_min_iff.mp q).2
  rcases h with rfl|rfl
  · exact t.1
  exact t.2

theorem maximal (w : Window r H) (θ : ℝ) {η : ℝ} :
    η ≤ w.width θ ↔ ∀ l s, r.lam < l → l-r.lam < η →
      s < r.σ r.base → r.σ r.base-s < η →
      r.Long l ∧ ∀ μ, Lift μ → short r (phase r θ μ) s := by
  refine ⟨fun d _ _ a b p q => w.inside θ a (b.trans_le d) p (q.trans_le d), fun h => ?_⟩
  by_contra! g
  have p := w.width_pos θ
  have b := h (r.lam+w.width θ) (r.σ r.base-w.width θ)
    (lt_add_of_pos_right _ p) (by simpa using g) (sub_lt_self _ p) (by simpa using g)
  exact (lt_irrefl _) ((w.diagonal θ p).mpr b)

end Window
end

end
end EPI.Moment.Rotation.Wide
