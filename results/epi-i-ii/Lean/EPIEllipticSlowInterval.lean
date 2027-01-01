import EPIEllipticUniformCone

/-! The numerical hypotheses for I, Proposition 5.1. Speeds are real and the only upper bound on the slow power is 0.095m. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}

variable {b : ℕ} {m : ℝ}

structure RangeData (D : Coble.Div) (m : ℝ) (a : ℤ) (b : ℕ) (z : ℝ) : Prop where
  cap : (b:ℝ) ≤ 0.095*m
  pos : 0 < z
  speed : z ≤ 1/2
  gap : 1 < (a:ℝ)-z*b
  low : 0 ≤ loss a (numbers D).x b z
  high : loss a (numbers D).x b z ≤ (b:ℤ)-a-(numbers D).x

theorem RangeData.powers (h : RangeData D m a b z) (w : 0 ≤ (numbers D).x) :
    1 < a ∧ 1 < b := by
  have ha : 1 < a := by
    have p := mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) b)
    exact_mod_cast (show (1:ℝ) < a by linarith [h.gap])
  have v := h.low.trans h.high
  exact ⟨ha,by omega⟩

theorem RangeData.profile (h : RangeData D m a (n+1) z) :
    Tests a (numbers D).x n z := by
  refine ⟨h.pos.le,h.speed,?_,h.low,?_⟩
  · have e := h.gap
    rw [Nat.cast_add_one] at e
    linarith
  · simpa only [Nat.cast_add_one] using h.high

def FullInterval (D : Coble.Div) (m : ℝ) : Prop :=
  0 ≤ (numbers D).x ∧ ∀ (a : ℤ) (n : ℕ) (z : ℝ),
    RangeData D m a (n+1) z → Both D a n z

theorem full_interval : ConeEventually FullInterval r (fun _ => 1) := by
  apply cone_of_sequences
  intro q m h
  have w := scale_grows h.data.x (by unfold X₀; linarith [root_bounds.2]) h.grows
  filter_upwards [model_determinants h,w.eventually (eventually_ge_atTop 0)] with i g p
  refine ⟨?_,fun a n z u => g a n z ?_ u.profile⟩
  · exact_mod_cast p
  · simpa only [Nat.cast_add_one] using u.cap

end
end EPI.Elliptic
