import EPI.SexticRayFactor

/-! A cubic on three distinct rays through a double point vanishes
if it passes through the indicated two points on every ray and one more mark. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem ray₂ (p q : K × K) : atTime p q 2 = (2*q.1-p.1,2*q.2-p.2) := by
  ext <;> simp only [atTime] <;> ring

theorem away (h : area p q r ≠ 0) : area p q (atTime p r 2) ≠ 0 := by
  rw [ray₂,show area p q (2*r.1-p.1,2*r.2-p.2) = 2 * area p q r by unfold area;ring]
  exact mul_ne_zero two_ne_zero h

omit [CharZero K] in
theorem line_zero (a : area p q r ≠ 0) (h : f.totalDegree ≤ 1)
    (u : f ∈ markedIdeal p) (v : f ∈ markedIdeal q) (w : f ∈ markedIdeal r) : f = 0 := by
  have e := PlaneLine.forced (neq a) (show f ∈ markedIdeal p ^ 1 by simpa)
    (show f ∈ markedIdeal q ^ 1 by simpa) (by omega)
  obtain ⟨g,rfl⟩ := e
  rw [zero_constant (decrease a h) (retain a w),mul_zero]

theorem ray_conic {s : K × K} (e : area p q r ≠ 0) (b : area p q s ≠ 0)
    (t : area r (atTime p r 2) s ≠ 0) (h : f.totalDegree ≤ 2)
    (u : f ∈ markedIdeal p) (v : f ∈ markedIdeal q) (w : f ∈ markedIdeal (atTime p q 2))
    (y : f ∈ markedIdeal r) (z : f ∈ markedIdeal (atTime p r 2))
    (x : f ∈ markedIdeal s) : f = 0 := by
  obtain ⟨g,rfl⟩ := triple (neq e) h (show f ∈ markedIdeal p ^ 1 by simpa) v w
  rw [line_zero t (decrease e h) (retain e y) (retain (away e) z) (retain b x),mul_zero]

theorem ray_cubic {s t : K × K}
    (a : area p q r ≠ 0) (b : area p q s ≠ 0) (c : area p q t ≠ 0)
    (l : area p r s ≠ 0) (k : area p r t ≠ 0) (e : area s (atTime p s 2) t ≠ 0)
    (h : f.totalDegree ≤ 3) (u : f ∈ markedIdeal p ^ 2)
    (v : f ∈ markedIdeal q) (v' : f ∈ markedIdeal (atTime p q 2))
    (w : f ∈ markedIdeal r) (w' : f ∈ markedIdeal (atTime p r 2))
    (y : f ∈ markedIdeal s) (y' : f ∈ markedIdeal (atTime p s 2))
    (x : f ∈ markedIdeal t) : f = 0 := by
  obtain ⟨g,rfl⟩ := triple (neq a) h u v v'
  have d : g ∈ markedIdeal p := by simpa using (drop (m:=1) (neq a) u)
  rw [ray_conic l k e (decrease a h) d (retain a w) (retain (away a) w')
    (retain b y) (retain (away b) y') (retain c x),mul_zero]

end Sextic

end
end EPI.Quartet
