import EPI.SexticRayCubic

/-! The two residual conics after strengthening the first or the
second center are both zero. No genericity of the simple points is used. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable {s t : K × K}
theorem double_conic (a : area p q r ≠ 0) (b : area p q s ≠ 0)
    (e : area p r s ≠ 0) (h : f.totalDegree ≤ 2) (u : f ∈ markedIdeal p ^ 2)
    (v : f ∈ markedIdeal q) (w : f ∈ markedIdeal r) (y : f ∈ markedIdeal s) : f = 0 := by
  obtain ⟨g,rfl⟩ := PlaneLine.forced (neq a) u (show f ∈ markedIdeal q ^ 1 by simpa) (by omega)
  have l : g ∈ markedIdeal p := by simpa using (drop (m:=1) (neq a) u)
  rw [line_zero e (decrease a h) l (retain a w) (retain b y),mul_zero]

theorem ordinary_conic [CharZero K] (a : area p q r ≠ 0) (b : area p q s ≠ 0)
    (e : area p q t ≠ 0) (l : area r s t ≠ 0) (h : f.totalDegree ≤ 2)
    (u : f ∈ markedIdeal p) (x : f ∈ markedIdeal t)
    (v : f ∈ markedIdeal q) (v' : f ∈ markedIdeal (atTime p q 2))
    (w : f ∈ markedIdeal r) (y : f ∈ markedIdeal s) : f = 0 := by
  obtain ⟨g,rfl⟩ := triple (neq a) h (show f ∈ markedIdeal p ^ 1 by simpa) v v'
  rw [line_zero l (decrease a h) (retain a w) (retain b y) (retain e x),mul_zero]

end Sextic

end
end EPI.Quartet
