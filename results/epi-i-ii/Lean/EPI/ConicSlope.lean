import EPI.ConicStarResult
import EPI.ConicTriangleResult
import EPI.QuartetMotion

/-! A cofinite choice of the free direction admits finite slopes on
all marked edges. The complementary axis may itself be a marked edge. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

def width (p : K) (a b : K × K) := xcoord p b - xcoord p a
def slope (p : K) (a b : K × K) := (b.2-a.2) / width p a b

structure Along (p x : K) (a b : K × K) : Prop where
  nonzero : width p a b ≠ 0
  equation : b.2-a.2 = width p a b * x

theorem take_slope (h : a ≠ b) : ∀ᶠ p in cofinite, Along p (slope p a b) a b := by
  have w : ∀ᶠ p in cofinite, width p a b ≠ 0 := by
    by_cases e : a.2 = b.2
    · refine Eventually.of_forall (fun p g => h (Prod.ext ?_ e))
      unfold width xcoord at g
      rw [e] at g
      linear_combination -g
    have nz := sub_ne_zero.mpr (Ne.symm e)
    have f : ∀ᶠ p : K in cofinite, p ≠ (b.1-a.1)/(b.2-a.2) :=
      (Set.finite_singleton _).compl_mem_cofinite
    filter_upwards [f] with p hp
    intro g
    apply hp
    rw [eq_div_iff nz]
    unfold width xcoord at g
    linear_combination -g
  exact w.mono fun p hp => ⟨hp,(mul_div_cancel₀ _ hp).symm⟩

variable {s : K}

theorem Along.different (h : Along s x a b) (g : Along s y a c)
    (e : area a b c ≠ 0) : x ≠ y := by
  rintro rfl
  apply e
  have u := h.equation
  have v := g.equation
  unfold width xcoord at u v
  unfold area
  linear_combination (b.1-s*b.2-(a.1-s*a.2))*v - (c.1-s*c.2-(a.1-s*a.2))*u

theorem Along.reverse (h : Along s x a b) : Along s x b a := by
  constructor
  · rw [width,← neg_sub,neg_ne_zero]
    exact h.nonzero
  · have g := h.equation
    unfold width at *
    linear_combination -g

end
end EPI.Quartet.Conic
