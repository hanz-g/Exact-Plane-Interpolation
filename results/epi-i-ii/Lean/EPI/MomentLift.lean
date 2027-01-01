import EPI.MomentChecks
import EPI.MomentPerturb

/-! The four perturbed upper poles of I §7.4 at a common positive displacement of the two slopes. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace Row

def slope (r : Row) : ℝ := (r.lam:ℝ)/(2*r.den)
def shortSlope (r : Row) : ℝ := (r.sig:ℝ)/r.den

def Raised (r : Row) (i : ℕ) (l s : ℝ) : Prop :=
  ∃ x y z : ℤ, r.highL i = x+y+z ∧
    Strict (1/4+l*r.j i/2) x ∧ Strict (-1/4+l*r.j i/2) y ∧
    Strict ((1-s)*r.j i/2) z ∧ Strict (9*(r.n:ℝ)/2-s*r.j i/2) (r.highR i)

variable {r : Row} {i : ℕ} {t : ℝ}

theorem odd (e : 2 ∣ r.a) (i : ℕ) (w : i < r.a) :
    r.j i ≠ 0 ∧ |r.j i| < (r.a:ℤ) := by
  unfold j n
  rw [abs_lt]
  omega

theorem raised (s : r.Slopes) (e : 2 ∣ r.a) (w : i < r.a)
    (z : 0 < t) (u : t*r.a < 1) :
    r.Raised i (r.slope+t/(2*r.den)) (r.shortSlope+t/(2*r.den)) := by
  obtain ⟨x,y⟩ := odd e i w
  have d : 0 < 4*r.den := by have := s.1;have := s.2.1; omega
  have b : (0:ℝ)<r.den := by exact_mod_cast (show 0 < r.den by omega)
  have p : |t*r.j i| < 1 := by
    rw [abs_mul,abs_of_pos z]
    exact (mul_lt_mul_of_pos_left (show |(r.j i:ℝ)| < r.a by exact_mod_cast y) z).trans u
  have g := perturb d z p x
  have v : |t*(-r.j i:ℤ)| < 1 := by simpa using p
  have h := perturb d z v (neg_ne_zero.mpr x)
  have i₁ := g (r.lam*r.j i+r.den)
  have i₂ := g (r.lam*r.j i-r.den)
  have i₃ := h (2*(r.den-r.sig)*r.j i)
  have i₄ := h (18*r.n*r.den-2*r.sig*r.j i)
  simp only [neg_lt_zero] at i₃ i₄
  push_cast at i₁ i₂ i₃ i₄
  refine ⟨(r.lam*r.j i+r.den-(if r.j i<0 then 1 else 0))/(4*r.den),
    (r.lam*r.j i-r.den-(if r.j i<0 then 1 else 0))/(4*r.den),
    (2*(r.den-r.sig)*r.j i-(if 0<r.j i then 1 else 0))/(4*r.den),?_,?_,?_,?_,?_⟩
  · dsimp only [highL]
    rw [show r.lam*r.j i-(if r.j i < 0 then 1 else 0)+r.den =
      r.lam*r.j i+r.den-(if r.j i < 0 then 1 else 0) by ring,
      show r.lam*r.j i-(if r.j i < 0 then 1 else 0)-r.den =
      r.lam*r.j i-r.den-(if r.j i < 0 then 1 else 0) by ring]
  · unfold slope
    convert i₁ using 1
    field_simp
    ring
  · unfold slope
    convert i₂ using 1
    field_simp
    ring
  · unfold shortSlope
    convert i₃ using 1
    field_simp
    ring
  · unfold shortSlope highR
    convert i₄ using 1
    field_simp
    ring
end Row

end
end EPI.Tail.Middle
