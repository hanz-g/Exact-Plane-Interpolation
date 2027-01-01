import EPIEllipticTateLineAffineSmooth

/-! At a fixed smooth point of a Weierstrass cubic, the difference of two solutions satisfies a linear relation with one unit coefficient. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
local notation "Dₛ" => PowerSeries S
variable {A B u v : S} {x y z w : PowerSeries S}


def Curve (A B : S) (x y : Dₛ) : Prop :=
  y^2 + x*y = x^3 + C A*x + C B

def Regular (A u v : S) : Prop :=
  v+v+u ≠ 0 ∨ u^2+u*u+u^2+A - v ≠ 0

structure Branch (A B u v : S) (x y : Dₛ) : Prop where
  eqn : Curve A B x y
  fst : constantCoeff x = u
  snd : constantCoeff y = v

def Immersed (x y : Dₛ) : Prop :=
  ∃ a b c : S, AtOrder 1 (C a + C b*x + C c*y)

theorem Branch.chord (h : Branch A B u v x y) (k : Branch A B u v z w) :
    (y - w)*(y+w+x) = (x - z)*(x^2+x*z+z^2+C A - w) := by
  have f := h.eqn
  have g := k.eqn
  unfold Curve at f g
  linear_combination f - g

theorem Branch.first (h : Branch A B u v x y) (k : Branch A B u v z w)
    (l : v+v+u ≠ 0) : x - z ∣ y - w := by
  have t : IsUnit (y+w+x) := by
    rw [isUnit_iff_constantCoeff,map_add,map_add,h.snd,k.snd,h.fst]
    exact l.isUnit
  exact (t.dvd_mul_right).mp (by rw [h.chord k];exact dvd_mul_right _ _)

theorem Branch.second (h : Branch A B u v x y) (k : Branch A B u v z w)
    (l : u^2+u*u+u^2+A - v ≠ 0) : y - w ∣ x - z := by
  have t : IsUnit (x^2+x*z+z^2+C A - w) := by
    simp only [isUnit_iff_constantCoeff,map_add,map_mul,map_sub,map_pow,constantCoeff_C,
      h.fst,k.fst,k.snd]
    exact l.isUnit
  exact (t.dvd_mul_right).mp (by rw [← h.chord k];exact dvd_mul_right _ _)

end
end EPI.Elliptic.MarkedChart
