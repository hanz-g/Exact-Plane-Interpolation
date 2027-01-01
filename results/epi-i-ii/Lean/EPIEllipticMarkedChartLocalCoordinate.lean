import EPIEllipticMarkedChartAffineBranch

/-! A transverse line through the smooth point forces the appropriate centred coordinate to have order one. Both choices of coordinate are covered. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B u v : S} {x y z w : PowerSeries S}


theorem Branch.centre (h : Branch A B u v x y) : Branch A B u v (C u) (C v) := by
  refine ⟨?_,constantCoeff_C _,constantCoeff_C _⟩
  have f := h.eqn
  unfold Curve at f ⊢
  have g := congrArg constantCoeff f
  simp only [map_add,map_mul,map_pow,constantCoeff_C,h.fst,h.snd] at g
  simpa only [map_add,map_mul,map_pow] using congrArg (C (R:=S)) g

theorem Immersed.parameter (l : Immersed x y) (h : Branch A B u v x y)
    (a : z ∣ x - C u) (b : z ∣ y - C v) (k : X ∣ z) : AtOrder 1 z := by
  obtain ⟨i,j,r,t⟩ := l
  have w := X_dvd_iff.mp (t.positive (by decide))
  simp only [map_add,map_mul,constantCoeff_C,h.fst,h.snd] at w
  have e := congrArg (C (R:=S)) w
  simp only [map_add,map_mul,map_zero] at e
  have n : z ∣ C i + C j*x + C r*y := by
    rw [show C i + C j*x + C r*y = C j*(x - C u) + C r*(y - C v)
      from by linear_combination e]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  exact order_of_dvd (by rwa [pow_one]) fun m => t.strict (m.trans n)

theorem Branch.local_x (h : Branch A B u v x y) (k : Immersed x y)
    (l : v+v+u ≠ 0) : AtOrder 1 (x - C u) :=
  k.parameter h (dvd_refl _) (h.first h.centre l) (by rw [X_dvd_iff,map_sub,constantCoeff_C,h.fst,sub_self])

theorem Branch.local_y (h : Branch A B u v x y) (k : Immersed x y)
    (l : u^2+u*u+u^2+A - v ≠ 0) : AtOrder 1 (y - C v) :=
  k.parameter h (h.second h.centre l) (dvd_refl _) (by rw [X_dvd_iff,map_sub,constantCoeff_C,h.snd,sub_self])

end
end EPI.Elliptic.MarkedChart
