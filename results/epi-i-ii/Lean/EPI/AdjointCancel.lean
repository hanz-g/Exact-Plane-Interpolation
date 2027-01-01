import EPI.AdjointCoprime

/-! Cancel a common divisor of maximal total degree. This argument only
uses the degree formula for nonzero products. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

theorem constant_unit (e : f ≠ 0) (a : f.totalDegree = 0) : IsUnit f := by
  have h := totalDegree_eq_zero_iff_eq_C.mp a
  have y : f.coeff 0 ≠ 0 := by
    intro t
    apply e
    rw [h,t,map_zero]
  exact h.symm ▸ (isUnit_iff_ne_zero.mpr y).map (C (σ:=Fin 2))

theorem degree_dvd (h : f ≠ 0) (e : u ∣ f) : u.totalDegree ≤ f.totalDegree := by
  obtain ⟨v,rfl⟩ := e
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact Nat.le_add_right ..

theorem cancel_pair (a : f ≠ 0) :
    ∃ (t u v : R K), f = t*u ∧ g = t*v ∧ IsRelPrime u v := by
  classical
  let P (m : ℕ) := ∃ t : R K, t ∣ f ∧ t ∣ g ∧ t.totalDegree = m
  have b : P 0 := ⟨1,one_dvd _,one_dvd _,by simp⟩
  obtain ⟨t,⟨u,rfl⟩,⟨v,rfl⟩,e⟩ := Nat.findGreatest_spec (Nat.zero_le f.totalDegree) b
  refine ⟨t,u,v,rfl,rfl,?_⟩
  intro x p q
  have i := mul_dvd_mul_left t p
  have j := mul_dvd_mul_left t q
  have l := Nat.le_findGreatest (degree_dvd a i) (show P (t*x).totalDegree from ⟨t*x,i,j,rfl⟩)
  have y := left_ne_zero_of_mul a
  have z := ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul a) p
  rw [totalDegree_mul_of_isDomain y z,← e] at l
  exact constant_unit z (by omega)

end
end EPI.Adjoint
