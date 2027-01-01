import EPI.AdjointPlateau

/-! Divisibility of top binary forms and cancellation of the leading layer
of an affine multiple. These statements also cover a zero top layer. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

theorem degree_of_cut (a : f ∈ cut K (n+1)) : f.totalDegree ≤ n := by
  rw [mem_cut] at a
  rcases a with rfl|a
  · simp
  omega

theorem erase_top (a : f ∈ cut K n) : top n f = 0 := by
  exact (vanish (degree_of_cut (extend (Nat.le_succ _) a))).mpr (mem_cut.mp a)

theorem high_ne (a : f ≠ 0) : top f.totalDegree f ≠ 0 := by
  rw [Ne,vanish (le_refl _)]
  simp [a]

theorem high_mul (a : f ≠ 0) (b : g ≠ 0) :
    top (f*g).totalDegree (f*g) = top f.totalDegree f * top g.totalDegree g := by
  rw [totalDegree_mul_of_isDomain a b,top_mul (le_refl _) (le_refl _)]

theorem high_dvd (a : g ∣ f) (e : f.totalDegree ≤ n) :
    top g.totalDegree g ∣ top n f := by
  by_cases z : f = 0
  · rw [z,map_zero]; exact dvd_zero _
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · obtain ⟨h,rfl⟩ := a
    rw [high_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
    exact dvd_mul_right ..
  rw [homogeneousComponent_eq_zero _ _ l]
  exact dvd_zero _

theorem lower_mod (a : f.totalDegree ≤ n) (e : top g.totalDegree g ∣ top n f) :
    ∃ t : R K, f-g*t ∈ cut K n := by
  by_cases z : top n f = 0
  · exact ⟨0,by rw [mul_zero,sub_zero]; exact mem_cut.mpr ((vanish a).mp z)⟩
  obtain ⟨t,h⟩ := e
  have y : top g.totalDegree g * t ≠ 0 := h ▸ z
  have m := left_ne_zero_of_mul y
  have b := right_ne_zero_of_mul y
  have j := congrArg totalDegree h
  rw [(homogeneousComponent_isHomogeneous ..).totalDegree z,
    totalDegree_mul_of_isDomain m b,(homogeneousComponent_isHomogeneous ..).totalDegree m] at j
  have c : (g*t).totalDegree ≤ n := (totalDegree_mul ..).trans_eq j.symm
  have p : top n (g*t) = top n f := by
    rw [h,j,top_mul (le_refl _) (le_refl _)]
    have l := congrArg (top n) h
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous ..)] at l
    conv_rhs at l => lhs; rw [j]
    rw [top_mul (f:=top g.totalDegree g)
        (le_of_eq ((homogeneousComponent_isHomogeneous ..).totalDegree m)) (le_refl _),
      homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous ..)] at l
    exact l.symm.trans h
  exact ⟨t,mem_cut.mpr ((vanish ((totalDegree_sub ..).trans (max_le a c))).mp
    (by rw [map_sub,p,sub_self]))⟩

end
end EPI.Adjoint
