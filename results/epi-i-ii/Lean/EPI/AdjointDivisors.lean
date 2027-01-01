import EPI.AdjointInitial

/-! If the two binary variables take a leading form into the same principal
ideal, the form itself belongs to it. This is used in the saturation argument. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

theorem two_variables (a : g ∣ X 0 * f) (b : g ∣ X 1 * f) : g ∣ f := by
  by_cases e : g = 0
  · rw [e,zero_dvd_iff] at a
    rw [e,zero_dvd_iff]
    exact (mul_eq_zero.mp a).resolve_left (X_ne_zero _)
  obtain ⟨p,l⟩ := a
  obtain ⟨q,r⟩ := b
  have h : X 1 * p = X 0 * q := by
    apply mul_left_cancel₀ e
    rw [mul_left_comm g,← l,mul_left_comm g,← r,mul_left_comm]
  have c : (X (0:Fin 2) : R K) ∣ X 1 * p := ⟨q,h⟩
  obtain ⟨t,rfl⟩ := (prime_X.dvd_or_dvd c).resolve_left (EPI.Endpoint.transverse_variables K)
  exact ⟨t,mul_left_cancel₀ (X_ne_zero (0:Fin 2))
    (l.trans (mul_left_comm ..))⟩

theorem high_variable (a : u ∈ cut K (n+1)) (b : v ∈ cut K (n+1))
    (i : Fin 2) (e : g ∣ X i*u-v) : top g.totalDegree g ∣ X i * top n u := by
  have x : (X i : R K).totalDegree ≤ 1 := by simp
  have w : (X i*u-v).totalDegree ≤ 1+n :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans
      (Nat.add_le_add x (degree_of_cut a))) ((degree_of_cut b).trans (Nat.le_add_left ..)))
  have h := high_dvd e w
  have c : top (1+n) v = 0 := by rw [add_comm];exact erase_top b
  rw [map_sub,c,sub_zero,top_mul x (degree_of_cut a),
    show top 1 (X i : R K) = X i from homogeneousComponent_eq_self (isHomogeneous_X _ _)] at h
  exact h

end
end EPI.Adjoint
