import EPIPaperIProfilePullback

/-! Division by an exceptional equation is unique over each infinitesimal
base when the equation is nonzero on the integral special fibre. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {x y t d g c z : A} {p q w a b : ℕ} {ρ : A →+* B}
variable {X Y T F : R}
variable [IsDomain A] [IsDomain B]

theorem Parameter.cancel_truncated (P : Parameter ρ t) (hd : ρ d ≠ 0) {n : ℕ}
    (h : t^n ∣ d*g) : t^n ∣ g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨r,e⟩ := h
    have l := congrArg ρ e
    rw [map_mul,map_mul,map_mul,P.vanish,zero_mul,zero_mul] at l
    obtain ⟨g',rfl⟩ := P.ker g ((mul_eq_zero.mp l).resolve_left hd)
    rw [mul_left_comm, mul_assoc] at e
    rw [pow_succ']
    exact mul_dvd_mul_left t (ih ⟨r,mul_left_cancel₀ P.ne e⟩)

theorem Parameter.match_division (P : Parameter ρ t) (hd : ρ d ≠ 0)
    {n : ℕ} {d' g' f r : A} (eq : d' = d*r)
    (u : t^n ∣ f - d*g) (v : t^n ∣ f - d'*g') :
    t^n ∣ g - r*g' := by
  apply P.cancel_truncated hd
  rw [mul_sub,← mul_assoc,← eq]
  simpa only [sub_sub_sub_cancel_left] using dvd_sub v u

omit [IsDomain A] in
theorem weight_of_power {w : ℕ} (x : A) (q : ℕ) (h : t^w ∣ g) :
    g ∈ initialWeightIdeal x t q w := by
  obtain ⟨z,rfl⟩ := h
  apply Ideal.mul_mem_right
  simpa using monomial_mem_initialWeightIdeal x t q w 0 w (by simp)

end
end EPI.Incidence.Coble.TwoWeights
