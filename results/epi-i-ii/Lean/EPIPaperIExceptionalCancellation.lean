import EPIPaperITopSymbolKernel

/-! A weighted condition can be tested off an auxiliary divisor. It suffices
that its restriction to the curve is regular, even on a nonfactorial chart. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

theorem regular_power [IsDomain B] {x d : B} (hx : x ≠ 0)
    (reg : ∀ z, x ∣ d*z → x ∣ z) (n : ℕ) (z : B) (h : x^n ∣ d*z) : x^n ∣ z := by
  induction n generalizing z with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨r,rfl⟩ := reg z ((dvd_mul_right _ _).trans h)
    rw [mul_left_comm d x] at h
    obtain ⟨c,hc⟩ := h
    rw [mul_assoc] at hc
    exact mul_dvd_mul_left x (ih r ⟨c,mul_left_cancel₀ hx hc⟩)

variable [IsDomain A] [IsDomain B]

theorem Parameter.cancel_aux (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (reg : ∀ z, ρ x ∣ ρ d*z → ρ x ∣ z) (hq : 0 < q)
    (h : d*g ∈ initialWeightIdeal x t q w) : g ∈ initialWeightIdeal x t q w := by
  induction w generalizing g with
  | zero =>
    simpa using Ideal.mul_mem_right g _ (mem_pow x t q 0 0 (Nat.zero_le _))
  | succ w ih =>
    have l := P.special_dvd hq h
    rw [map_mul] at l
    obtain ⟨r,hr⟩ := regular_power hx reg _ _ l
    obtain ⟨s,rfl⟩ := P.onto r
    obtain ⟨z,hz⟩ := P.ker (g - x^ceil (w+1) q*s)
      (by rw [map_sub,map_mul,map_pow,hr,sub_self])
    have e : g = x^ceil (w+1) q*s + t*z := by rw [← hz,add_sub_cancel]
    have f := Ideal.mul_mem_right s _ (mem_pow x t q (w+1) _ (ceil_min hq _))
    have c : t*(d*z) ∈ initialWeightIdeal x t q (w+1) := by
      rw [mul_left_comm t d,← hz,mul_sub]
      exact Ideal.sub_mem _ h (Ideal.mul_mem_left _ _ f)
    rw [e]
    exact Ideal.add_mem _ f (raise _ _ _ _ (ih (P.colon hx hq c)))

theorem Parameter.cancel_iff [DecompositionMonoid B] (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (cop : IsRelPrime (ρ x) (ρ d)) (hq : 0 < q) :
    d*g ∈ initialWeightIdeal x t q w ↔ g ∈ initialWeightIdeal x t q w :=
  ⟨P.cancel_aux hx (fun _ => cop.dvd_of_dvd_mul_left) hq,Ideal.mul_mem_left _ _⟩

end
end EPI.Incidence.Coble.TwoWeights
