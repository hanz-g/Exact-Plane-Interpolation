import EPIPaperICobleWeightedRegularPairDivision

/-! Before constructing the associated graded basis, isolate its
V-free coefficient over the exact quotient R/(U,V). No degree argument
or geometric lift has been put in the algebraic hypotheses. -/
namespace EPIPaperI.CobleWeightedHeadCoefficient
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedRegularPairDivision
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem weight_head_coefficient_mem_pair
    (U V c r : R) (l : ℕ)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (hr : r ∈ Ideal.span ({V} : Set R))
    (h : c*U^l + r ∈ weightIdeal U V (l+1)) :
    c ∈ Ideal.span ({U} : Set R) ⊔ Ideal.span ({V} : Set R) := by
  let J : Ideal R := Ideal.span ({V} : Set R)
  let m : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hV : m V = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  have hr₀ : m r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
  rw [weight_split_V] at h
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hy
  have e := congrArg m hxy
  rw [hd, ←hz, map_add, map_mul, map_pow, map_mul, hV, zero_mul, add_zero,
    map_add, map_mul, map_pow, hr₀, add_zero] at e
  have e' : (m U)^l * (m U * m d) = (m U)^l * m c := by
    rw [pow_succ] at e
    calc
      _ = ((m U)^l * m U)*m d := by ring
      _ = m c*(m U)^l := e
      _ = _ := mul_comm _ _
  have hmc : m U * m d = m c := (IsLeftRegular.pow l hU) e'
  have hrest : c-U*d ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (c-U*d) = 0
    rw [map_sub,map_mul,hmc,sub_self]
  exact Submodule.mem_sup.mpr
    ⟨U*d, Ideal.mem_span_singleton.mpr ⟨d,rfl⟩, c-U*d, hrest, by ring⟩

theorem weight_pair_coefficient_times_U_pow (U V c : R) (l : ℕ)
    (hc : c ∈ Ideal.span ({U} : Set R) ⊔ Ideal.span ({V} : Set R)) :
    c * U^l ∈ weightIdeal U V (l+1) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hc
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hy
  have h₁ : U^(l+1) ∈ weightIdeal U V (l+1) := by
    simpa only [pow_zero,mul_one] using (weight_monomial U V (l+1) (l+1) 0 (by omega))
  have h₂ : U^l*V ∈ weightIdeal U V (l+1) := by
    simpa only [pow_one] using (weight_monomial U V (l+1) l 1 (by omega))
  rw [show c*U^l = a*U^(l+1) + b*(U^l*V) by rw [←hxy,ha,hb,pow_succ]; ring]
  exact (weightIdeal U V (l+1)).add_mem ((weightIdeal U V (l+1)).mul_mem_left a h₁)
    ((weightIdeal U V (l+1)).mul_mem_left b h₂)

end
end EPIPaperI.CobleWeightedHeadCoefficient
