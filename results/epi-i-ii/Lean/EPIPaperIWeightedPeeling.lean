import EPIPaperIGradedRepresentatives

/-! Peeling a weighted layer. Reduce the last coefficient first,
remove its multiple of the higher ideal, then cancel t^q. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}

theorem ceil_successor (hq : 0 < q) (m : ℕ) : ceil (q*m+1) q = m+1 := by
  apply le_antisymm
  · rw [ceil_le hq,Nat.mul_succ]
    omega
  · exact Nat.succ_le_of_lt (not_le.mp (fun a => by
      have := (ceil_le hq _ _).mp a
      omega))

theorem Parameter.coeff_mem (P : Parameter ρ t) :
    g ∈ Ideal.span ({x,t} : Set A) ↔ ρ x ∣ ρ g := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,map_mul,P.vanish,mul_zero,add_zero]
    exact dvd_mul_left _ _
  · rintro ⟨a,h⟩
    obtain ⟨y,rfl⟩ := P.onto a
    obtain ⟨s,hs⟩ := P.ker (g-y*x) (by rw [map_sub,map_mul,h,mul_comm,sub_self])
    exact ⟨y,s,by rw [mul_comm s,← hs];ring⟩

variable [IsDomain B]

theorem Parameter.colon_pow [IsDomain A] (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (h : t^r*g ∈ initialWeightIdeal x t q (w+r)) :
    g ∈ initialWeightIdeal x t q w := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_assoc] at h
    apply ih
    exact P.colon hx hq h

theorem Parameter.peel (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (h : t^q*g + y*x^m ∈ initialWeightIdeal x t q (q*m+1)) :
    y ∈ Ideal.span ({x,t} : Set A) := by
  have c := P.special_dvd hq h
  rw [map_add,map_mul,map_pow,P.vanish,zero_pow hq.ne',zero_mul,zero_add,
      map_mul,map_pow,ceil_successor hq,pow_succ,mul_comm (ρ y),
      mul_dvd_mul_iff_left (pow_ne_zero _ hx)] at c
  exact P.coeff_mem.mpr c

end
end EPI.Incidence.Coble.TwoWeights
