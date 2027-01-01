import EPIEllipticTateLineSignedMark

/-! The determinant has exactly two zeros on the double period, with the theta factors fixed by their multipliers. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem cl_mul_q (q z : Kˣ) : cl q (q*z) = cl q z := by
  have e : cl q q = 1 := by
    change (QuotientGroup.mk q : Point q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers q
  rw [map_mul,e]
  exact _root_.one_mul (cl q z)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem of_double (h : z ∈ Subgroup.zpowers (q^2)) : cl q z = 1 := by
  obtain ⟨k,rfl⟩ := h
  have e : cl q q = 1 := by
    change (QuotientGroup.mk q : Point q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers q
  rw [map_zpow,map_pow,e,one_pow,one_zpow]

theorem det_ne (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) :
    det q p (-p) ≠ 0 := by
  rw [det_negative q]
  refine mul_ne_zero (mul_ne_zero h₂ ?_) ?_
  · exact fun h => hp (of_double ((tateTheta_eq_zero_iff _ p (sq_lt hq)).mp h))
  · exact fun h => hp ((cl_mul_q q p).symm.trans
      (of_double ((tateTheta_eq_zero_iff _ (q*p) (sq_lt hq)).mp h)))

theorem det_formula (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ ∀ z,
      det q p z = r * theta (q^2) (p/q) z * theta (q^2) p z := by
  obtain ⟨r,e⟩ := (det_rep hq p).two (det_mark q p)
  refine ⟨r,?_,e⟩
  intro h
  apply det_ne hq hp h₂
  rw [e,h,zero_mul,zero_mul]

end
end EPI.Elliptic.TateLine
