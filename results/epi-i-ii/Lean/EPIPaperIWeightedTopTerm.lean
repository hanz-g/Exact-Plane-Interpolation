import EPIPaperIWeightChartCongruence

/-! At an integral top weight, the last coefficient can be read from
the central polynomial modulo just one additional power of the divisor. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {x y t d g c z : A} {p q w a b : ℕ} {ρ : A →+* B}
variable {X Y T F : R}
variable [IsDomain A] [IsDomain B]

omit [IsDomain A] [IsDomain B] in
theorem Parameter.weighted_last (P : Parameter ρ t) (hq : 0 < q)
    (v : Fin (q*a/q+1) → A) :
    ρ (weightedSum x t q (q*a) v) = (ρ x)^a * ρ (v (Fin.last _)) := by
  change ρ (∑ i, v i * (x^i.val * t^(q*a-q*i.val))) = _
  rw [map_sum, Finset.sum_eq_single_of_mem (Fin.last (q*a/q)) (Finset.mem_univ _)]
  · rw [map_mul, map_mul, map_pow, map_pow,show (Fin.last (q*a/q)).val = a from Nat.mul_div_cancel_left _ hq,
        Nat.sub_self,pow_zero,mul_one,mul_comm]
  · intro i _ hi
    have l : i.val < q*a/q := Fin.lt_last_iff_ne_last.mpr hi
    have l : i.val < a := lt_of_lt_of_eq l (Nat.mul_div_cancel_left _ hq)
    have pos := Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left l hq)
    rw [map_mul,map_mul,map_pow ρ t,P.vanish,zero_pow pos.ne',mul_zero,mul_zero]

omit [IsDomain A] in
theorem Parameter.top_congr (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (v : Fin (q*a/q+1) → A)
    (h : g - weightedSum x t q (q*a) v ∈ initialWeightIdeal x t q (q*a+1))
    {r : B} (e : ρ x ^ (a+1) ∣ ρ g - (ρ x)^a*r) :
    ρ x ∣ ρ (v (Fin.last _)) - r := by
  have k := P.special_dvd hq h
  rw [ceil_successor hq,map_sub,P.weighted_last hq] at k
  have j := dvd_sub e k
  rw [sub_sub_sub_cancel_left,← mul_sub,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ hx)] at j
  exact j

end
end EPI.Incidence.Coble.TwoWeights
