import EPI.PeriodConjugate
import EPI.PeriodIntegral

/-! In a number field, any nonzero integral element has an embedding of norm at least one. Apply this to the weighted difference of two exceptional exponents. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
open NumberField

variable {K L : Type*} [Field K] [Field L] {j n k i m : ℕ} {x : K}

def Aperiodic (x : K) := ∀ n : ℕ, 0 < n → x^n ≠ 1

theorem Aperiodic.xi (h : Aperiodic x) (p : x ≠ 0) : EPI.Period.xi x ≠ 0 := by
  intro v
  have t : x^4 = -1 := by
    have y := congrArg (fun z => z*x^2) v
    change (x^2+x⁻¹^2)*x^2 = 0*x^2 at y
    rw [add_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 p),zero_mul,← pow_add] at y
    exact eq_neg_of_add_eq_zero_left y
  apply h 8 (by decide)
  rw [show 8 = 4*2 by rfl,pow_mul,t,neg_sq,one_pow]

theorem Exceptional.map (h : Exceptional x n j) (f : K →+* L) : Exceptional (f x) n j := by
  obtain ⟨A,a,b,y⟩ := h
  exact ⟨A,a,b,y.map f⟩

theorem Exceptional.integral (h : Exceptional x n j) (p : x ≠ 0) (l : 3 ≤ j) (k : ℕ) :
    IsIntegral ℤ (xi x*(x^k-1)) := by
  obtain ⟨A,_,_,h⟩ := h
  have v := h.integral p l
  have g := h.inverse.integral (inv_ne_zero p) l
  exact ((v.pow 2).add (g.pow 2)).mul ((v.pow k).sub isIntegral_one)

variable [NumberField K]

theorem large_conjugate (p : IsIntegral ℤ x) (h : x ≠ 0) : ∃ f : K →+* ℂ, 1 ≤ ‖f x‖ := by
  let y : RingOfIntegers K := ⟨x,p⟩
  have t : y ≠ 0 := by
    intro k
    exact h (congrArg (fun z : RingOfIntegers K => (z:K)) k)
  by_contra! b
  let w := Classical.arbitrary (InfinitePlace K)
  have u (z : InfinitePlace K) : z y < 1 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact b _
  exact (u w).not_ge (InfinitePlace.one_le_of_lt_one t (fun z _ => u z))

theorem separated_field (p : x ≠ 0) (z : Aperiodic x)
    (h : Exceptional x n j) (g : Exceptional x m i)
    (a : 1000001 ≤ j) (b : 1000001 ≤ i) (r : j ≤ 10*n) (s : i ≤ 10*m)
    (v : n ≤ 10*j) (e : 4*i = k+4*j) (q : 0 < k) (c : k ≤ 4000) : False := by
  have u := h.integral p (by omega) k
  have f := mul_ne_zero (z.xi p) (sub_ne_zero.mpr (z k q))
  obtain ⟨σ,y⟩ := large_conjugate u f
  rw [map_mul,map_sub,map_one,map_pow,xi,map_add,map_pow,map_pow,map_inv₀] at y
  exact (all_conjugates (show σ x ≠ 0 by simpa using p) (h.map σ) (g.map σ) a b r s v e c).not_ge y

end
end EPI.Period
