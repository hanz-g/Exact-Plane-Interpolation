import EPI.AdjointValuation

/-! Bridge to the actual power of the marked maximal ideal at an arbitrary
center. The quotient by an equation of order v lowers the exponent by v. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

theorem Exact.cancel (x : Exact l n f) (e : l = 0 ∨ Prime l) (m : ℕ) (g : R K) :
    Weight l m (f*g) ↔ Weight l (m-n) g := by
  by_cases z : g = 0
  · rw [z,mul_zero]
    exact iff_of_true (weight_zero _ _) (weight_zero _ _)
  obtain ⟨k,c⟩ := order_exists e z
  rw [(x.mul c e).iff,c.iff]
  omega

theorem ordinary (p : K × K) (f : R K) (m : ℕ) :
    Weight 0 m (shift p f) ↔ f ∈ markedIdeal p ^ m := by
  constructor
  · intro h
    rw [marked_iff]
    intro x y t
    have a := h (x+y)
    rw [zero_pow (by omega : m-(x+y) ≠ 0),zero_dvd_iff] at a
    have b := congrArg (fun u : R K => u.coeff (index x y)) a
    simpa [top,coeff_homogeneousComponent] using b
  · intro h j
    by_cases q : j < m
    · rw [EPI.Endpoint.top_suppressed p h q]
      exact dvd_zero _
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt q),pow_zero]
    exact one_dvd _

theorem ordinary_residual (h : Exact 0 n (shift p f)) (m : ℕ) :
    residualIdeal (markedIdeal p^m) f = markedIdeal p^(m-n) := by
  ext u
  rw [residual_iff,← ordinary,← ordinary,map_mul,h.cancel (Or.inl rfl)]

theorem finite_power (p : K × K) (m : ℕ) : Module.Finite K (R K ⧸ markedIdeal p^m) :=
  Module.Finite.equiv (quotientJet p m).symm

theorem ordinary_length (h : Exact 0 n (shift p f)) (m : ℕ) :
    colength (traceIdeal (markedIdeal p^m) f) + tri (m-n) = tri m := by
  let _ := finite_power p m
  have a := trace_length (markedIdeal p^m) f
  rw [ordinary_residual h,colength,colength,colength,quotient_length,quotient_length] at a
  exact a

end
end EPI.Adjoint
