import EPI.CobleDimension

/-! At a marked point the lowest nonzero homogeneous component of a product is the product of the lowest components. This gives exact cancellation of orders. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

def ExactOrder (p : K × K) (f : R K) (m : ℕ) :=
  f ∈ markedIdeal p ^ m ∧ f ∉ markedIdeal p ^ (m+1)

theorem low (h : f ∈ markedIdeal p ^ m) (a : Fin 2 →₀ ℕ)
    (u : a.degree < m) : (shift p f).coeff a = 0 := by
  rw [degree_eq] at u
  simpa using (marked_iff p _ _).mp h _ _ u

theorem ExactOrder.ne (h : ExactOrder p f m) : f ≠ 0 :=
  fun e => h.2 (e.symm ▸ Ideal.zero_mem _)

theorem ExactOrder.le (h : ExactOrder p f m) (e : f ∈ markedIdeal p ^ n) : n ≤ m :=
  le_of_not_gt fun u => h.2 (Ideal.pow_le_pow_right u e)

theorem ExactOrder.iff (h : ExactOrder p f m) : f ∈ markedIdeal p ^ n ↔ n ≤ m :=
  ⟨h.le,fun u => Ideal.pow_le_pow_right u h.1⟩

theorem ExactOrder.unique (h : ExactOrder p f m) (e : ExactOrder p f n) : m = n :=
  le_antisymm (e.le h.1) (h.le e.1)

theorem ExactOrder.initial (h : ExactOrder p f m) :
    homogeneousComponent m (shift p f) ≠ 0 := by
  intro e
  apply h.2
  rw [marked_iff]
  intro a b q
  rcases lt_or_eq_of_le (show a+b ≤ m by omega) with l|l
  · exact (marked_iff _ _ _).mp h.1 _ _ l
  have t := congrArg (fun w : R K => w.coeff (EPI.PolynomialJet.index a b)) e
  simpa [coeff_homogeneousComponent,l] using t

theorem initial_prod (hf : f ∈ markedIdeal p ^ m) (hg : g ∈ markedIdeal p ^ n)
    (d : Fin 2 →₀ ℕ) (u : d.degree = m+n) :
    (homogeneousComponent m (shift p f)*homogeneousComponent n (shift p g)).coeff d =
      (shift p (f*g)).coeff d := by
  rw [map_mul,coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ab h
  have t := mem_antidiagonal.mp h
  rw [← t,map_add] at u
  rw [coeff_homogeneousComponent,coeff_homogeneousComponent]
  by_cases v : ab.1.degree = m
  · simp [v,show ab.2.degree = n by omega]
  by_cases w : ab.1.degree < m
  · simp [low hf _ w]
  simp [low hg _ (show ab.2.degree < n by omega)]

theorem ExactOrder.mul (h : ExactOrder p f m) (e : ExactOrder p g n) :
    ExactOrder p (f*g) (m+n) := by
  refine ⟨by rw [pow_add];exact Ideal.mul_mem_mul h.1 e.1,?_⟩
  intro t
  apply mul_ne_zero h.initial e.initial
  have y := (homogeneousComponent_isHomogeneous m (shift p f)).mul
    (homogeneousComponent_isHomogeneous n (shift p g))
  rw [← homogeneousComponent_eq_self y]
  ext d
  rw [coeff_homogeneousComponent]
  split
  · rename_i a
    rw [initial_prod h.1 e.1 d a]
    exact low t _ (by omega)
  rfl

end
end EPI.Incidence.Coble
