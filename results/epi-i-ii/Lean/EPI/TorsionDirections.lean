import EPI.TorsionSectionLift

/-! Specialization of a transverse direction and of its linear equation. Coefficients that disappear on the special fiber enter the evaluation sum with value zero. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {x : Fin 2 → K} {y : Fin 2 → L}

theorem Coeff.top_pair (h : Coeff p f g) (d : ℕ) : Coeff p (top d f) (top d g) := by
  intro j
  rw [top,top,coeff_homogeneousComponent,coeff_homogeneousComponent]
  split
  · exact h _
  exact Related.zero _

theorem eval_larger (x : Fin 2 → K) {z : Finset (Fin 2 →₀ ℕ)} (h : f.support ⊆ z) :
    eval x f = ∑ i ∈ z, f.coeff i * (x 0 ^ i 0 * x 1 ^ i 1) := by
  rw [MvPolynomial.eval_eq']
  simp only [Fin.prod_univ_two]
  apply sum_subset h
  intro i _ m
  rw [notMem_support_iff.mp m,zero_mul]

theorem Coeff.eval_pair (h : Coeff p f g) (q : ∀ i, Related p (x i) (y i)) :
    Related p (eval x f) (eval y g) := by
  rw [eval_larger x (subset_union_left (s₂:=g.support)),eval_larger y
    (subset_union_right (s₁:=f.support))]
  exact Related.sum _ fun i _ => (h i).mul (((q 0).pow _).mul ((q 1).pow _))

theorem vanish_pair (q : ∀ i, Related p (x i) (y i)) :
    Coeff p (vanishAt x) (vanishAt y) := by
  have b (i : Fin 2) : Coeff p (X i) (X i) := Coeff.monomial' p _ (.one p)
  let r := polynomialLink p
  exact r.sub (r.mul (Coeff.constant (q 1)) (b 0)) (r.mul (Coeff.constant (q 0)) (b 1))

theorem Direction.lift (h : Direction f x) (t : Coeff p f g) (d : f.totalDegree = g.totalDegree) :
    ∃ y, Direction g y ∧ Coeff p (vanishAt x) (vanishAt y) := by
  choose y q using fun i => lift_value p (x i)
  obtain ⟨i,n⟩ := h.nonzero
  refine ⟨y,⟨⟨i,(q i).ne n⟩,?_⟩,vanish_pair q⟩
  rw [← d]
  exact ((t.top_pair _).eval_pair q).ne h.outside

end
end EPI.Incidence.Coble.Torsion
