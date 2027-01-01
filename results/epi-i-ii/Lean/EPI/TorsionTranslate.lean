import EPI.TorsionDirections

/-! Coefficient specialization commutes with translation by every compatible pair of marked points. No constancy of support is needed. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

theorem shift_larger (a : K × K) {z : Finset (Fin 2 →₀ ℕ)} (h : f.support ⊆ z) :
    shift a f = ∑ i ∈ z, C (f.coeff i) *
      (X 0+C (markCoordinate a 0))^i 0 * (X 1+C (markCoordinate a 1))^i 1 := by
  have q : f = ∑ i ∈ z, monomial i (f.coeff i) := by
    refine f.as_sum.trans (sum_subset h ?_)
    intro i _ l
    rw [notMem_support_iff.mp l,map_zero]
  conv_lhs => rw [q,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← index_eta i,index_monomial,map_mul,map_mul,shift_C,map_pow,map_pow,shift_X,shift_X,
    index_eta]

theorem Coeff.translated (h : Coeff p f g) (m : MarkedPair p v w) (j : Ten) :
    Coeff p (shift (v j) f) (shift (w j) g) := by
  rw [shift_larger (v j) (subset_union_left (s₂:=g.support)),
    shift_larger (w j) (subset_union_right (s₁:=f.support))]
  let t := polynomialLink p
  have q (i : Fin 2) : Related p (markCoordinate (v j) i) (markCoordinate (w j) i) := by
    fin_cases i
    · exact (m j).1
    exact (m j).2
  have a (i : Fin 2) : Coeff p (X i) (X i) := Coeff.monomial' p _ (.one p)
  apply t.toLink.sum
  intro i _
  exact t.mul (t.mul (Coeff.constant (h i)) (t.pow (t.add (a 0)
    (Coeff.constant (q 0))) _)) (t.pow (t.add (a 1) (Coeff.constant (q 1))) _)

end
end EPI.Incidence.Coble.Torsion
