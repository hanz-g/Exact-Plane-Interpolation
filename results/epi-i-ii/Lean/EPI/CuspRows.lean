import EPI.CuspColumns

/-! Recover the plane form from its 55 coefficients. Every retained Taylor row is a coefficient after translation at one of the nine ordinary sites. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

def coefficients (f : R K) (j : Fin 55) := f.coeff (exponent j)

theorem expand (h : f ∈ sections (site x) neighbour) :
    f = ∑ j, monomial (exponent j) (coefficients f j) := by
  have m : f = ∑ i ∈ univ.image exponent, monomial i (f.coeff i) := by
    refine f.as_sum.trans (sum_subset (support_in h) ?_)
    intro i _ u
    rw [notMem_support_iff.mp u,map_zero]
  rw [sum_image exponent_inj.injOn] at m
  exact m

theorem reconstruct_zero (h : f ∈ sections (site x) neighbour)
    (m : coefficients f = 0) : f = 0 := by
  have u := expand h
  rw [m] at u
  simpa using u

theorem translated (h : f ∈ sections (site x) neighbour) (r : RawRow) :
    (shift (site x r.1) f).coeff (EPI.PolynomialJet.index r.2.1 r.2.2) =
      ∑ j, hasse (site x) r (col j) * coefficients f j := by
  conv_lhs => rw [expand h]
  simp only [map_sum,coeff_sum,exponent,index_monomial,translated_coeff]
  exact sum_congr rfl fun i _ => mul_comm _ _

set_option maxRecDepth 20000
theorem valid_label : ∀ i : Fin 55, (label i).2.1 + (label i).2.2 <
    ordersOf neighbour (label i).1 := by decide +kernel

theorem row_zero (h : f ∈ sections (site x) neighbour) (i : Fin 55) :
    ∑ j, hasse (site x) (label i) (col j) * coefficients f j = 0 := by
  rw [← translated h]
  exact (marked_iff _ _ _).mp ((mem_sections.mp h).2 _) _ _ (valid_label i)

theorem test_zero (h : f ∈ sections (site x) neighbour)
    (l : ∑ j, term (x 0) (x 4) (factor x) (col j) * coefficients f j = 0) :
    (testMatrix (site x) x).mulVec (coefficients f) = 0 := by
  funext i
  simp only [testMatrix,Matrix.mulVec_apply_eq_sum,block,Matrix.of_apply,Pi.zero_apply]
  split
  · exact l
  exact row_zero h _

end
end EPI.Incidence.Coble.Cusp
