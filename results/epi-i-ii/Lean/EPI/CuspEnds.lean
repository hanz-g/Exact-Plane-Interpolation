import EPI.CuspAxis

/-! A single endpoint functional on the stripped pullback. All terms of local degree greater than eight drop out before any power series is expanded. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

def discrepancy (x : Point K) (q : H 2 K) :=
  eval ![0,1] q - factor x * eval ![1,0] q

theorem v_start (x : Point K) : eval ![0,1] (V x 0) = x 0 :=
  congrFun ((V_eval x 0 1).trans (endpoints x).1) 0

theorem v_end (x : Point K) : eval ![1,0] (V x 0) = 1 :=
  congrFun ((V_eval x 1 0).trans (endpoints x).2) 0

theorem test_term (x : Point K) (j : Fin 55) (c : K) :
    discrepancy x (stripped x c (col j)) = term (x 0) (x 4) (factor x) (col j) * c := by
  rcases (col_range j).1.eq_or_lt with h|h
  · simp [discrepancy,stripped,term,← h,v_start,v_end,U,Image.W,map_ofNat]
    ring
  have l : 0 < (col j).1+(col j).2-8 := by omega
  simp [discrepancy,stripped,term,axis,ne_of_gt h,zero_pow l.ne']

theorem test_remainder (x : Point K) (f : R K) :
    discrepancy x (remainder x f) =
      ∑ j, term (x 0) (x 4) (factor x) (col j) * coefficients f j := by
  simp only [discrepancy,remainder,map_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => test_term _ _ _

theorem discrepancy_ne (e : FieldOfDefinition →+* K)
    (h : f ∈ sections (site (point e)) neighbour) (n : f ≠ 0) :
    discrepancy (point e) (remainder (point e) f) ≠ 0 := by
  rw [test_remainder]
  intro u
  have j := Matrix.mulVec_injective_of_isUnit
    ((testMatrix _ _).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (nonzero e)))
  exact n (reconstruct_zero h (j ((test_zero h u).trans (Matrix.mulVec_zero _).symm)))

end
end EPI.Incidence.Coble.Cusp
