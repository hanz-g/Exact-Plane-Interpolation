import EPI.LeadingProduct

/-! Product rule for the term immediately below the leading bound.
Neither factor has to attain the bound. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

theorem penultimate (a : f.totalDegree ≤ m+1) (b : g.totalDegree ≤ n+1) :
    top (m+n+1) (f*g) = top (m+1) f * top n g + top m f * top (n+1) g := by
  ext1 i
  by_cases hi : i.degree = m+n+1
  · rw [top,coeff_homogeneousComponent,ite_eq_left hi,
      show ∀ f g : R K, (f+g).coeff i = f.coeff i + g.coeff i from fun _ _ => rfl,coeff_mul,coeff_mul,
      coeff_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have h : e.1.degree + e.2.degree = m+n+1 := by
      rw [degree_eq,degree_eq,← hi,← Finset.mem_antidiagonal.mp he,degree_eq,
        Finsupp.add_apply,Finsupp.add_apply]
      omega
    simp only [top,coeff_homogeneousComponent]
    by_cases hx : m+1 < e.1.degree
    · rw [coeff_eq_zero_of_totalDegree_lt (show f.totalDegree < e.1.degree from by omega)]
      simp
    by_cases hy : n+1 < e.2.degree
    · rw [coeff_eq_zero_of_totalDegree_lt (show g.totalDegree < e.2.degree from by omega)]
      simp
    split_ifs <;> first | omega | ring
  · have z : IsHomogeneous (top (m+1) f * top n g + top m f * top (n+1) g) (m+n+1) := by
      apply IsHomogeneous.add
      · rw [show m+n+1=m+1+n by omega]
        exact (homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _)
      · rw [show m+n+1=m+(n+1) by omega]
        exact (homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _)
    exact (coeff_homogeneousComponent _ _ _).trans (by
      rw [ite_eq_right hi]
      symm
      have e := congrArg (fun F : R K => F.coeff i) (homogeneousComponent_eq_self z)
      rw [coeff_homogeneousComponent,ite_eq_right hi] at e
      exact e.symm)

end
end EPI.Leading
