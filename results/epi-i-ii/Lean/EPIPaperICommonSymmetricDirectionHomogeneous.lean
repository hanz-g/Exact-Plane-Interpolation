import EPIPaperICommonSymmetricDirectionLinearFactor

/-! No binomial expansions are needed for the jet estimates under a full frame change -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}


theorem costs.binary (a : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (x : A) {r : A} (hr : r ∈ J^d) (y z : A)
    {v : Fin (m+1) → A} (w : v ∈ flag J u₀ m) :
    costs J u₀ 0 (form C (C x + X*C r) (C y + X*C z) v) := by
  intro i
  rw [form,finsetSum_coeff]
  apply Ideal.sum_mem
  intro j _
  let p := C (v j)
  have t : costs J u₀ j.val p := costs.start (w j)
  have q := ((t.keep_many s x hr (m-j.val)).spend_all a y z) i
  rw [← mul_assoc,mul_comm _ p] at q
  exact q

theorem coeff_of_form (v : Fin (m+1) → A) (i : Fin (m+1)) :
    (form C 1 X v).coeff i.val = v i := by
  simp only [form,one_pow,mul_one,C_mul_X_pow_eq_monomial]
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact coeff_monomial_same _ _
  intro j _ p
  exact coeff_monomial_of_ne _ (fun t => p (Fin.ext t.symm))

theorem flag_of_costs {v : Fin (m+1) → A} (a : costs J u₀ 0 (form C 1 X v)) :
    v ∈ flag J u₀ m := by
  intro i
  simpa only [coeff_of_form,Nat.add_zero] using a i.val

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
