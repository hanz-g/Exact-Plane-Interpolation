import V04PointJetTriangularIndex
import Mathlib.Algebra.Module.Pi

namespace PlanarI.V04.PointJet.Triangular
open scoped BigOperators
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

/-- Polynomial represented by its actual monomial coefficients of degree < n. -/
def polynomialOfVector (n : ℕ) : (Index n → F) →ₗ[F] MvPolynomial (Fin 2) F :=
  ∑ r : Index n, (monomial (exponent r)).comp (LinearMap.proj r)

theorem polynomialOfVector_apply (n : ℕ) (v : Index n → F) :
    polynomialOfVector n v = ∑ r : Index n, monomial (exponent r) (v r) := by
  simp only [polynomialOfVector,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

theorem coefficient_polynomialOfVector (n : ℕ) (v : Index n → F) (r : Index n) :
    (polynomialOfVector n v).coeff (exponent r) = v r := by
  classical
  rw [polynomialOfVector_apply,coeff_sum,Finset.sum_eq_single r]
  · simp
  · intro q _ hqr
    rw [coeff_monomial,ite_eq_right (fun h => hqr (exponent_injective h))]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

theorem polynomialOfVector_injective (n : ℕ) :
    Function.Injective (@polynomialOfVector F _ n) := by
  intro u v h
  funext r
  exact (coefficient_polynomialOfVector n u r).symm.trans
    ((congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (exponent r)) h).trans
      (coefficient_polynomialOfVector n v r))

/-- The genuine finite Taylor coefficient map uses the verified shift of variables. -/
def jetsAt (a : Fin 2 → F) (n : ℕ) : MvPolynomial (Fin 2) F →ₗ[F] (Index n → F) :=
  LinearMap.pi fun r => (lcoeff F (exponent r)).comp (translate a).toAlgHom.toLinearMap

theorem jetsAt_apply (a : Fin 2 → F) (n : ℕ) (p : MvPolynomial (Fin 2) F) (r : Index n) :
    jetsAt a n p r = (translate a p).coeff (exponent r) := rfl

theorem jetsAt_surjective (a : Fin 2 → F) (n : ℕ) : Function.Surjective (jetsAt a n) := by
  intro v
  refine ⟨(translate a).symm (polynomialOfVector n v),?_⟩
  funext r
  rw [jetsAt_apply,(translate a).apply_symm_apply,coefficient_polynomialOfVector]

theorem mem_ker_jetsAt_iff (a : Fin 2 → F) (n : ℕ) (p : MvPolynomial (Fin 2) F) :
    p ∈ LinearMap.ker (jetsAt a n) ↔ p ∈ pointIdeal a ^ n := by
  rw [LinearMap.mem_ker,mem_pointIdeal_pow_iff]
  constructor
  · intro h d hd
    obtain ⟨r,rfl⟩ := every_low_exponent d hd
    exact congrFun h r
  · intro h
    funext r
    exact h _ (exponent_degree_lt r)

end

end PlanarI.V04.PointJet.Triangular
