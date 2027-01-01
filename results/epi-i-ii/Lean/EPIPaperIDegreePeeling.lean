import EPIPaperIBoundedWeightStep

/-! A bounded weighted division step. At weights strictly between
two consecutive multiples of q the central term has higher weight. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open EPIPaperI.ActualInitialWeightIdeals Bridge MvPolynomial
universe u
variable {K A : Type u} [Field K] [CommRing A] [IsDomain A]
variable {σ : A →+* K} {x t g : Bin A} {q w m n d : ℕ}

theorem times_parameter {B : Type*} [CommRing B] {x t g : B}
    (h : g ∈ initialWeightIdeal x t q w) :
    t * g ∈ initialWeightIdeal x t q (w+1) := by
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,l,rfl⟩ := e
    rw [mul_comm, mul_assoc, ←pow_succ]
    exact monomial_mem_initialWeightIdeal _ _ _ _ _ _ (by omega)
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Ideal.add_mem _ a b
  | smul c z _ h =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ h

variable (ι : K →+* A) (hι : ∀ k, σ (ι k) = k)
  (P : Parameter (MvPolynomial.map σ) t)
  (hx : MvPolynomial.map σ x ≠ 0) (dx : x.totalDegree ≤ (MvPolynomial.map σ x).totalDegree)
include hι P hx dx

theorem degree_peel (hq : 0 < q) (dg : g.totalDegree ≤ d)
    (h : g ∈ initialWeightIdeal x t q (w+1))
    (lo : q*(n-1) < w+1) (hi : w+1 ≤ q*n) :
    ∃ a u : Bin A, FitsDegree d (n * x.totalDegree) a ∧
      u.totalDegree ≤ d ∧ g = a*x^n + t*u ∧ u ∈ initialWeightIdeal x t q w := by
  have e : ceil (w+1) q = n := by
    have hn := (ceil_le hq (w+1) n).mpr hi
    have l := mt (ceil_le hq (w+1) (n-1)).mp (not_le.mpr lo)
    omega
  have dv := P.special_dvd hq h
  rw [e] at dv
  obtain ⟨a,u,la,lu,r⟩ := lift_degree σ ι hι P hx dx dg dv
  refine ⟨a,u,la,lu,r,?_⟩
  have hu := Ideal.sub_mem _ h (Ideal.mul_mem_left _ a (mem_pow x t q (w+1) n hi))
  rw [r,add_sub_cancel_left] at hu
  exact P.colon hx hq hu

end
end EPI.Incidence.Coble.TwoWeights
