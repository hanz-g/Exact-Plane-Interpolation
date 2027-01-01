import EPI.AdjointHigh

/-! Homogeneous components of a product as a convolution. The index j
will measure the ordinary Taylor degree in the local estimates. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

theorem degree_add (a b : Fin 2 →₀ ℕ) :
    (a+b).degree = a.degree + b.degree := by
  rw [degree_eq,degree_eq,degree_eq,Finsupp.add_apply,Finsupp.add_apply]
  omega

theorem convolution (f g : R K) (d : ℕ) :
    top d (f*g) = ∑ s ∈ Finset.antidiagonal d, top s.1 f * top s.2 g := by
  classical
  ext1 m
  rw [top,coeff_homogeneousComponent,coeff_mul,coeff_sum]
  simp only [coeff_mul]
  rw [Finset.sum_comm]
  by_cases e : m.degree = d
  · rw [ite_eq_left e]
    refine Finset.sum_congr rfl fun i h => ?_
    have a := Finset.mem_antidiagonal.mp h
    have b : (i.1.degree,i.2.degree) ∈ Finset.antidiagonal d := by
      rw [Finset.mem_antidiagonal,← degree_add,a,e]
    rw [Finset.sum_eq_single_of_mem _ b]
    · simp [top,coeff_homogeneousComponent]
    intro s _ w
    simp only [top,coeff_homogeneousComponent]
    by_cases t : i.1.degree = s.1
    · have y : i.2.degree ≠ s.2 := fun z => w (Prod.ext t.symm z.symm)
      rw [ite_eq_right y,mul_zero]
    rw [ite_eq_right t,zero_mul]
  rw [ite_eq_right e]
  symm
  refine Finset.sum_eq_zero fun i h => Finset.sum_eq_zero fun s b => ?_
  have a := Finset.mem_antidiagonal.mp h
  have c := Finset.mem_antidiagonal.mp b
  simp only [top,coeff_homogeneousComponent]
  by_cases t : i.1.degree = s.1
  · have y : i.2.degree ≠ s.2 := by
      intro z
      exact e (by rw [← a,degree_add,t,z,c])
    rw [ite_eq_right y,mul_zero]
  rw [ite_eq_right t,zero_mul]

end
end EPI.Adjoint
