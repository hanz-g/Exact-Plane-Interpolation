import EPI.AdjointDivisors

/-! No nonzero class of the two-equation homogeneous complete intersection
is annihilated by all three linear coordinates. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

theorem top_factor (h : IsRelPrime f g) (e : f.totalDegree ≤ n)
    (a : u ∈ cut K (n+1-f.totalDegree)) (i : Fin 2)
    (p : X i * (f*u + g*v) ∈ pair f g (n+1)) :
    top g.totalDegree g ∣ X i * top (n-f.totalDegree) u := by
  obtain ⟨x,y,b,_,t⟩ := mem_pair.mp p
  rw [show n+1-f.totalDegree = n-f.totalDegree+1 by omega] at a b
  apply high_variable a b
  apply h.symm.dvd_of_dvd_mul_left
  refine ⟨y-X i*v,?_⟩
  linear_combination -t

theorem no_socle (a : f ≠ 0) (b : g ≠ 0) (h : IsRelPrime f g) (e : f.totalDegree ≤ n)
    (p : u ∈ cut K n) (q : u ∈ pair f g (n+1))
    (r : X 0 * u ∈ pair f g (n+1)) (s : X 1 * u ∈ pair f g (n+1)) :
    u ∈ pair f g n := by
  obtain ⟨v,w,l,_,rfl⟩ := mem_pair.mp q
  have x := two_variables (top_factor h e l _ r) (top_factor h e l _ s)
  rw [show n+1-f.totalDegree = n-f.totalDegree+1 by omega] at l
  obtain ⟨z,j⟩ := lower_mod (degree_of_cut l) x
  have y : f*(v-g*z)+g*(w+f*z) = f*v+g*w := by ring
  refine mem_pair.mpr ⟨v-g*z,w+f*z,j,(factor_cut b).mp ?_,y⟩
  rw [← y] at p
  exact (Submodule.add_mem_iff_right _ ((factor_cut a).mpr j)).mp p

end
end EPI.Adjoint
