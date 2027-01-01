import EPI.AdjointCut

/-! The two-generated homogeneous ideal in affine strict degree notation.
At cutoff deg f + deg g − 1 its quotient already has constant dimension. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

def pair (f g : R K) (k : ℕ) := multiples f k ⊔ multiples g k

instance pair_finite (f g : R K) (k : ℕ) : Module.Finite K (pair f g k) := by
  unfold pair; infer_instance

theorem pair_le (a : f ≠ 0) (b : g ≠ 0) (k : ℕ) : pair f g k ≤ cut K k :=
  sup_le (fun _ h => ((mem_multiples a).mp h).1)
    (fun _ h => ((mem_multiples b).mp h).1)

theorem mem_pair :
    u ∈ pair f g n ↔ ∃ x y, x ∈ cut K (n-f.totalDegree) ∧
      y ∈ cut K (n-g.totalDegree) ∧ f*x + g*y = u := by
  rw [pair,Submodule.mem_sup]
  simp only [multiples,mem_multiple]
  constructor
  · rintro ⟨_,⟨x,a,rfl⟩,_,⟨y,b,rfl⟩,rfl⟩
    exact ⟨x,y,a,b,rfl⟩
  · rintro ⟨x,y,a,b,rfl⟩
    exact ⟨_,⟨x,a,rfl⟩,_,⟨y,b,rfl⟩,rfl⟩

theorem both (a : f ≠ 0) (b : g ≠ 0) (e : IsRelPrime f g) (k : ℕ) :
    multiples f k ⊓ multiples g k = multiples (f*g) k := by
  ext x
  rw [Submodule.mem_inf,mem_multiples a,mem_multiples b,mem_multiples (mul_ne_zero a b)]
  exact ⟨fun h => ⟨h.1.1,e.mul_dvd h.1.2 h.2.2⟩,
    fun h => ⟨⟨h.1,dvd_of_mul_right_dvd h.2⟩,⟨h.1,dvd_of_mul_left_dvd h.2⟩⟩⟩

theorem count_pair (a : f ≠ 0) (b : g ≠ 0) (e : IsRelPrime f g) (k : ℕ) :
    finrank K (pair f g k) + tri (k-(f.totalDegree+g.totalDegree)) =
      tri (k-f.totalDegree) + tri (k-g.totalDegree) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (multiples f k) (multiples g k)
  rw [both a b e,multi_size a,multi_size b,multi_size (mul_ne_zero a b),
    totalDegree_mul_of_isDomain a b] at h
  exact h

end
end EPI.Adjoint
