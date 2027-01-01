import EPI.CobleLift

/-! Irreducibility on the affine chart and the actual orders of unit multiples. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image
variable {F : H 3 K} {x : Point K}

theorem positive_degree (t : f ≠ 0) (u : ¬IsUnit f) : 0 < f.totalDegree := by
  by_contra! h
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have v : f.coeff 0 ≠ 0 := fun z => t (e.trans (by rw [z,map_zero]))
  exact u (e.symm ▸ (isUnit_iff_ne_zero.mpr v).map C)

theorem chart_factors (u : Irreducible F) (h : F.IsHomogeneous n)
    (t : affine F ≠ 0) (e : affine F = f*g) : IsUnit f ∨ IsUnit g := by
  rw [e] at t
  have d := affine_degree h
  rw [e,totalDegree_mul_of_isDomain (left_ne_zero_of_mul t) (right_ne_zero_of_mul t)] at d
  obtain ⟨P,p,x⟩ := lift_form (le_refl f.totalDegree)
  obtain ⟨Q,q,y⟩ := lift_form (show g.totalDegree ≤ n-f.totalDegree by omega)
  have a : (P*Q).IsHomogeneous n := by
    have b := p.mul q
    rwa [Nat.add_sub_of_le (by omega : f.totalDegree ≤ n)] at b
  have l := affine_unique h a (by rw [map_mul,x,y,e])
  rcases u.isUnit_or_isUnit l with b|b
  · exact Or.inl (by rw [← x];exact b.map affine)
  exact Or.inr (by rw [← y];exact b.map affine)

theorem unit_order (p : K × K) (h : IsUnit f) : ExactOrder p f 0 := by
  refine ⟨by simp,?_⟩
  rw [mem_one]
  exact (h.map (eval (markCoordinate p))).ne_zero

theorem unit_degree (h : IsUnit f) : f.totalDegree = 0 := by
  obtain ⟨g,t⟩ := h.exists_right_inv
  have b : f*g ≠ 0 := t.symm ▸ one_ne_zero
  have l := totalDegree_mul_of_isDomain h.ne_zero (right_ne_zero_of_mul b)
  rw [t,totalDegree_one] at l
  omega

end
end EPI.Incidence.Coble
