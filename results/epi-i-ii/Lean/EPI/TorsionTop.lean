import EPI.TorsionInfinity

/-! If a transverse linear multiple has a representative one degree lower on the curve, the top term before multiplication was a multiple of the leading equation. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

theorem Direction.leading (h : Direction f w) (x : f.totalDegree = m)
    (p : g.totalDegree ≤ m+n) (q : t.totalDegree ≤ m+n)
    (e : vanishAt w * g - t = f*r) :
    ∃ u : R K, u.IsHomogeneous n ∧ top (m+n) g = top m f * u := by
  have l := linear_degree w
  have hf : f ≠ 0 := by
    intro z
    have := h.outside
    simp [z] at this
  have b : r.totalDegree ≤ n+1 := by
    by_cases y : r = 0
    · simp [y]
    have a : (f*r).totalDegree ≤ m+n+1 := by
      rw [← e,sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
      · omega
      rw [totalDegree_neg]
      omega
    rw [totalDegree_mul_of_isDomain hf y,x] at a
    omega
  have a := congrArg (top (1+(m+n)) (K:=K)) e
  have c : top (1+(m+n)) t = 0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  rw [map_sub,c,sub_zero,top_mul l p,show 1+(m+n)=m+(n+1) by omega,top_mul x.le b,
    show top 1 (vanishAt w) = vanishAt w from homogeneousComponent_eq_self (linear_vanish w)] at a
  have z := congrArg (eval w) a
  rw [map_mul,vanish_self,zero_mul,map_mul] at z
  have v := h.outside
  rw [x] at v
  obtain ⟨u,y,d⟩ := point_factor h.nonzero (homogeneousComponent_isHomogeneous (n+1) r)
    ((mul_eq_zero.mp z.symm).resolve_left v)
  refine ⟨u,y,mul_left_cancel₀ (linear_nonzero h.nonzero) ?_⟩
  rw [a,mul_left_comm,← d]

theorem drop_degree (h : g.totalDegree ≤ m+1) (t : top (m+1) g = 0) :
    g.totalDegree ≤ m := by
  rcases (EPI.Leading.vanish h).mp t with rfl|p
  · simp
  omega

end
end EPI.Incidence.Coble.Torsion
