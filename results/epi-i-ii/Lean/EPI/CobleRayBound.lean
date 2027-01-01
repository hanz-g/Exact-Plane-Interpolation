import EPI.CobleIndivisible

/-! An effective class with primitive null projection has canonical intersection at least minus one. This holds even in the presence of contracted sextic components. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

theorem k_add (a b : Div) : Kdot (a+b) = Kdot a + Kdot b := pair_add a b canonical

theorem ProjectionBound.contracted (p : ProjectionBound v) (s : Effective v a)
    (e : projection a = 0) : a = 0 ∨ 2 ≤ Kdot a := by
  obtain ⟨n,rfl⟩ := (p s).kernel.mp e
  by_cases l : n = 0
  · exact Or.inl (by rw [l,zero_smul])
  right
  rw [Kdot,← natCast_zsmul J n,pair_scale,marked_J,pair_scale,canonical_square]
  omega

theorem Effective.zero_k (h : Effective v a) (e : projection a = 0) : 0 ≤ Kdot a := by
  have u := h.1
  have t := projection_degree a
  rw [e] at t
  change (0:ℤ) = _ at t
  omega

theorem adjunction_null (t : norm (projection a) = 0) (h : -2 ≤ norm a + Kdot a) :
    -1 ≤ Kdot a ∧ Kdot a ≤ 2 := by
  rw [projected_square] at t
  constructor <;> by_contra! g <;> nlinarith

theorem ProjectionBound.ray_k [IsAlgClosed K] (p : ProjectionBound v)
    (j : Function.Injective v) (s : Effective v a) (u : Primitive (projection a)) :
    -1 ≤ Kdot a := by
  let P (x : Div) := Effective v x ∧ (Primitive (projection x) → -1 ≤ Kdot x)
  suffices P a from this.2 u
  refine s.induction (P:=P) ⟨Effective.zero _,fun w => (projection_nonzero w rfl).elim⟩
    (fun _ k => ⟨k.effective,fun w => (adjunction_null w.square (k.adjunction j)).1⟩) ?_
  intro x y h l
  refine ⟨h.1.add l.1,fun w => ?_⟩
  rw [project_add] at w
  rw [k_add]
  rcases w.sum (p h.1).cone (p l.1).cone rfl with q|q
  · rw [q,zero_add] at w
    exact le_add_of_nonneg_of_le (h.1.zero_k q) (l.2 w)
  rw [q,add_zero] at w
  exact le_add_of_le_of_nonneg (h.2 w) (l.1.zero_k q)

theorem ProjectionBound.integral [IsAlgClosed K] (p : ProjectionBound v)
    (j : Function.Injective v) (s : Effective v a) (u : Primitive (projection a))
    (k : Kdot a ≤ 0) : Integral v a := by
  refine ⟨s,projection_nonzero u,?_⟩
  intro b c g h e
  rw [e,project_add] at u
  rw [e,k_add] at k
  rcases u.sum (p g).cone (p h).cone rfl with q|q
  · rw [q,zero_add] at u
    have := p.ray_k j h u
    exact Or.inl ((p.contracted g q).resolve_right (by omega))
  rw [q,add_zero] at u
  have := p.ray_k j g u
  exact Or.inr ((p.contracted h q).resolve_right (by omega))

end
end EPI.Incidence.Coble
