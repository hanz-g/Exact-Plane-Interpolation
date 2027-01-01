import EPI.CobleMarkedClass

/-! Projected prime plane curves, including the exceptional case of the sextic itself. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Image
variable {f : R K}

theorem projection_degree (a : Div) : (projection a).1 = a.1 - 3 * Kdot a := by
  simp [projection,canonical]
  ring

theorem future_of_adjunction (d : 0 < a.1) (k : Kdot a ≤ 0) (g : -2 ≤ norm a + Kdot a)
    (u : ¬Root a) : Future (projection a) := by
  rw [Future,projection_degree,projected_square]
  refine ⟨by omega,?_⟩
  rcases k.eq_or_lt with e|e
  · have y := even_square e
    have l : norm a ≠ -2 := fun h => u ⟨e,h⟩
    rw [e]
    omega
  have y : Kdot a ≤ -1 := by omega
  nlinarith

variable [CharZero K] [IsAlgClosed K]

theorem prime_cases (e : FieldOfDefinition →+* K) (u : Actual (site (point e)) a f)
    (p : Prime f) : a = J ∨ Kdot a ≤ 0 ∧ Future (projection a) := by
  obtain ⟨F,t⟩ := sextic (opens e) (point_solves e)
  have inj := sites_injective e
  have l := sextic_sections e t
  by_cases h : f ∣ affine F
  · obtain ⟨g,x⟩ := h
    obtain ⟨_,o⟩ := residual_simple_affine e t
    have w := chart_factors (t.prime (opens e) (point_solves e)).irreducible t.degree o.ne x
    rw [x] at l
    exact Or.inl (u.sextic inj p l (w.resolve_left p.not_isUnit))
  have m := u.nonpositive inj p l h
  have d : 0 < a.1 := by
    rw [← u.degree]
    exact_mod_cast positive_degree u.nz p.not_isUnit
  exact Or.inr ⟨m,future_of_adjunction d m (u.adjunction p inj) (fun r => unnodal e u r p)⟩

theorem prime_cone (e : FieldOfDefinition →+* K) (u : Actual (site (point e)) a f)
    (p : Prime f) : Cone (projection a) := by
  rcases prime_cases e u p with rfl|h
  · exact Or.inl project_J
  exact Or.inr h.2

end
end EPI.Incidence.Coble
