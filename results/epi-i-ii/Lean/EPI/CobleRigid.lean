import EPI.CobleGenerators

/-! The irreducible marked sextic in the affine chart. Every negative integral class has a unique section up to scale. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPIShared.ActualAtSitesMatrix Image

theorem degree_zero_bound (v : Ten → K × K) (d : a.1 = 0) : h0 v a ≤ 1 := by
  rw [h0_eq d.ge,sections,system_dimension,d]
  have h := rank_add_planeDim (ordersOf a) v 1
  rw [show BiranII.tri 1 = 1 from rfl] at h
  change BiranII.planeDim (ordersOf a) v 1 ≤ 1
  omega

@[simp] theorem h0_zero (v : Ten → K × K) : h0 v 0 = 1 :=
  le_antisymm (degree_zero_bound v rfl) (h0_positive.mpr (Effective.zero v))

variable [IsAlgClosed K]

theorem Integral.rigid (t : Integral v a) (i : Function.Injective v)
    (n : norm a < 0) : h0 v a = 1 := by
  refine le_antisymm ?_ (h0_positive.mpr t.1)
  rcases t.1.1.eq_or_lt with h|h
  · exact degree_zero_bound v h.symm
  have w : a ≠ plane := by
    intro e
    simp [e,norm_formula,plane] at n
  obtain ⟨f,u,p⟩ := t.affine h w
  have l := u.restrict_le i p a
  rw [sub_self,h0_zero,← norm,Int.toNat_of_nonpos (by omega : norm a + 1 ≤ 0)] at l
  exact l

theorem Primitive.adjacent_one (t : Primitive a) (p : ProjectionBound v)
    (i : Function.Injective v) : h0 v (a+canonical) = 1 :=
  (t.prime_pair p i).2.rigid i (by rw [t.toNull.shifted_square];decide)

variable [CharZero K]

theorem affine_sextic (e : FieldOfDefinition →+* K) {F : H 3 K} (r : Equation (point e) F) :
    Actual (site (point e)) J (affine F) ∧ Prime (affine F) := by
  obtain ⟨x,t⟩ := residual_simple_affine e r
  have h : Irreducible (affine F) := by
    refine ⟨fun b => (by decide : (1:ℕ) ≠ 0) (t.unique (unit_order _ b)),?_⟩
    exact fun _ _ w => chart_factors (r.prime (opens e) (point_solves e)).irreducible r.degree t.ne w
  obtain ⟨a,g⟩ := actual_exists (site (point e)) t.ne
  have s : affine F * 1 ∈ sections (site (point e)) J := by
    rw [mul_one];exact sextic_sections e r
  exact ⟨(g.sextic (sites_injective e) h.prime s isUnit_one) ▸ g,h.prime⟩

theorem marked_equation (e : FieldOfDefinition →+* K) :
    ∃ j, Actual (site (point e)) J j ∧ Prime j := by
  obtain ⟨F,t⟩ := sextic (opens e) (point_solves e)
  exact ⟨_,affine_sextic e t⟩

end
end EPI.Incidence.Coble
