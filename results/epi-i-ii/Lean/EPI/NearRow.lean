import EPI.NearRaising

/-! The image of the first row of the actual ideal. Lift every allowed
homogeneous binary polynomial by the inverse translation. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

theorem near_degree : (w.divisor o 0).totalDegree = near w := by
  rw [divisor_degree,Orders.deg,near]
  simp

theorem lift_row (b : f.IsHomogeneous w.l) (e : w.divisor o 0 ∣ f) :
    (shift p).symm f ∈ node o p w := by
  rw [node_iff,withOrders]
  constructor
  · rw [← ordinary,AlgEquiv.apply_symm_apply]
    intro j
    rw [top,homogeneousComponent_of_mem b]
    split
    · next t =>
      rw [t,Nat.sub_self,pow_zero]
      exact one_dvd _
    exact dvd_zero _
  intro j _ _
  rw [AlgEquiv.apply_symm_apply,top,homogeneousComponent_of_mem b]
  split
  · next t => rw [t,Nat.sub_self];exact e
  exact dvd_zero _

def first : (node o p w).restrictScalars K →ₗ[K] R K :=
  ((top w.l).comp (shift p).toLinearMap).domRestrict _

theorem apply_first (u : (node o p w).restrictScalars K) :
    first o p w u = top w.l (shift p u.val) := rfl

theorem row_bounded (h : near w ≤ w.l) :
    range (first o p w) = multiple (w.divisor o 0) (forms K (w.l-near w)) := by
  ext f
  have t := w.homogeneous o 0
  rw [show w.deg 0 = near w by simp [Orders.deg,near]] at t
  constructor
  · rintro ⟨u,rfl⟩
    rw [apply_first]
    exact (Orders.multiple_iff t (homogeneousComponent_isHomogeneous ..)).mpr
      (first_row o p w u.property)
  intro e
  obtain ⟨g,d,rfl⟩ := (mem_multiple ..).mp e
  have l := t.mul (show g.IsHomogeneous (w.l-near w) from d)
  rw [Nat.add_sub_of_le h] at l
  exact ⟨⟨_,lift_row o p w l (dvd_mul_right ..)⟩, by
    change top w.l (shift p ((shift p).symm _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact homogeneousComponent_eq_self l⟩

theorem forced (h : w.l < near w) : node o p w = node o p w.up := by
  apply le_antisymm _ (up_le ..)
  intro f e
  rw [up_iff]
  refine ⟨e,?_⟩
  by_contra y
  have x := degree_dvd y (first_row o p w e)
  rw [near_degree,(homogeneousComponent_isHomogeneous ..).totalDegree y] at x
  exact h.not_ge x

end
end EPI.Adjoint.Near
