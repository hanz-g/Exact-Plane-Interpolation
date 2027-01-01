import EPI.DirectionsClipped

/-! The row conditions are exactly divisibilities of homogeneous forms. This
also applies when the forced degree exceeds the row or some orders are zero. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap
namespace Cluster
variable (o : Cluster K)

namespace Orders
variable (w : Orders)

theorem homogeneous (t : ℕ) : (w.divisor o t).IsHomogeneous (w.deg t) := by
  have hu (f : R K) (s : ℕ) : (top 1 f ^ s).IsHomogeneous s := by
    simpa only [one_mul] using (homogeneousComponent_isHomogeneous 1 f).pow s
  rw [divisor,deg,add_assoc]
  exact (hu _ _).mul ((hu _ _).mul (hu _ _))

theorem multiple_iff {i j : ℕ} (a : g.IsHomogeneous i) (b : f.IsHomogeneous j) :
    f ∈ multiple g (forms K (j-i)) ↔ g ∣ f := by
  rw [mem_multiple]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact dvd_mul_right _ _
  rintro ⟨u,rfl⟩
  by_cases e : g*u = 0
  · exact ⟨0,zero_mem _,by rw [e,mul_zero]⟩
  have d := b.totalDegree e
  have ga := a.totalDegree (left_ne_zero_of_mul e)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul e) (right_ne_zero_of_mul e),ga] at d
  have l : u.totalDegree ≤ j-i := by omega
  have p : top i g = g := by rw [top,homogeneousComponent_of_mem a,ite_eq_left rfl]
  have q : top j (g*u) = g*u := by rw [top,homogeneousComponent_of_mem b,ite_eq_left rfl]
  refine ⟨_,homogeneousComponent_mem (j-i) u,?_⟩
  have eq := top_mul ga.le l
  rw [show i+(j-i) = j by omega,q,p] at eq
  exact eq.symm

theorem row_iff {j : ℕ} (b : f.IsHomogeneous j) :
    f ∈ w.rowSpace o j ↔ if j < w.l then f = 0 else w.divisor o (j-w.l) ∣ f := by
  rw [rowSpace]
  split
  · exact Submodule.mem_bot _
  exact multiple_iff (w.homogeneous o _) b

end Orders
end Cluster

end
end EPI.Quartet
