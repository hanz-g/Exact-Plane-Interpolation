import EPI.ValuedArcCritical

/-! A smoothing criterion by one secant. If a nodal equation with a persistent singular section is perturbed by a nonzero multiple of a unit, no singular point can specialize there. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}

theorem perturb_zero (l : eval W (g + c • s) = 0) :
    eval W g = -(c * eval W s) := by
  rw [smul_eq_C_mul,map_add,map_mul,eval_C] at l
  exact eq_neg_of_add_eq_zero_left l

theorem perturb_critical (l : Critical W (g + c • s)) (i : Fin n) :
    eval W (pderiv i g) = -(c * eval W (pderiv i s)) := by
  apply perturb_zero
  have h := l i
  simp only [smul_eq_C_mul,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add] at h ⊢
  exact h

theorem Nondeg.smooth (d : Nondeg u f) (l : Normalizes π) (t : Linked π f g)
    (p : Linked π r s) (x : At π u U) (y : At π u W)
    (a : Singular U g) (m : eval u r ≠ 0) (k : c ≠ 0) :
    ¬ Singular W (g + c • s) := by
  intro z
  have e := perturb_zero z.1
  have q := (p.val y).ne m
  have b : U ≠ W := fun w => (neg_ne_zero.mpr (mul_ne_zero k q))
    (e.symm.trans (w ▸ a.1))
  obtain ⟨v,h,j⟩ := secant l x y b
  have h₀ : Related π 0 (-(c/h)) := by
    have o := j.difference t
    rw [diff_zero (a.2.specialize t x),LinearMap.zero_apply,a.1,sub_zero,e] at o
    have w := o.mul ((p.val y).inv m)
    rw [zero_mul,neg_div,neg_mul,div_mul_eq_mul_div,mul_assoc,mul_inv_cancel₀ q,mul_one] at w
    exact w
  apply j.nonzero
  apply d
  intro i
  have w := j.difference (t.partialAt i)
  rw [a.2 i,sub_zero,perturb_critical z.2,neg_div,mul_div_right_comm,← neg_mul] at w
  exact w.unique (by simpa only [zero_mul] using h₀.mul ((p.partialAt i).val y))

end
end EPI.Incidence.Coble.ValuedArc
