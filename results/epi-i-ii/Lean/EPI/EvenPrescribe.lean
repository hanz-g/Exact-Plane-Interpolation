import EPI.EvenSquares

/-! Both labelings of the three prescribed directions. The triangle
uses the other factor in the third pair. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

theorem prescribe (v : Diagram) (p : K) (hk : k ≠ 0)
    (h : Valid (r+k*x) (r+k*y) (r+k*z)) :
    ∃ a b c d, General a b c d ∧ Directions v p x y z a b c d ∧ Squares p r k a b c d := by
  by_cases e : v.core.star = true
  · refine ⟨_,_,_,_,h.general p r hk,⟨(spoke ..).slope hk h.sumYZ rfl,
      (spoke ..).slope hk h.sumXZ rfl,?_⟩,h.squares p r k⟩
    rw [ite_eq_left e]
    exact (spoke ..).slope hk h.sumXY rfl
  · have u := h.reflect
    refine ⟨_,_,_,_,u.general p r hk,⟨(spoke ..).slope hk u.sumYZ rfl,
      (spoke ..).slope hk u.sumXZ rfl,?_⟩,u.squares p r k⟩
    rw [ite_eq_right e,swap p r k (r+k*x),swap p r k (r+k*y)]
    exact (cross ..).slope hk (sub_ne_zero.mpr u.xy) (neg_neg _)

theorem move_ne (r : K) (hk : k ≠ 0) (e : x ≠ y) : r+k*x ≠ r+k*y := by
  intro h
  exact e (mul_left_cancel₀ hk (add_left_cancel h))

theorem avoid [CharZero K] (hr : r ≠ 0) (x y : K) :
    ∀ᶠ t in cofinite, (r+t^2*x)+(r+t^2*y) ≠ 0 := by
  have g (x : K) : Regular fun t => r+t^2*x :=
    (regular_const r).add (((param K).pow 2).mul (regular_const x))
  exact ((g x).add (g y)).nonzero (by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,← two_mul] using
      mul_ne_zero (two_ne_zero : (2:K) ≠ 0) hr)

theorem admissible [CharZero K] (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (hr : r ≠ 0) : ∀ᶠ t in cofinite, Valid (r+t^2*x) (r+t^2*y) (r+t^2*z) := by
  have h : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [h,avoid hr x y,avoid hr x z,avoid hr y z] with t h u v w
  exact ⟨move_ne _ (pow_ne_zero _ h) a,move_ne _ (pow_ne_zero _ h) b,
    move_ne _ (pow_ne_zero _ h) c,u,v,w⟩

end SplitPencil

end
end EPI.Quartet
