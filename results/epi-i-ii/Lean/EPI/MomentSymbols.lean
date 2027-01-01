import EPI.MomentDivisible

/-! Leading symbols of the actual normalized jet kernel. The common pole is the maximum cleared polynomial degree minus the common twist. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

theorem highest (g : Chain a L D) (x : Source K a e L R) (u : x ≠ 0) :
    ∃ j, j < a ∧ column a e L R D j x ≠ 0 ∧
      ∀ i, i < a → (column a e L R D i x).natDegree ≤ (column a e L R D j x).natDegree := by
  classical
  let s := (range a).filter fun i => column a e L R D i x ≠ 0
  have y : s.Nonempty := by
    by_contra v
    apply u
    funext i
    apply Subtype.ext
    by_contra f
    apply v
    refine ⟨i.val,mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩⟩
    rw [column_eq _ i.isLt]
    exact mul_ne_zero (g.nonzero i i.isLt) f
  obtain ⟨j,t,w⟩ := exists_max_image s (fun i => (column a e L R D i x).natDegree) y
  obtain ⟨v,h⟩ := mem_filter.mp t
  refine ⟨j,mem_range.mp v,h,fun i z => ?_⟩
  by_cases p : column a e L R D i x = 0
  · simp [p]
  exact w i (mem_filter.mpr ⟨mem_range.mpr z,p⟩)

def coeffAt (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (q : ℕ → ℕ) :
    Coefficients K (ker (jets a e L R D q)) :=
  fun i p => (lcoeff K (p+(e+L (a-1))).toNat).comp
    ((column a e L R D i).comp (ker (jets a e L R D q)).subtype)

theorem coeffAt_eq (x : ker (jets a e L R D q)) (n i : ℕ) :
    coeffAt a e L R D q i ((n:ℤ)-(e+L (a-1))) x =
      (column a e L R D i x.val).coeff n := by
  unfold coeffAt
  rw [sub_add_cancel,Int.toNat_natCast]
  rfl

theorem Chain.leading (g : Chain a L D) (R : ℕ → ℤ) (e : ℤ) (q : ℕ → ℕ) :
    Leading a R (capacity (a-1) e L (fun i => q i)) (coeffAt a e L R D q) := by
  constructor
  intro x t
  have z : x.val ≠ 0 := fun h => t (Subtype.ext h)
  obtain ⟨j,v,b,w⟩ := highest g x.val z
  let n := (column a e L R D j x.val).natDegree
  refine ⟨(n:ℤ)-(e+L (a-1)),⟨j,v,?_⟩,?_,?_⟩
  · rw [coeffAt_eq]
    exact leadingCoeff_ne_zero.mpr b
  · intro i y h
    rw [coeffAt_eq]
    by_cases c : column a e L R D i x.val = 0
    · simp [c]
    have := column_bound g x.val y c
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k y h
    have c := row_vanish g x y w h
    simp only [coeffAt_eq]
    rw [← row_coefficient,c]
    simp

end
end EPI.Moment.Line
