import BiranIIArcs

/-! Regularity in a single label, and a common value of that label
    preserving nonvanishing at two possibly different configurations. -/
namespace BiranII
open MvPolynomial
noncomputable section
variable {K A U ι : Type*} [Field K] [CommRing A] [Algebra K A] [DecidableEq ι]
  (ev : U → A →ₐ[K] K)

def slicePoint (x : ι → U) (i : ι) : CoordRing K A ι →ₐ[K] A :=
  aeval (fun z : ι × A => if z.1 = i then z.2 else algebraMap K A (ev (x z.1) z.2))

theorem slice_point_value (P : CoordRing K A ι) (x : ι → U) (i : ι) (u : U) :
    ev u (slicePoint ev x i P) = chartEval ev (Function.update x i u) P := by
  unfold slicePoint
  rw [comp_aeval_apply]
  have e : (fun z : ι × A => ev u (if z.1 = i then z.2 else
      algebraMap K A (ev (x z.1) z.2))) =
      (fun z : ι × A => ev (Function.update x i u z.1) z.2) := by
    funext z
    by_cases h : z.1 = i
    · simp [h]
    · simp [h]
  rw [e]
  rfl

theorem slice_nonzero (P : CoordRing K A ι) (x : ι → U)
    (h : chartEval ev x P ≠ 0) (i : ι) : slicePoint ev x i P ≠ 0 := by
  intro e
  have g := slice_point_value ev P x i (x i)
  rw [e,map_zero,Function.update_eq_self] at g
  exact h g.symm

theorem paired_slice [IsDomain A] (sep : ∀ a, (∀ u, ev u a = 0) → a = 0)
    (P Q : CoordRing K A ι) (x y : ι → U)
    (hx : chartEval ev x P ≠ 0) (hy : chartEval ev y Q ≠ 0) (i : ι) :
    ∃ u, chartEval ev (Function.update x i u) P ≠ 0 ∧
      chartEval ev (Function.update y i u) Q ≠ 0 := by
  have g := mul_ne_zero (slice_nonzero ev P x hx i) (slice_nonzero ev Q y hy i)
  by_contra h
  apply g
  apply sep
  intro u
  rw [map_mul,slice_point_value,slice_point_value]
  by_cases e : chartEval ev (Function.update x i u) P = 0
  · exact mul_eq_zero.mpr (.inl e)
  · exact mul_eq_zero.mpr (.inr (by
      by_contra b
      exact h ⟨u,e,b⟩))

end
end BiranII
