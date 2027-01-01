import BiranIISlicePoint
import BiranIIChartOpen

/-! Reduction of simultaneous countable avoidance on any product to
    countable avoidance on the original affine chart. -/
namespace BiranII
noncomputable section
variable {K A U ι δ : Type*} [Field K] [CommRing A] [Algebra K A]
  (ev : U → A →ₐ[K] K)

def avoids (δ : Type*) : Prop :=
  ∀ a : δ → A, (∀ i, a i ≠ 0) → ∃ u, ∀ i, ev u (a i) ≠ 0

theorem synchronize (h : avoids ev δ) (P : δ → CoordRing K A ι)
    (x : δ → ι → U) (hx : ∀ d, chartEval ev (x d) (P d) ≠ 0)
    (s : Finset ι) :
    ∃ y : δ → ι → U, (∀ d, chartEval ev (y d) (P d) ≠ 0) ∧
      ∀ i ∈ s, ∀ d e, y d i = y e i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ a => False.elim (Finset.notMem_empty _ a)⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz⟩ := h (fun d => slicePoint ev (y d) i (P d))
      (fun d => slice_nonzero ev _ _ (hy d) _)
    refine ⟨fun d => Function.update (y d) i z,?_,?_⟩
    · intro d
      rw [← slice_point_value]
      exact hz d
    · intro j hj d e
      by_cases eq : j = i
      · simp [eq]
      simp only [Function.update_of_ne eq]
      exact he j ((Finset.mem_insert.mp hj).resolve_left eq) d e

theorem common_principal [Fintype ι] [Nonempty δ]
    (h : avoids ev δ) (G : δ → (ι → U) → Prop)
    (g : ∀ d, principalOn (chartEval ev) (G d)) :
    ∃ y, ∀ d, G d y := by
  choose P x hx using g
  choose w hw using x
  obtain ⟨y,hy,he⟩ := synchronize ev h P w hw Finset.univ
  obtain ⟨d⟩ := ‹Nonempty δ›
  refine ⟨y d,fun e => ?_⟩
  rw [show y d = y e from funext fun i => he i (Finset.mem_univ _) d e]
  exact hx e _ (hy e)

end
end BiranII
