import EPI.EvenProjection

/-! The two modified kernels in (7.5), including the empty subsets,
computed from the same family of augmented equations. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [DecidableEq I] (A B : Finset (Odd q))

theorem column_strong :
    range (forgetColumn C q F A ∅) =
      (strengthened (restriction C q F) A).map (ker (T C q F 0)).subtype := by
  ext x
  constructor
  · rintro ⟨⟨⟨x,z⟩,h⟩,rfl⟩
    obtain ⟨a,b⟩ := (aug_iff C q F A ∅ x z).mp h
    have hz : z = 0 := by
      funext i
      exact False.elim (Finset.notMem_empty _ i.property)
    rw [hz,map_zero,neg_zero] at b
    exact ⟨⟨x,b⟩,(stronger C q F A _).mpr a,rfl⟩
  · rintro ⟨⟨x,h⟩,a,rfl⟩
    refine ⟨⟨(x,0),(aug_iff C q F A ∅ _ _).mpr
      ⟨(stronger C q F A _).mp a,?_⟩⟩,rfl⟩
    rw [map_zero,neg_zero]
    exact h

theorem strong_dimension :
    k (singlesMore C q F A ∅) q (jetsMore q F ∅) = kX C q F A := by
  rw [← augmented_dim,column_strong,Submodule.finrank_map_subtype_eq]

theorem relaxed_dimension :
    k (singlesMore C q F ∅ B) q (jetsMore q F B) =
      finrank K (ker (relaxed (T C q F 0) (insertion q U) B)) := by
  have e : range (forgetColumn C q F ∅ B) =
      ker (relaxed (T C q F 0) (insertion q U) B) := by
    ext x
    rw [column_range]
    exact and_iff_right fun i => False.elim (Finset.notMem_empty _ i.property)
  rw [← augmented_dim,e]

omit [DecidableEq I] in
theorem empty_strong : kX C q F ∅ = k C q F := by
  have h : strengthened (restriction C q F) ∅ = ⊤ := by
    rw [strengthened,iInf_of_empty]
  rw [kX,h,finrank_top]

end Cluster

end
end EPI.Quartet
