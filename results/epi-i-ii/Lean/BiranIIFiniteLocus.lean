import BiranIIJointLocus

/-! Taking finitely many nonempty regular tests simultaneously. -/
namespace BiranII
noncomputable section
variable {K A U ι γ : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
  [Fintype ι] [Nonempty U]
  (ev : U → A →ₐ[K] K) (sep : ∀ a, (∀ u, ev u a = 0) → a = 0)

include sep in
theorem finite_locus (G : γ → (ι → U) → Prop)
    (h : ∀ j, principalOn (chartEval ev) (G j)) (I : Finset γ) :
    principalOn (chartEval ev) (fun x => ∀ j ∈ I, G j x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨1,⟨fun _ => u,by rw [map_one];exact one_ne_zero⟩,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨P,hp,hx⟩ := joint_locus ev sep (h i) ih
    refine ⟨P,hp,?_⟩
    intro x e j hj
    rcases Finset.mem_insert.mp hj with rfl|g
    · exact (hx x e).1
    · exact (hx x e).2 j g

end
end BiranII
