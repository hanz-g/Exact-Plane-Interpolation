import BiranIISlicePoint

/-! Finite products of chart point sets are irreducible for the
    principal-open tests used here. No freeness of all generators. -/
namespace BiranII
noncomputable section
variable {K A U ι : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
  (ev : U → A →ₐ[K] K) (sep : ∀ a, (∀ u, ev u a = 0) → a = 0)

include sep
theorem agree_on (P Q : CoordRing K A ι) (x y : ι → U)
    (hx : chartEval ev x P ≠ 0) (hy : chartEval ev y Q ≠ 0) (s : Finset ι) :
    ∃ x y : ι → U, chartEval ev x P ≠ 0 ∧ chartEval ev y Q ≠ 0 ∧ ∀ i ∈ s, x i = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,y,hx,hy,fun i h => False.elim (Finset.notMem_empty i h)⟩
  | @insert i s _hs ih =>
    obtain ⟨a,b,ha,hb,e⟩ := ih
    obtain ⟨u,g,h⟩ := paired_slice ev sep P Q a b ha hb i
    refine ⟨_,_,g,h,?_⟩
    intro j hj
    by_cases r : j = i
    · simp [r]
    rw [Function.update_of_ne r,Function.update_of_ne r]
    exact e j ((Finset.mem_insert.mp hj).resolve_left r)

variable [Fintype ι]

theorem joint_locus {G H : (ι → U) → Prop}
    (h : principalOn (chartEval ev) G) (g : principalOn (chartEval ev) H) :
    principalOn (chartEval ev) (fun x => G x ∧ H x) := by
  obtain ⟨P,⟨x,hx⟩,hp⟩ := h
  obtain ⟨Q,⟨y,hy⟩,hq⟩ := g
  obtain ⟨a,b,ha,hb,e⟩ := agree_on ev sep P Q x y hx hy Finset.univ
  have eq : a = b := funext fun i => e i (Finset.mem_univ _)
  subst b
  refine ⟨P*Q,⟨a,by rw [map_mul];exact mul_ne_zero ha hb⟩,?_⟩
  intro z hz
  rw [map_mul] at hz
  exact ⟨hp _ (left_ne_zero_of_mul hz),hq _ (right_ne_zero_of_mul hz)⟩

end
end BiranII
