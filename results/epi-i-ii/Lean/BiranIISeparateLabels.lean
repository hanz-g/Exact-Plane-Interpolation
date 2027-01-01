import BiranIIRegularArc

/-! Retain distinct labels by principal nonvanishing along the same arc. -/
namespace BiranII
open MvPolynomial
noncomputable section
variable {K A U ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
  (ev : U → A →ₐ[K] K) (σ : ι → A →ₐ[K] PowerSeries K)

theorem distinguish_labels (h : Function.Injective σ) :
    ∃ P : CoordRing K A ι, chartArc K σ P ≠ 0 ∧
      ∀ x : ι → U, chartEval ev x P ≠ 0 → Function.Injective x := by
  classical
  let T := Finset.univ.filter (fun z : ι × ι => z.1 ≠ z.2)
  have d (z : ι × ι) : ∃ a : A, z ∈ T → σ z.1 a ≠ σ z.2 a := by
    by_cases hz : z ∈ T
    · by_contra! hh
      exact (Finset.mem_filter.mp hz).2 (h (AlgHom.ext fun a => (hh a).2))
    · exact ⟨0,fun e => False.elim (hz e)⟩
  choose a ha using d
  let P : CoordRing K A ι := ∏ z ∈ T, (X (z.1,a z) - X (z.2,a z))
  refine ⟨P,?_,?_⟩
  · simp only [P,map_prod,map_sub,chart_arc_x,Finset.prod_ne_zero_iff,sub_ne_zero]
    exact ha
  · intro x hx i j e
    by_contra ne
    simp only [P,map_prod,map_sub,chart_eval_x,Finset.prod_ne_zero_iff,sub_ne_zero] at hx
    exact hx (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
      (congrArg (fun p => ev p (a (i,j))) e)

end
end BiranII
