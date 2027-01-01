import BiranIIFixedTwistLoss
import BiranIIBubbleTrace
import BiranIIFullRows

/-! The allowed spaces are exactly the trace images. Their lower
dimensions count the inner summands with zero trace, including k=0. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K)
  (g : ∀ j, Layer K j ≃ₗ[K] Layer K j) (k : ℕ)

def trace : bubbleSpace n p k →ₗ[K] Layer K k :=
  (g k).toLinearMap.comp (bubbleTrace n p k)

theorem trace_image :
    range (trace n p g k) = movedKernel (layerAt n p) g k := by
  rw [trace,range_comp,movedKernel]
  suffices range (bubbleTrace n p k) = symbolKernel (layerAt n p) k by rw [this]
  ext f
  rw [symbolKernel,mem_ker,comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,previous_sites]
  constructor
  · rintro ⟨x,rfl⟩
    have h : atSites n p k x.val.1 + layerAt n p k x.val.2 = 0 := mem_ker.mp x.property
    refine ⟨-x.val.1,?_⟩
    rw [map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]
    rfl
  · rintro ⟨y,hy⟩
    refine ⟨⟨(-y,f),mem_ker.mpr ?_⟩,rfl⟩
    rw [coprod_apply,map_neg,hy,neg_add_cancel]

theorem trace_kernel : finrank K (ker (trace n p g k)) = planeDim n p k := by
  rw [trace,ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (g k).injective)]
  exact (trace_isom n p k).finrank_eq

theorem lower_count [Fintype ι] :
    (∑ j : Fin k, finrank K (movedKernel (layerAt n p) g j.val)) = planeDim n p k := by
  apply Nat.add_left_cancel (n := finrank K (previous (layerAt n p) k))
  rw [previous_size,← inner_sum,← sum_ceiling,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold movedKernel innerSize codim
  rw [LinearEquiv.finrank_map_eq,Nat.sub_add_cancel (Submodule.finrank_le _),
    finrank_pi,Fintype.card_fin]

end
end BiranII.FixedTwist
