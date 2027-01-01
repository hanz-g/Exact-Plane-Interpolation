import BiranIIRecoverFinite
import BiranIIInterpolation

/-! The coker of the map to the complete fat scheme, rather than
    a prior choice of a numerical dimension for the inner layer. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] (n : ι → ℕ) (q : ι → K × K) (k : ℕ)

abbrev bubbleCokernel := Targets K n ⧸ range (atSites n q (k+1))

theorem bubble_onto_iff :
    Subsingleton (bubbleCokernel n q k) ↔ Function.Surjective (atSites n q (k+1)) := by
  constructor
  · intro h x
    have e : (Submodule.Quotient.mk x : bubbleCokernel n q k) = 0 := h.elim _ _
    exact Submodule.Quotient.mk_eq_zero _ |>.mp e
  intro h
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  have hx : (Submodule.Quotient.mk x : bubbleCokernel n q k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h x)
  have hy : (Submodule.Quotient.mk y : bubbleCokernel n q k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h y)
  exact hx.trans hy.symm

theorem bubble_coker_iff [Fintype ι] (hc : critical (jetLength n) k) :
    Subsingleton (bubbleCokernel n q k) ↔ planeExact n q (k+1) := by
  rw [bubble_onto_iff]
  refine ⟨fun h => ?_, space_onto n q (k+1) hc.2.le⟩
  have e := (atSites n q (k+1)).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h,finrank_top,target_dimension,lower_dimension] at e
  unfold planeExact planeDim
  omega

end
end BiranII
