import EPI.QuartetModifications
import EPI.SymbolKernel

/-! All new rows of a straight four-point collision, in the existing normalizedSeries. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading LinearMap
namespace Diagram
variable (v : Diagram)

def rowCount (k : ℕ) :=
  if k < v.l then k+1 else v.fixedDegree (k-v.l) + if k = v.l then v.core.defect else 0

theorem rows (h : General a b c d) (k : ℕ) :
    innerSize (layerAt v.w (sites a b c d)) k = v.rowCount k := by
  have e := codimension v.w (sites a b c d) k
  by_cases hk : k < v.l
  · rw [v.lower_symbol h hk,finrank_bot,add_zero] at e
    rw [rowCount,ite_eq_left hk,e]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
  rw [v.local_symbol h,target_add] at e
  have u := v.part_rank h j
  rw [rowCount,ite_eq_right (show ¬ v.l+j < v.l by omega),Nat.add_sub_cancel_left]
  simp only [show v.l+j = v.l ↔ j = 0 from by omega]
  have r := v.split_degree j
  unfold fixedDegree
  omega

theorem cumulative (h : General a b c d) (k : ℕ) :
    finrank K (previous (layerAt v.w (sites a b c d)) k) + v.cost k = jetLength v.w := by
  have := previous_size v.w (sites a b c d) k
  have := v.full_dimension h k
  omega

def cutoff := v.l + max (max v.p v.q) v.r + 1

theorem complete (h : General a b c d) (k : ℕ) (hk : v.cutoff ≤ k) :
    previous (layerAt v.w (sites a b c d)) k = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have e := v.cumulative h k
  rw [v.cost_stop k hk,add_zero] at e
  rw [target_dimension,e]

theorem total_rows (h : General a b c d) (k : ℕ) (hk : v.cutoff ≤ k) :
    ∑ j ∈ Finset.range k, v.rowCount j = jetLength v.w := by
  simp_rw [← v.rows h]
  rw [inner_sum,v.complete h k hk,finrank_top,target_dimension]

variable {V : Type*} [AddCommGroup V] [Module K V]
    (F : ∀ j, V →ₗ[K] Layer K j)

theorem central (h : General a b c d) (k : ℕ) (x : V) :
    x ∈ ker (normalizedSeries F (layerAt v.w (sites a b c d)) k 0) ↔
      ∀ j < k, form K j (F j x) ∈ v.target a b c d j := by
  rw [normalized_kernel]
  simp_rw [kernel_form,v.local_symbol h]

theorem central_all (h : General a b c d) (k : ℕ) (hk : v.cutoff ≤ k) (x : V) :
    x ∈ ker (normalizedSeries F (layerAt v.w (sites a b c d)) k 0) ↔
      ∀ j, form K j (F j x) ∈ v.target a b c d j := by
  rw [v.central F h]
  refine ⟨fun u j => ?_,fun u j _ => u j⟩
  by_cases e : j < k
  · exact u j e
  rw [← v.local_symbol h,← kernel_form,symbolKernel,mem_ker,comp_apply,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,v.complete h j (by omega)]
  exact Submodule.mem_top

end Diagram

end
end EPI.Quartet
