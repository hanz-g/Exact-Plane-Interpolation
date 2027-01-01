import EPI.CriteriaSelect

/-! Convert the two losses in (7.6), the change of target length and
the spare capacities in (9.1) to sums on the two relevant subtypes. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K I J : Type*} [Field K] (q : I → Cluster K)

variable [DecidableEq I] (X Y : Finset (Odd q)) (S T : Finset (Even q))

def pay (i : Even q) := if i ∈ S then 0 else (q i.val).v.core.b
def addRows (i : Odd q) := if i ∈ Y then (q i.val).v.core.h-3 else 0
def leftOver (i : Odd q) := if i ∈ X ∨ i ∈ Y then 0 else (q i.val).v.core.b-1

variable [Fintype I]

theorem compl_sum {D : Type*} [Fintype D] [DecidableEq D] (R : Finset D) (f : D → ℕ) :
    ∑ i ∈ Finset.univ \ R, f i = ∑ i, if i ∈ R then 0 else f i := by
  rw [← Finset.univ_inter (Finset.univ \ R),← Finset.sum_ite_mem]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,ite_not]

theorem pay_total : fee q S = ∑ i, pay q S i := compl_sum _ _

theorem added_total : inserted q Y = ∑ i, addRows q Y i := by
  have a : inserted q Y = ∑ i ∈ Y, ((q i.val).v.core.h-3) :=
    Finset.sum_attach Y (fun i => (q i.val).v.core.h-3)
  rw [a]
  simp only [addRows,Finset.sum_ite_mem,Finset.univ_inter]

theorem left_total : spare (capacity q) X Y = ∑ i, leftOver q X Y i := by
  rw [spare,compl_sum]
  simp only [leftOver,Finset.mem_union,capacity]

end
end EPI.Quartet.Criteria
