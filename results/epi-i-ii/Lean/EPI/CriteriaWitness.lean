import EPI.CriteriaCases
import EPI.DirectionsGluing

/-! Unmodified and modified dimensions in the actual polynomial model.
The two maximizing even sets may depend on the degree and on the odd tests. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J] [DecidableEq I]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d p : ℕ)
  (X Y : Finset (Odd q)) (S T : Finset (Even q))

abbrev originalK := best u n q d ∅ ∅
abbrev originalZ := defect u n q d ∅

theorem initial :
    originalK u n q d + jetLength (totalWeight n q) = tri (d+1) + originalZ u n q d := by
  have a := fixed_index (planeC u n (d+1)) q (planeF u (d+1))
  rw [targetSize,target_dimension,← total_length,lower_dimension] at a
  rw [originalK,originalZ,best_eq _ _ _ _ _ _ (by simp),defect_eq]
  exact a

theorem monotone :
    best u n q d X ∅ ≤ originalK u n q d ∧ defect u n q d Y ≤ originalZ u n q d := by
  rw [originalK,originalZ,best_eq _ _ _ _ _ _ (by simp),
    best_eq _ _ _ _ _ _ (by simp),defect_eq,defect_eq]
  exact fixed_bounds (planeC u n (d+1)) q (planeF u (d+1)) X Y

omit [Fintype J] in
theorem witness (h : Disjoint X Y) :
    ∃ S, dimensions u n q (orderAt q X Y S) (d+1) = best u n q d X Y + fee q S := by
  obtain ⟨S,e⟩ := attains (planeC u n (d+1)) q (planeF u (d+1)) X Y h
  refine ⟨S,?_⟩
  rw [dimensions,Endpoint.series,planeSystem_rank,best_eq _ _ _ _ _ _ h]
  exact e

omit [Fintype J] in
theorem choose_maxima :
    ∃ S T, dimensions u n q (minus q X S) (d+1) = best u n q d X ∅ + fee q S ∧
      dimensions u n q (plus q Y T) (d+1) = best u n q d ∅ Y + fee q T := by
  obtain ⟨S,e⟩ := witness u n q d X ∅ (by simp)
  obtain ⟨T,f⟩ := witness u n q d ∅ Y (by simp)
  exact ⟨S,T,e,f⟩

end
end EPI.Quartet.Criteria
