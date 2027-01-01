import EPI.CriteriaVectors

/-! Assemble the two length bounds and the combined deficiency bound of
(10.4). The two even fees and the spare capacities remain visible. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I]
  (n : J → ℕ) (q : I → Cluster K)
  (X Y : Finset (Odd q)) (S T : Finset (Even q))

variable (g : Heights q) (h : Disjoint X Y)
include g h

theorem lengths :
    jetLength (totalWeight n q) ≤ jetLength (vector n (minus q X S)) + fee q S ∧
    jetLength (totalWeight n q) ≤ jetLength (vector n (plus q Y T)) + fee q T + inserted q Y := by
  rw [total_length,new_length,new_length,partition q g (fun i => jetLength (q i).v.w),
    partition q g (fun i => charges (minus q X S i)),partition q g (fun i => charges (plus q Y T i))]
  obtain ⟨a,b⟩ := odd_lengths q X Y S T h
  have c := even_lengths q X ∅ S
  have d := even_lengths q ∅ Y T
  unfold minus plus at *
  omega

theorem combined :
    4*normSq (totalWeight n q) ≤
      normSq (vector n (minus q X S) + vector n (plus q Y T)) := by
  rw [old_energy,joint_energy,partition q g (fun i => original (q i).v),
    partition q g (fun i => energy (combine (minus q X S i) (plus q Y T i)))]
  have c := even_norm q X Y S T
  have d := odd_norm q X Y S T h
  omega

theorem budget :
    4*jetLength (totalWeight n q) ≤
      normSq (vector n (minus q X S)) + normSq (vector n (plus q Y T)) +
      4*(fee q S + fee q T + inserted q Y + spare (capacity q) X Y) +
      2*(2*(∑ i, near (q i).orders) + total n + 4*Fintype.card (Odd q)) := by
  rw [total_length,new_energy,new_energy,partition q g (fun i => jetLength (q i).v.w),
    partition q g (fun i => energy (minus q X S i)),partition q g (fun i => energy (plus q Y T i)),
    partition q g (fun i => near (q i).orders)]
  have a := even_both q X Y S T
  have b := odd_both q X Y S T h
  have c := length_identity n
  omega

end
end EPI.Quartet.Criteria
