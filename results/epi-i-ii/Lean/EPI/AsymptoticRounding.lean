import EPI.AsymptoticTransform

/-! The discrepancy of the Hadamard vector is uniformly bounded in both chambers. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

theorem round_gap {x y l p : ℝ} (e : 0 ≤ 2*l-(x+y)) (a : 2*l-(x+y) ≤ 1)
    (b : x = l+p) (c : 0 ≤ p) : |p - |x-y|/2| ≤ 1 := by
  rw [abs_of_nonneg (by linarith : 0 ≤ x-y),abs_le]
  constructor <;> linarith

theorem round_diagram (v : Diagram) (i : Fin 4) :
    |(tuple ⟨v.l,v.p,v.q,v.r⟩ i : ℝ) - hadamard (fun k => v.w k) i| ≤ 1 := by
  have lo : (v.x:ℝ)+v.y+v.z+v.t ≤ 2*v.l := by
    exact_mod_cast (show v.x+v.y+v.z+v.t ≤ 2*v.l by have := v.ceiling;omega)
  have hi : 2*(v.l:ℝ) ≤ v.x+v.y+v.z+v.t+1 := by
    exact_mod_cast (show 2*v.l ≤ v.x+v.y+v.z+v.t+1 by have := v.ceiling;omega)
  fin_cases i <;> simp [tuple,hadamard,Diagram.w,weights]
  · rw [abs_le]; constructor <;> linarith
  · rw [sub_sub]
    exact round_gap (by linarith) (by linarith) (by exact_mod_cast v.ab) (by positivity)
  · rw [sub_sub]
    exact round_gap (by linarith) (by linarith) (by exact_mod_cast v.ac) (by positivity)
  · rw [sub_sub]
    have t := v.third
    split at t
    · exact round_gap (by linarith) (by linarith) (by exact_mod_cast t) (by positivity)
    rw [abs_sub_comm ((v.x : ℝ)+v.t) _]
    exact round_gap (by linarith) (by linarith) (by exact_mod_cast t) (by positivity)

theorem scaled (x : Fin 4 → ℝ) (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    hadamard (fun j => x j / r) i = hadamard x i / r := by
  fin_cases i <;>
    simp [hadamard,← add_div,← sub_div,abs_div,abs_of_pos hr] <;> ring

end
end EPI.Quartet.Asymptotic
