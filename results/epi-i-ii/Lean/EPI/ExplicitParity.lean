import EPI.CapCenter

/-! The exact half-order errors. A parity bit recovers the printed height and the nonnegative slack in the numerical test. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
namespace Explicit

variable (v : Diagram)

def bit (v : Diagram) : ℕ := if v.core.even then 0 else 1

def realBlock (v : Diagram) := hadamard (fun k => v.w k)

theorem exactly (i : Fin 4) :
    2 * realBlock v i + (if i = 0 then (bit v:ℝ) else 0) =
      2 * (tuple ⟨v.l,v.p,v.q,v.r⟩ i:ℝ) + (if i = 0 then 0 else (bit v:ℝ)) := by
  have p : (v.x:ℝ)+v.y+v.z+v.t+bit v = 2*v.l := by
    exact_mod_cast (show v.x+v.y+v.z+v.t+bit v = 2*v.l from v.parity)
  have s : 0 ≤ (bit v:ℝ) := by positivity
  fin_cases i <;> simp [tuple,realBlock,hadamard,Diagram.w,weights]
  · linarith
  · have t : (v.x:ℝ)+v.y = v.l+(v.p:ℝ) := by exact_mod_cast v.ab
    rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) v.p)] :
      0 ≤ (v.x:ℝ)+v.y-v.z-v.t)]
    linarith
  · have t : (v.x:ℝ)+v.z = v.l+(v.q:ℝ) := by exact_mod_cast v.ac
    rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) v.q)] :
      0 ≤ (v.x:ℝ)+v.z-v.y-v.t)]
    linarith
  · have t := v.third
    split at t
    · have j : (v.x:ℝ)+v.t = v.l+(v.r:ℝ) := by exact_mod_cast t
      rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) v.r)] :
        0 ≤ (v.x:ℝ)+v.t-v.y-v.z)]
      linarith
    · have j : (v.y:ℝ)+v.z = v.l+(v.r:ℝ) := by exact_mod_cast t
      rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (α:=ℝ) v.r)] :
        (v.x:ℝ)+v.t-v.y-v.z ≤ 0)]
      linarith

theorem spread_eq :
    realBlock v 1 + realBlock v 2 + realBlock v 3 =
      ((v.p+v.q+v.r:ℕ):ℝ) + 3 * bit v / 2 := by
  have a := exactly v 1
  have b := exactly v 2
  have c := exactly v 3
  simp [tuple] at a b c
  push_cast
  linarith

theorem excess_eq :
    realBlock v 0 - (realBlock v 1 + realBlock v 2 + realBlock v 3) =
      (v.core.h:ℝ) - 2 * bit v := by
  have a := exactly v 0
  rw [spread_eq]
  simp [tuple,Diagram.l] at a
  push_cast
  linarith

end Explicit

end
end EPI.Quartet.Asymptotic
