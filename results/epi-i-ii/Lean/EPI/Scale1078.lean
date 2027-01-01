import EPI.Variance

/-! Part I, the balanced test at k=1078. The lower bound needs no
interpolation hypothesis. For equality it suffices to test the one indicated
total, uniformly over its distributions. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 120000

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

theorem numeric_cost (d s x y : ℕ)
    (v : s^2+10*s+s%10*(10-s%10)+20*x = 10*((d+1)*(d+1+1))+20*y) :
    leastCost s + x = tri (d+1) + y := by
  have := cost_twenty s
  have := tri_double (d+1)
  omega

theorem numeric_pair (d s x y : ℕ)
    (v : s^2+10*s+s%10*(10-s%10)+20*x = 10*((d+1)*(d+1+1))+20*0)
    (w : (s+1)^2+10*(s+1)+(s+1)%10*(10-(s+1)%10)+20*0 = 10*((d+1)*(d+1+1))+20*y) :
    leastCost s + x = tri (d+1) ∧ leastCost (s+1) = tri (d+1)+y :=
  ⟨numeric_cost d s x 0 v,numeric_cost d (s+1) 0 y w⟩

theorem balanced1078 :
    leastCost 22713735 + 1737590 = tri (7182714+1) ∧
    leastCost (22713735+1) = tri (7182714+1) + 533784 := by
  exact numeric_pair 7182714 22713735 1737590 533784 (by decide +kernel) (by decide +kernel)

theorem variance1078 (t : ∑ i, n i = 22713735)
    (e : planeExact n p (7182714+1)) :
    (0 < planeDim n p (7182714+1) ↔ spread n ≤ 34751805) ∧
    (planeDim n p (7182714+1) = 1 ↔ spread n = 34751805) := by
  have g := variance_test (d:=7182714) e
  rw [t] at g
  omega

theorem VeryGeneral.S1078 (a : VeryGeneral p) :
    22713735 ≤ S p 7182714 ∧ S p 7182714 ≤ 22713757 := by
  refine ⟨S_lower (by decide) a ?_,?_⟩
  · exact balanced1078.1 ▸ Nat.lt_add_of_pos_right (by decide : 0 < 1737590)
  have := a.S_upper (d:=7182714) (by decide)
  omega

theorem S1078_iff (a : VeryGeneral p) :
    S p 7182714 = 22713735 ↔
      ∀ n : Fin 10 → ℕ, ∑ i, n i = 22713736 → planeExact n p (7182714+1) := by
  constructor
  · intro h n t
    have z : planeDim n p (7182714+1) = 0 := by
      by_contra! u
      have b := a.le_S (d:=7182714) (by decide) (Nat.pos_of_ne_zero u)
      omega
    exact le_antisymm (z.trans_le (Nat.zero_le _)) (space_lower _ _ _)
  intro e
  refine S_test a (by decide) ?_ ?_ e
  · exact balanced1078.1 ▸ Nat.lt_add_of_pos_right (by decide : 0 < 1737590)
  exact balanced1078.2.symm ▸ Nat.le_add_right _ _

end
end EPI.Ten
