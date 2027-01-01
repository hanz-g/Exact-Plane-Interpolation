import EPI.Balance

/-! It suffices to exclude one total, without assumptions about
higher totals. Apply this to the two neighboring balanced costs. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

theorem total_down {s : ℕ} (h : s+1 ∈ totals p d) : s ∈ totals p d := by
  obtain ⟨n,e,f⟩ := h
  have g : ∃ i, n i ≠ 0 := by
    by_contra! t
    simp [t] at e
  obtain ⟨i,hg⟩ := g
  refine ⟨lowerAt n i (n i-1),?_,lt_of_lt_of_le f
    (planeDim_anti _ p (lower_le i (n i-1) (by omega)))⟩
  have := sum_change n i (n i-1)
  omega

theorem total_mono {s t : ℕ} (l : s ≤ t) (h : t ∈ totals p d) : s ∈ totals p d := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih (total_down h)

theorem no_total {s : ℕ} (h : tri (d+1) ≤ leastCost s)
    (e : ∀ n : Fin 10 → ℕ, ∑ i, n i = s → planeExact n p (d+1)) :
    s ∉ totals p d := by
  rintro ⟨n,rfl,g⟩
  exact g.ne' ((e n rfl).trans (Nat.sub_eq_zero_of_le (h.trans (costs n).1)))

theorem S_test (a : VeryGeneral p) (hd : 0 < d) {s : ℕ}
    (h : leastCost s < tri (d+1)) (u : tri (d+1) ≤ leastCost (s+1))
    (e : ∀ n : Fin 10 → ℕ, ∑ i, n i = s+1 → planeExact n p (d+1)) : S p d = s := by
  refine le_antisymm ?_ (S_lower hd a h)
  by_contra! g
  exact no_total u e (total_mono g (a.attained hd))

theorem cost_twenty (s : ℕ) :
    20*leastCost s = s^2 + 10*s + s%10*(10-s%10) := by
  let b := s/10
  let j := s%10
  have e : s = 10*b+j := by unfold b j;omega
  have e' : 10-j+j = 10 := by unfold j;omega
  change 20*(10*tri b+j*(b+1)) = s^2+10*s+j*(10-j)
  rw [e]
  nlinarith [tri_double b,congrArg (fun z => j*z) e']

theorem cost_increases (s : ℕ) : leastCost (s+1) = leastCost s + (s/10+1) := by
  by_cases l : s%10 = 9
  · rw [leastCost,leastCost,l,show (s+1)/10=s/10+1 by omega,
        show (s+1)%10=0 by omega,tri_step]
    omega
  rw [leastCost,leastCost,show (s+1)/10=s/10 by omega,show (s+1)%10=s%10+1 by omega]
  ring

theorem cost_mono : StrictMono leastCost :=
  strictMono_nat_of_lt_succ (fun s => by rw [cost_increases];omega)

end
end EPI.Ten
