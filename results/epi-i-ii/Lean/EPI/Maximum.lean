import EPI.Transfer

/-! Total order at fixed degree in Part I. We take the supremum
over all ten-tuples, prove that it is attained and bound it without any
balancing assumption. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

def totals (p : Fin 10 → K × K) (d : ℕ) : Set ℕ :=
  {s | ∃ n : Fin 10 → ℕ, ∑ i, n i = s ∧ 0 < planeDim n p (d+1)}

def S (p : Fin 10 → K × K) (d : ℕ) := sSup (totals p d)

theorem zero_total (p : Fin 10 → K × K) (d : ℕ) : 0 ∈ totals p d := by
  refine ⟨orders 0,by simp [orders],?_⟩
  refine lt_of_lt_of_le ?_ (space_lower (orders 0) p (d+1))
  rw [length_eq,tri_step,show tri 0 = 0 by rfl]
  omega

namespace VeryGeneral
variable (a : VeryGeneral p)
include a

theorem total_bound (hd : 0 < d) : BddAbove (totals p d) := by
  refine ⟨721*d,?_⟩
  rintro s ⟨n,rfl,h⟩
  have := a.total_lt hd h
  omega

theorem attained (hd : 0 < d) : S p d ∈ totals p d :=
  Nat.sSup_mem ⟨0,zero_total p d⟩ (a.total_bound hd)

theorem le_S (hd : 0 < d) (h : 0 < planeDim n p (d+1)) : ∑ i, n i ≤ S p d :=
  le_csSup (a.total_bound hd) ⟨n,rfl,h⟩

theorem S_upper (hd : 0 < d) : 228*S p d < 721*d := by
  obtain ⟨n,g,f⟩ := a.attained hd
  rw [← g]
  exact a.total_lt hd f

theorem S6663 : 21069 ≤ S p 6663 ∧ S p 6663 ≤ 21070 := by
  have h : 0 < planeDim (lowerAt (orders 2107) 0 2106) p 6664 :=
    (a.ray_facts.drop 0).1.symm ▸ (by decide : 0 < 2107)
  rw [show (6664:ℕ)=6663+1 by decide] at h
  have l := a.le_S (d:=6663) (by decide) h
  have z := sum_change (orders 2107) 0 2106
  rw [show ∑ i, orders 2107 i = 10*2107 by simp [orders],
      show orders 2107 0 = 2107 by rfl] at z
  have u := a.S_upper (d:=6663) (by decide)
  omega

end VeryGeneral

end
end EPI.Ten
