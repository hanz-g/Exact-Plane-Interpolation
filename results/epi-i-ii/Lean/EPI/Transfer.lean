import EPI.RayFormula

/-! Transfer between any two distinct sites. A transfer of t units
adds precisely t squared conditions. The cone certifies their independence. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

def transfer (v t : ℕ) (i j : Fin 10) :=
  lowerAt (lowerAt (orders v) i (v+t)) j (v-t)

variable {v t : ℕ} {i j : Fin 10}

theorem transfer_bound (v t : ℕ) (i j : Fin 10) :
    transfer v t i j ≤ orders (v+t) := by
  intro x
  simp only [orders, transfer, lowerAt]
  split_ifs <;> omega

theorem transfer_length (h : t ≤ v) (e : i ≠ j) :
    jetLength (transfer v t i j) = 10*tri v + t^2 := by
  have f := length_drop (orders v) i (v+t)
  have g := length_drop (lowerAt (orders v) i (v+t)) j (v-t)
  rw [show lowerAt (orders v) i (v+t) j = v by simp [lowerAt,e.symm,orders]] at g
  rw [length_eq,show orders v i = v by rfl] at f
  have z : tri (v+t)+tri (v-t) = 2*tri v + t^2 := by
    have a := tri_double (v+t)
    have b := tri_double (v-t)
    have c := tri_double v
    have u := show v - t + t = v by omega
    nlinarith [congrArg (fun n : ℕ => n^2) u]
  unfold transfer
  omega

theorem sum_change (n : Fin 10 → ℕ) (i : Fin 10) (t : ℕ) :
    (∑ j, lowerAt n i t j) + n i = ∑ j, n j + t := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ n (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, lowerAt n i t j =
      ∑ j ∈ Finset.univ.erase i, n j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [lowerAt,(Finset.mem_erase.mp hj).1]
  rw [e]
  simp [lowerAt,add_comm,add_left_comm]

theorem transfer_total (h : t ≤ v) (e : i ≠ j) :
    ∑ x, transfer v t i j x = 10*v := by
  have f := sum_change (orders v) i (v+t)
  have g := sum_change (lowerAt (orders v) i (v+t)) j (v-t)
  rw [show lowerAt (orders v) i (v+t) j = v by simp [lowerAt,e.symm,orders]] at g
  rw [show ∑ x, orders v x = 10*v by simp [orders],show orders v i = v by rfl] at f
  unfold transfer
  omega

namespace VeryGeneral
variable (a : VeryGeneral p)
include a

theorem move (h : t ≤ v) (e : i ≠ j) (g : 721*(v+t)+38 ≤ 228*d) :
    Sections (transfer v t i j) p d ((χ d v).toNat-t^2) := by
  have b := a.upper_mixed g (transfer_bound v t i j)
  rwa [χ_pospart,Nat.sub_sub,← transfer_length h e]

theorem ray_transfer (e : i ≠ j) (g : 721*t+38 ≤ 17*k) :
    Sections (transfer (k*2107) t i j) p (k*6663) (rayDim k-t^2) := by
  have z : χ (↑(6663:ℕ)) (↑(2107:ℕ)) = 0 := by decide +kernel
  have b := a.move (v:=k*2107) (t:=t) (d:=k*6663) (by omega) e (by omega)
  rwa [positive_formula (s:=1079) (by decide) z (by decide +kernel) (by omega : 1 ≤ k)] at b

theorem one_unit (e : i ≠ j) :
    Sections (transfer 2271346 1 i j) p 7182714 626361659 := by
  have b := a.ray_transfer (k:=1078) (t:=1) e (by decide)
  rw [show 1078*2107=2271346 by decide,show 1078*6663=7182714 by decide,
      show rayDim 1078-1^2=626361659 by decide +kernel] at b
  exact b

end VeryGeneral

end
end EPI.Ten
