import EPI.PellRays

/-! Part I, the two numerical formulas in the introduction.
All statements hold simultaneously at one choice of the marking. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

theorem positive_formula {s : ℕ} (hs : 0 < s) (h : χ d m = 0)
    (c : square d m = s) (l : 1 ≤ k) :
    (χ (↑(k*d)) (↑(k*m))).toNat = (k-1)*(s*k-2)/2 := by
  have e := square_multiple h k
  rw [c] at e
  by_cases f : k = 1
  · rw [f] at *
    simp at e ⊢
    omega
  have u : 2 ≤ s*k := le_trans (show 2 ≤ k by omega) (Nat.le_mul_of_pos_left k hs)
  have t : (↑((k-1)*(s*k-2)) : ℤ) = (↑k-1 : ℤ)*(↑s*↑k-2) := by
    rw [Nat.cast_mul,Nat.cast_sub l,Nat.cast_sub u,Nat.cast_mul]
    norm_num
  omega

def rayDim (k : ℕ) := (k-1)*(1079*k-2)/2

namespace VeryGeneral
variable (a : VeryGeneral p)
include a

theorem ray (l : 1 ≤ k) : OnTen K (k*6663) (k*2107) p (rayDim k) := by
  have z : χ (↑(6663:ℕ)) (↑(2107:ℕ)) = 0 := by decide +kernel
  have u := a.pell_all z (by decide) k
  rwa [positive_formula (s:=1079) (by decide) z (by decide +kernel) l] at u

theorem small_ray (l : 1 ≤ k) : OnTen K (k*19) (k*6) p ((k-1)*(k-2)/2) := by
  have z : χ (↑(19:ℕ)) (↑(6:ℕ)) = 0 := by decide +kernel
  have u := a.pell_all z (by decide) k
  rwa [positive_formula (s:=1) (by decide) z (by decide +kernel) l, one_mul] at u

theorem ray_facts : RayFacts p := by
  have h : planeExact (orders 2107) p 6664 :=
    Five.at_cutoff (a.verified Uniform.certified4500 (m:=2107) (by decide) 6663)
  refine ⟨a.inj,first_ray_iff.mpr h,?_,?_,a.ray (k:=2) (by decide),?_⟩
  · intro D
    apply on_ten K a.inj
    rw [← length_eq]
    exact square_all h _
  · exact fun i => a.sections (ray_drop h i)
  have g : 0 ≤ χ (↑(13326:ℕ)) (↑(4214:ℕ)) := by decide +kernel
  have t := onto (n:=orders 4214) (d:=13326) (m:=4214) (p:=p)
    (a.verified Uniform.certified4500 (m:=4214) (by decide) 13326) g le_rfl
  rw [show 13327 = 13326+1 by decide]
  unfold orders at t
  exact t

end VeryGeneral

end
end EPI.Ten
