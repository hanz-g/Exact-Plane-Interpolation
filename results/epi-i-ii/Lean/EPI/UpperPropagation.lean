import EPI.UpperIntervals
import EPI.LowerOpen

/-! All integral degrees split into the lower range, the open strip
and the positive Euler characteristic range. The last range propagates
from a single upper test. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPIShared.ActualAtSitesMatrix BiranII EPI.Sextic EPI.Roster.Direct EPI.TenSmall
variable {d m M : ℕ}

theorem nonsquare (d m : ℕ) (hm : 0 < m) : d^2 ≠ 10*m^2 := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    intro e
    obtain ⟨x,rfl|rfl⟩ := Nat.even_or_odd' m <;>
      obtain ⟨y,rfl|rfl⟩ := Nat.even_or_odd' d
    · apply ih x (by omega) y (by omega)
      nlinarith
    all_goals ring_nf at e;omega

theorem above_positive (g : 10*(m+1)^2 < (d+3)^2) : 0 ≤ χ d m := by
  have t : 10*((m:ℤ)+1)^2 < ((d:ℤ)+3)^2 := by exact_mod_cast g
  have a := χ_twice d m
  have e : (0:ℤ) ≤ m := by omega
  have f : (0:ℤ) ≤ d := by omega
  by_cases h : 3*(d:ℤ) ≤ 10*m+3
  · nlinarith
  have b : (3:ℤ)*(m+1) ≤ (d:ℤ)+2 := by omega
  have k := mul_le_mul (show (10:ℤ)*m ≤ 3*d by omega) b (by omega) (by omega)
  nlinarith

theorem first_exists (m : ℕ) : ∃ e, First e m ∧ e ≤ 4*(m+1) := by
  have t : 10*(m+1)^2 < (4*(m+1)+3)^2 := by
    nlinarith [Nat.zero_le m,Nat.zero_le (m^2)]
  have h : ∃ e : ℕ, 10*(m+1)^2 < (e+3)^2 := ⟨_,t⟩
  have k := Nat.find_spec h
  refine ⟨Nat.find h,⟨?_,k⟩,Nat.find_min' h t⟩
  have z : 0 < Nat.find h := by
    by_contra! b
    rw [show Nat.find h = 0 by omega] at k
    nlinarith [Nat.zero_le m,Nat.zero_le (m^2)]
  have l := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
  rw [show Nat.find h-1+3 = Nat.find h+2 by omega] at l
  exact le_of_not_gt l

variable {K : Type*} [Field K] {p : Fin 10 → K × K}

theorem all_above (b : At m) (a : Five.Below.Window M p) (hm : m < M)
    (g : 10*(m+1)^2 < (d+3)^2) : OnTen K d m p (χ d m).toNat := by
  obtain ⟨e,he,l⟩ := first_exists m
  have h : e ≤ d := by
    by_contra! t
    exact g.not_ge ((Nat.pow_le_pow_left (show d+3 ≤ e+2 by omega) 2).trans he.1)
  have c : OnTen K e m p (χ e m).toNat := by
    apply on_ten K a.inj
    exact (a.minimum (orders m) e (fun _ => hm.le) (by omega)).trans
      (le_antisymm (b e he) (ten_lower e m))
  exact Five.propagate a.inj c (Or.inr ⟨h,above_positive he.2⟩)

end
end EPI.Roster.Upper
