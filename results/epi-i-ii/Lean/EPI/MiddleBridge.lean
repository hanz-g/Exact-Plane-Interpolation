import EPI.MiddleUnified

/-! Translate the natural-number histogram computation back to the signed capacities and verify that no subtraction truncates any valid entry. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line

variable {r : Row} {i : ℕ}

theorem sample_eq (r : Row) {v w : ℤ} (u : 0 < r.den) (g : 0 < v) (y : 0 < w) (i : ℕ) :
    (sample r.den.toNat v.toNat w.toNat r.n i:ℤ) =
      (v+2*w*i-sign r i)/(2*r.den) := by
  let δ : ℕ := if 2*i < r.n then 1 else 0
  have l : δ ≤ v.toNat+2*w.toNat*i := by unfold δ; split_ifs <;> omega
  have e : (δ:ℤ) = sign r i := by
    unfold δ sign Row.j
    split_ifs <;> omega
  unfold sample
  rw [Int.natCast_ediv,Int.natCast_sub l,e]
  push_cast
  rw [Int.toNat_of_nonneg u.le,Int.toNat_of_nonneg g.le,Int.toNat_of_nonneg y.le]

theorem B_eq (u : Ready r) (w : i < r.a) :
    (B r i:ℤ) = right r (r.n-i)+offset r := by
  rw [B,sample_eq r u.den u.start u.slopes.1,right_rev w]
  rw [← Int.add_mul_ediv_left _ _ (show 2*r.den ≠ 0 by have := u.den; omega)]
  congr 1
  unfold startB Row.j
  ring

theorem F_eq (u : Ready r) (i : ℕ) :
    (F r i:ℤ) = cut r i+r.n := by
  rw [F,sample_eq r u.den u.initial u.slopes.2.2.1,cut]
  rw [← Int.add_mul_ediv_left _ _ (show 2*r.den ≠ 0 by have := u.den; omega)]
  congr 1
  unfold startF Row.j
  ring

theorem quota_eq (w : i < r.a) :
    ((r.b-r.q*(r.a-i)/r.p:ℕ):ℤ) = r.quota (r.n-i) := by
  rw [Row.quota,show r.n-i+1=r.a-i by unfold Row.n; omega]
  omega

theorem Y_eq (u : Ready r) (w : i < r.a) :
    (Y r i:ℤ) =
      level r.a r.deg (total (poles r)) r.lengths (r.a-1-i)+offset r := by
  have t := positive u.small u.packed i w
  have b : 67*r.d+3*r.n+i+F r i ≤ B r i + (r.b-r.q*(r.a-i)/r.p) + 212*r.m+1 := by
    unfold Y at t
    omega
  rw [Y,Int.natCast_sub b]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [B_eq u w,F_eq u,quota_eq w,level,r.quota_eq,capacity,
    show r.a-1-(r.a-1-i)=i by omega,total_eq u,Row.deg,e]
  change _ = r.quota (r.n-i)- _ - _ -1 +_
  ring

theorem joint (u : Ready r) :
    Interlaces r.a (right r) (level r.a r.deg (total (poles r)) r.lengths) :=
  interlace u.small u.packed (t:=offset r) (fun _ => B_eq u) (fun _ => Y_eq u)

end One

end
end EPI.Tail.Middle
