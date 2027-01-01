import EPI.WidePower
import EPI.FivePacked

/-! All matching coefficients and all consecutive jets of one contact
line. The same data represent the signed and shifted rows. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Roster.Five EPI.Sextic
variable {n H i j k : ℕ}

def neg (x : ℕ) := 1021 - x % 1021

theorem neg_cast (x : ℕ) : (neg x : F) = -(x : F) := by
  have h : x % 1021 ≤ 1021 := (Nat.mod_lt _ (by decide : 0 < 1021)).le
  rw [neg,Nat.cast_sub h,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

def linear (x y : ℕ) := x % 1021 + B * (y % 1021)

theorem linear_rep (x y : ℕ) : Represents n (linear x y) (C (x : F) + C (y : F) * X) := by
  have hx : x%1021 ≤ 4200 := (Nat.mod_lt _ (by decide : 0 < 1021)).le.trans (by decide)
  have hy : y%1021 ≤ 4200 := (Nat.mod_lt _ (by decide : 0 < 1021)).le.trans (by decide)
  have ex : x%1021 < B := hx.trans_lt (by decide)
  have e₀ : slot (linear x y) 0 = x%1021 := by
    rw [slot,pow_zero,Nat.div_one,linear,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ex]
  have e₁ (i : ℕ) : slot (linear x y) (i+1) = slot (y%1021) i := by
    rw [slot,linear,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt ex,zero_add];rfl
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · cases i with
    | zero => exact e₀.trans_le hx
    | succ i =>
      rw [e₁]
      exact (const (n := i+1) y).bound i (Nat.lt_succ_self _)
  cases i with
  | zero => rw [e₀,ZMod.natCast_mod];simp
  | succ i =>
    rw [e₁, (const (n := i+1) y).correct i (Nat.lt_succ_self _),coeff_add,coeff_C (n := i+1),
      ite_eq_right (by omega),zero_add,mul_comm (C _) X,coeff_X_mul]

def series (n H i c : ℕ) :=
  clamp n (power n (linear 1 (neg c)) i * power n (linear 1 c) (H-i))

theorem series_rep (hn : n ≤ 227) (c : ℕ) :
    Represents n (series n H i c) ((signed H i).comp (C (c : F) * X)) := by
  have t := ((linear_rep 1 (neg c)).power hn i).mul
    ((linear_rep 1 c).power hn (H-i)) hn
  simp only [signed,mul_comp,pow_comp,sub_comp,add_comp,one_comp,X_comp]
  simp only [Nat.cast_one,map_one,neg_cast,map_neg,neg_mul,← sub_eq_add_neg] at t
  exact t

def matchWord (n H : ℕ) (u : ℤ) (w i j : ℕ) (a : Fin 2) :=
  let v := i+2*j
  let t := series n H i (multiplier a false)
  let t' := series n H i (multiplier a true)
  clamp n (clamp n (limb u w a false v 0 % 1021 * t) +
    clamp n (neg (limb u w a true v 0) % 1021 * t'))

theorem match_rep (hn : n ≤ 227) (u : ℤ) (w : ℕ) (a : Fin 2) :
    Represents n (matchWord n H u w i j a)
      (C (fac u w a false (i+2*j) 0) *
        (signed H i).comp (C (multiplier a false : F)*X) +
       C (-fac u w a true (i+2*j) 0) *
        (signed H i).comp (C (multiplier a true : F)*X)) := by
  have t := ((const (limb u w a false (i+2*j) 0)).mul
    (series_rep (H := H) (i := i) hn (multiplier a false)) hn).add
      ((const (neg (limb u w a true (i+2*j) 0))).mul
        (series_rep (H := H) (i := i) hn (multiplier a true)) hn)
  rw [neg_cast,limb_cast,limb_cast] at t
  exact t

theorem match_cast (hn : n ≤ 227) (u : ℤ) (w : ℕ) (a : Fin 2) (hk : k < n) :
    (slot (matchWord n H u w i j a) k : F) = testEntry H u w i j (.matchAt a k) := by
  rw [(match_rep hn u w a).correct k hk,coeff_add,coeff_C_mul,coeff_C_mul,
    comp_C_mul_X_coeff,comp_C_mul_X_coeff,testEntry]
  unfold fac
  ring

def jetWord (n i j r : ℕ) (a : Fin 2) (s : Bool) :=
  clamp n ((EPI.Hasse.binom j r % 1021) *
    power n (linear (neg (anchor a s)) 1) (i+2*(j-r)))

theorem jet_rep (hn : n ≤ 227) (r : ℕ) (a : Fin 2) (s : Bool) :
    Represents n (jetWord n i j r a s)
      (C (j.choose r : F) * (X + C (-(anchor a s : F)))^(i+2*(j-r))) := by
  have h := (const (EPI.Hasse.binom j r)).mul
    ((linear_rep (neg (anchor a s)) 1).power hn (i+2*(j-r))) hn
  rw [neg_cast,Nat.cast_one,map_one,one_mul,add_comm (C _) X] at h
  rw [jetWord,EPI.Hasse.binom_eq]
  rwa [EPI.Hasse.binom_eq] at h

theorem jet_cast (hn : n ≤ 227) (r : ℕ) (a : Fin 2) (s : Bool) (hk : k < n) :
    (slot (jetWord n i j r a s) k : F) = jet (anchor a s) i j r k := by
  rw [(jet_rep hn r a s).correct k hk,coeff_C_mul,coeff_X_add_C_pow,jet]
  ring

end
end EPI.Roster.Wide
