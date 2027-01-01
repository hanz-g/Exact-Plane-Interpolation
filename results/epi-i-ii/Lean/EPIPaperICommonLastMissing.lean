import EPIPaperICommonEffectiveRadial

/-! Parity rounding and an even determinant prove the two last missing degrees -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! The last missing degree for an integer cap, and a separation by one Pell column -/
namespace ParityCut
def last : Row → ℕ
  | .large => 7000939
  | .all => 140545278582
def upper : Row → ℕ
  | .large => 22138913
  | .all => 444443194702
def margin : Row → ℝ
  | .large => 0.0000002
  | .all => 0.00000000001
def num : Row → ℕ
  | .large => 4443
  | .all => 168717
def den : Row → ℕ
  | .large => 1405
  | .all => 53353

theorem fine : 3.16227766016837933199889354 < r ∧ r < 3.16227766016837933199889355 := by
  constructor <;> nlinarith only [square,root_pos]

theorem lower (j : Row) :
    (upper j:ℝ) - 2 < j.cosine*r*last j ∧ r*last j < upper j := by
  cases j <;> norm_num [last,upper,Row.cosine,Row.rho] <;> constructor <;>
    linarith only [fine.1,fine.2]

variable {j : Row} {d H S : ℕ}

theorem missed (p : (last j)%2 = S%2)
    (l : j.cosine*r*last j ≤ S) (u : (S:ℝ) ≤ r*last j) : False := by
  have h : (S:ℝ) < upper j := u.trans_lt (lower j).2
  have a : (upper j:ℝ) < S+2 := by linarith only [(lower j).1,l]
  have v : upper j%2 = last j%2 := by cases j <;> decide
  have y : S < upper j := by exact_mod_cast h
  have b : upper j < S+2 := by exact_mod_cast a
  omega

theorem step_size {u b x y z t : ℕ} (f : u.Coprime b) (h : x < y)
    (e : u*z+b*x = u*t+b*y) : u ≤ y-x := by
  apply Nat.le_of_dvd (Nat.sub_pos_of_lt h)
  apply f.dvd_of_dvd_mul_left
  have k : b*y - b*x = u*z-u*t := by omega
  rw [Nat.mul_sub,k]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem no_step (a : last j < d) (p : H%2=d%2) (f : r*d-margin j < H)
    (b : (H:ℝ) < j.cosine*r*d+2) : False := by
  have x : (last j:ℝ) < d := by exact_mod_cast a
  have z := mul_lt_mul_of_pos_right fine.1 (show 0 < (d:ℝ) by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) a)
  have w := mul_lt_mul_of_pos_right fine.2 (show 0 < (d:ℝ) by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) a)
  have e : (den j:ℝ)*H+num j*last j < (den j:ℝ)*upper j+num j*d+2 ∧
      (den j:ℝ)*upper j+num j*d < (den j:ℝ)*H+num j*last j+2 := by
    cases j <;> simp only [last,upper,den,num,Row.cosine,Row.rho,margin,Nat.cast_ofNat] at x f b ⊢ <;>
      constructor <;> linarith only [x,z,w,f,b]
  have t : den j*H+num j*last j < den j*upper j+num j*d+2 ∧
      den j*upper j+num j*d < den j*H+num j*last j+2 := by exact_mod_cast e
  have u : den j*H+num j*last j = den j*upper j+num j*d := by
    cases j <;> simp only [last,upper,num,den] at t ⊢ <;> omega
  have y : (den j).Coprime (num j) := by cases j <;> decide +kernel
  have k := step_size y a u
  have v : (last j:ℝ)+den j ≤ d := by exact_mod_cast (show last j+den j ≤ d by omega)
  have m : (den j:ℝ)*H+num j*last j = (den j:ℝ)*upper j+num j*d := by exact_mod_cast u
  cases j <;> simp only [last,upper,den,num,margin,Nat.cast_ofNat] at f v m <;>
    linarith only [m,v,z,f]
end ParityCut
end

section
/-! One rounded parity class avoids both Pell exceptions in every degree after the last gap -/
namespace ParityCut
variable {j : Row} {d S : ℕ}

theorem long_enough (a : last j < d) :
    (d:ℝ) ≤ r*d-margin j ∧ 5+(r*d-margin j)^2 ≤ 10*(d:ℝ)^2 := by
  have x : (last j:ℝ) < d := by exact_mod_cast a
  have h := mul_lt_mul_of_pos_right fine.1 (show 0 < (d:ℝ) by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) a)
  have k := congrArg (fun z : ℝ => z*(d:ℝ)^2) square
  cases j <;> simp only [last,Nat.cast_ofNat,margin] at x ⊢ <;> constructor <;>
    linarith only [h,k,x]

def choose (j : Row) (d : ℕ) := d+2*⌊(r*d-margin j-d)/2⌋₊

theorem band (a : last j < d) :
    j.cosine*r*d ≤ choose j d ∧ choose j d%2 = d%2 ∧
      (choose j d)^2+5 ≤ 10*d^2 := by
  obtain ⟨k,l⟩ := long_enough a
  have u : 0 ≤ (r*d-margin j-d)/2 := div_nonneg (sub_nonneg.mpr k) (by norm_num)
  have f : (choose j d:ℝ) ≤ r*d-margin j := by
    rw [choose,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Nat.floor_le u]
  have x : r*d-margin j < ((choose j d+2:ℕ):ℝ) := by
    simp only [choose,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Nat.lt_floor_add_one ((r*d-margin j-d)/2)]
  have p : choose j d%2 = d%2 := by unfold choose;omega
  refine ⟨?_,p,?_⟩
  · by_contra! g
    exact no_step a (H:=choose j d+2) (by omega) x (by
      rw [Nat.cast_add,Nat.cast_ofNat]
      linarith only [g])
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) f 2
  exact_mod_cast (show (choose j d:ℝ)^2+5 ≤ 10*(d:ℝ)^2 by linarith only [b,l])

def Fits (j : Row) (d S : ℕ) :=
  j.cosine*r*d ≤ S ∧ d%2 = S%2 ∧ S^2 ≤ 10*d^2 ∧ S^2+1 ≠ 10*d^2 ∧ S^2+4 ≠ 10*d^2

theorem always (a : last j < d) : Fits j d (choose j d) := by
  obtain ⟨e,p,m⟩ := band a
  exact ⟨e,p.symm,by omega,by omega,by omega⟩

theorem sharp (j : Row) (S : ℕ) : ¬ Fits j (last j) S := by
  rintro ⟨l,p,b,_⟩
  apply missed p l
  apply le_of_sq_le_sq _ (mul_nonneg root_pos.le (Nat.cast_nonneg _))
  rw [mul_pow,square]
  exact_mod_cast b
end ParityCut
end

end
end EPI.Mixed.Effective
