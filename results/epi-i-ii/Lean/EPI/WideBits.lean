import EPI.Packed
import EPI.BinaryCoefficient

/-! Parallel reduction of consecutive coefficients modulo 1021. A value
above the last slot is immaterial. The cutoffs 20 and 10 use the identities
2²⁰ ≡ 9 and 2¹⁰ ≡ 3. No reduction is trusted to native execution. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
def B : ℕ := 2^32
theorem pos : 0 < B := by decide

def slot (v i : ℕ) := v / B^i % B

variable {i n t : ℕ}

theorem slot_lt (v i : ℕ) : slot v i < B := Nat.mod_lt _ pos

theorem slot_trunc (v : ℕ) (h : i < n) : slot (v % B^n) i = slot v i := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hr,pow_add,pow_succ,slot,slot,mul_assoc,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem slot_shift (v i : ℕ) : slot v i = (v >>> (32*i)) % B := by
  rw [slot,Nat.shiftRight_eq_div_pow,pow_mul];rfl

def spread (n w : ℕ) : ℕ := ((B^n-1)/(B-1)) * w

theorem spread_eq (n w : ℕ) : spread n w = encode B (fun _ : Fin n => w) := by
  suffices h : (B^n-1) = (B-1) * encode B (fun _ : Fin n => 1) by
    unfold spread
    rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < B-1),mul_comm,← encode_mul]
    simp only [mul_one]
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [pow_succ',encode,mul_add,mul_one,mul_left_comm (B-1) B,← ih]
    rw [Nat.mul_sub,mul_one]
    have le := Nat.mul_le_mul_left B (Nat.pow_pos (n := n) pos)
    change B*1 ≤ _ at le
    rw [mul_one] at le
    have := pos
    omega

def part (n t v : ℕ) := v &&& spread n (2^t - 1)

theorem part_encode (v : ℕ) (ht : t ≤ 32) :
    part n t v = encode B (fun j : Fin n => slot v j.val % 2^t) := by
  have hl : 2^t - 1 < B := by
    have h₀ : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
    have h₁ : 2^t ≤ B := Nat.pow_le_pow_right (by decide) ht
    omega
  have h : part n t v < B^n := by
    rw [part,spread_eq]
    exact Nat.and_le_right.trans_lt (encode_lt _ fun _ => hl)
  refine (reconstruct pos _ h).symm.trans ?_
  apply congrArg (encode B)
  funext j
  change slot (part n t v) j.val = _
  rw [slot_shift,part,spread_eq,Nat.shiftRight_and_distrib]
  have low : (encode B (fun _ : Fin n => 2^t - 1) >>> (32*j.val)) % B = 2^t-1 :=
    (slot_shift _ _).symm.trans (PaperOnePacked.extract pos _ (fun _ => hl) j)
  unfold B at low ⊢
  rw [Nat.and_mod_two_pow,low,Nat.and_two_pow_sub_one_eq_mod,slot_shift]
  rfl

theorem slot_top (v i : ℕ) (ht : t ≤ 32) :
    slot (v >>> t) i % 2^(32-t) = slot v i / 2^t := by
  have hb : B = 2^t * 2^(32-t) := by rw [← pow_add,Nat.add_sub_of_le ht];rfl
  have hd : 2^(32-t) ∣ B := hb.symm ▸ dvd_mul_left _ _
  rw [slot_shift,slot_shift,← Nat.shiftRight_add,add_comm t, Nat.shiftRight_add,
    Nat.mod_mod_of_dvd _ hd,hb,Nat.mod_mul_right_div_self,Nat.shiftRight_eq_div_pow]

def cut (n t f v : ℕ) : ℕ := part n t v + f * part n (32-t) (v >>> t)

theorem cut_eq (v f : ℕ) (ht : t ≤ 32) :
    cut n t f v = encode B (fun j : Fin n =>
      slot v j.val % 2^t + f * (slot v j.val / 2^t)) := by
  rw [cut,part_encode v ht,part_encode _ (by omega),← encode_mul,← encode_add]
  simp_rw [slot_top _ _ ht]

def small (t f v : ℕ) := v % 2^t + f * (v / 2^t)

theorem cut_slot (v f : ℕ) (ht : t ≤ 32) (h : i < n)
    (b : ∀ x < B, small t f x < B) :
    slot (cut n t f v) i = small t f (slot v i) := by
  rw [cut_eq v f ht]
  exact PaperOnePacked.extract pos _ (fun j => b _ (slot_lt v j.val)) ⟨i,h⟩

def clamp (n v : ℕ) : ℕ := cut n 10 3 (cut n 20 9 v)

theorem small_bound (x : ℕ) (h : x < B) :
    small 10 3 (small 20 9 x) ≤ 4200 := by
  unfold B at h
  unfold small
  omega

theorem clamp_slot (v : ℕ) (h : i < n) :
    slot (clamp n v) i = small 10 3 (small 20 9 (slot v i)) := by
  rw [clamp,cut_slot _ _ (by decide) h,cut_slot _ _ (by decide) h]
  all_goals unfold small B;intro x hx; omega

theorem clamp_le (v : ℕ) (h : i < n) : slot (clamp n v) i ≤ 4200 :=
  (clamp_slot v h).trans_le (small_bound _ (slot_lt v i))

theorem small_cast (t f : ℕ) (h : ((2^t : ℕ) : F) = f) (v : ℕ) : (small t f v : F) = v := by
  have e := congrArg (fun z : ℕ => (z : F)) (Nat.mod_add_div v (2^t))
  unfold small
  simp only [Nat.cast_add,Nat.cast_mul,h] at e ⊢
  exact e

theorem clamp_cast (v : ℕ) (h : i < n) : (slot (clamp n v) i : F) = slot v i := by
  rw [clamp_slot _ h,small_cast 10 3 (by decide +kernel),small_cast 20 9 (by decide +kernel)]

end
end EPI.Roster.Wide
