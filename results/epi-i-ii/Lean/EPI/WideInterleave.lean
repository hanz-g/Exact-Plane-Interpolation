import EPI.WideSelector

/-! Interleave a short vector of 10-bit multipliers into widely spaced
positions. A geometric sum places a copy of the vector at each offset.
Masking retains exactly one consecutive field of ten bits per copy. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {w r l i : ℕ}

def ones (b n : ℕ) := ((1 <<< (b*n))-1)/((1 <<< b)-1)

theorem ones_eq (n : ℕ) (hw : 0 < w) :
    ones w n = encode (2^w) (fun _ : Fin n => 1) := by
  let b := 2^w
  have hb : 1 < b := Nat.one_lt_two_pow hw.ne'
  suffices b^n-1 = (b-1) * encode b (fun _ : Fin n => 1) by
    rw [ones,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul]
    change (b^n-1)/(b-1) = _
    rw [this,Nat.mul_div_cancel_left _ (by omega)]
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [pow_succ',encode,mul_add,mul_one,mul_left_comm (b-1) b,← ih,Nat.mul_sub,mul_one]
    have le : b*1 ≤ b*b^n := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_one] at le
    omega

theorem ones_times (n x : ℕ) (hw : 0 < w) :
    ones w n * x = encode (2^w) (fun _ : Fin n => x) := by
  rw [ones_eq _ hw,mul_comm,← encode_mul]
  simp only [mul_one]

theorem window (x : ℕ) {t k : ℕ} (h : k+t ≤ w) :
    ((x % 2^w) >>> k) % 2^t = (x >>> k) % 2^t := by
  have e : 2^w = 2^k * (2^t * 2^(w-(k+t))) := by
    rw [← mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le h]
  rw [e,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem low_bits (a v : ℕ) (j : Fin l) (h : v < 2^w) :
    ((a &&& encode (2^w) (fun _ : Fin l => v)) >>> (w*j.val)) % 2^w =
    (a >>> (w*j.val)) % 2^w &&& v := by
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  congr 1
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  exact PaperOnePacked.extract (Nat.pow_pos (by decide)) _ (fun _ => h) j

def expand (w r l c : ℕ) :=
  ((c % 2^(10*r)) * ones (w-10) l) &&& (ones w l * 1023)

theorem expand_eq (c : ℕ) (hw : 10*r+10 ≤ w) (hl : l ≤ r) (hr : 0 < r) :
    expand w r l c = encode (2^w) (fun j : Fin l => weight 10 c j.val) := by
  have v₀ : 0 < w-10 := by omega
  have v₁ : 10 ≤ w := by omega
  have v₂ : 1023 < 2^w := lt_of_lt_of_le (by decide : 1023 < 2^10)
    (Nat.pow_le_pow_right (by decide) v₁)
  have v₃ : c % 2^(10*r) < 2^(w-10) :=
    (Nat.mod_lt _ (Nat.pow_pos (by decide))).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h : expand w r l c < (2^w)^l := by
    rw [expand,ones_times l _ (by omega : 0 < w)]
    exact Nat.and_le_right.trans_lt (encode_lt _ fun _ => v₂)
  refine (reconstruct (Nat.pow_pos (by decide)) _ h).symm.trans ?_
  apply congrArg (encode (2^w))
  funext j
  rw [← pow_mul,← Nat.shiftRight_eq_div_pow,expand,ones_times l _ (by omega : 0 < w),
      low_bits _ _ j v₂]
  change _ &&& (2^10 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 v₁),
    mul_comm (c % _),ones_times l _ v₀,show w*j.val = (w-10)*j.val+10*j.val by
      rw [← add_mul,Nat.sub_add_cancel v₁],Nat.shiftRight_add]
  have b : 10*j.val+10 ≤ 10*r := by omega
  rw [← window _ (show 10*j.val+10 ≤ w-10 by omega)]
  have u : (encode (2^(w-10)) (fun _ : Fin l => c % 2^(10*r)) >>>
      ((w-10)*j.val)) % 2^(w-10) = c % 2^(10*r) := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul 2 (w-10) j.val]
    exact PaperOnePacked.extract (Nat.pow_pos (by decide)) _ (fun _ => v₃) j
  rw [u,window _ b]
  rfl

end
end EPI.Roster.Wide
