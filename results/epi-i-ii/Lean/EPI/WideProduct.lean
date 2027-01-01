import EPI.WideInterleave

/-! Compute several combinations of packed columns at once. A multiplier
is encoded by column, with one field per combination. The resulting
representation is identical to separate calls of the original checker. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def total (bits mult msk : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | c, x::xs =>
      (((c % 2^bits) * mult) &&& msk) * x + total bits mult msk (c >>> bits) xs

def bundle (w r l c : ℕ) (rows : List ℕ) :=
  total (10*r) (ones (w-10) l) (ones w l * 1023) c rows

def coeffAt (r c j k : ℕ) := weight 10 (c >>> (10*r*k)) j

def lane (m r c j : ℕ) := encode (2^10) (fun k : Fin m => coeffAt r c j k.val)

variable {w r l m : ℕ}

theorem lane_eq (c j : ℕ) (k : Fin m) :
    weight 10 (lane m r c j) k.val = coeffAt r c j k.val := by
  have h (k : Fin m) : coeffAt r c j k.val < 2^10 :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [Packed.weight,Nat.shiftRight_eq_div_pow,pow_mul,lane]
  exact PaperOnePacked.extract (by decide) _ h k

theorem bundle_sum (w r l c : ℕ) (v : Fin m → ℕ) :
    bundle w r l c (List.ofFn v) =
      ∑ k : Fin m, expand w r l (c >>> (10*r*k.val)) * v k := by
  induction m generalizing c with
  | zero => simp [bundle,total]
  | succ m ih =>
    rw [List.ofFn_succ,bundle,total,Fin.sum_univ_succ,← bundle,ih]
    rw [Fin.val_zero,mul_zero,Nat.shiftRight_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.val_succ,Nat.mul_succ,add_comm (_ * _) (10*r),Nat.shiftRight_add]

theorem bundle_eq (c : ℕ) (v : Fin m → ℕ)
    (hw : 10*r+10 ≤ w) (hl : l ≤ r) (hr : 0 < r) :
    bundle w r l c (List.ofFn v) = encode (2^w)
      (fun i : Fin l => combine 10 (lane m r c i.val) (List.ofFn v)) := by
  let a := fun (k : Fin m) (i : Fin l) => coeffAt r c i.val k.val
  have e (i : Fin l) : combine 10 (lane m r c i.val) (List.ofFn v) = ∑ k, v k * a k i := by
    rw [combine_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [lane_eq,mul_comm]
  rw [bundle_sum,funext e,PaperOnePacked.weighted]
  apply Finset.sum_congr rfl
  intro k _
  rw [expand_eq _ hw hl hr,mul_comm]
  rfl

theorem bundle_lane (c : ℕ) (rows : List ℕ) (hw : 10*r+10 ≤ w)
    (hl : l ≤ r) (hr : 0 < r) (bd : ∀ v, combine 10 v rows < 2^w) (i : Fin l) :
    (bundle w r l c rows >>> (w*i.val)) % 2^w =
      combine 10 (lane rows.length r c i.val) rows := by
  have e := bundle_eq c rows.get hw hl hr
  rw [List.ofFn_get] at e
  rw [e,Nat.shiftRight_eq_div_pow,pow_mul 2 w i.val]
  exact PaperOnePacked.extract (Nat.pow_pos (by decide)) _ (fun _ => bd _) i

end
end EPI.Roster.Wide
