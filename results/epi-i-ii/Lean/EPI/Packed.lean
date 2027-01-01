import M6KernelSemantic
import Mathlib.Tactic.Ring

/-!
Packed row arithmetic for arbitrary matrix dimensions.
The old kernel certificate provided encode, extract, weighted and packedDot.
Here a single exact quotient and a bit mask certify a whole row of a left
inverse. Both the original inputs and the quotient have no carries.
All computations in this module are on natural numbers.
-/
namespace EPI.Packed
open PaperOnePacked
set_option autoImplicit false

/-- Little-endian coding of a variable-length row. -/
def word (B : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun x tail => x + B * tail) 0

variable {n B : ℕ}

theorem word_ofFn (B : ℕ) (f : Fin n → ℕ) : word B (List.ofFn f) = encode B f := by
  induction n with
  | zero => simp [word,encode]
  | succ n ih =>
    rw [List.ofFn_succ]
    change f 0 + B * word B _ = _
    rw [ih]
    rfl

theorem word_append (B : ℕ) (l r : List ℕ) :
    word B (l ++ r) = word B l + B^l.length * word B r := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    change a + B * word B (l ++ r) = (a + B * word B l) + _ * _
    rw [ih,List.length_cons,pow_succ]
    ring

theorem word_scale (B c : ℕ) (l : List ℕ) :
    word B (l.map (fun x => c*x)) = c * word B l := by
  induction l with
  | nil => simp [word]
  | cons x xs ih =>
    change c*x + B * word B _ = c * (x + B * word B xs)
    rw [ih]
    ring

theorem word_lt (l : List ℕ) (h : ∀ x ∈ l, x < B) :
    word B l < B ^ l.length := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := Nat.mul_le_mul_left B (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,pow_succ']
    rw [Nat.mul_succ] at h₂
    change a + B * word B l < _
    omega

theorem word_prefix (l : List ℕ) (h : ∀ x ∈ l, x < B)
    (k : ℕ) (hk : k ≤ l.length) : word B l % B^k = word B (l.take k) := by
  have ht : (l.take k).length = k := by simp only [List.length_take,min_eq_left hk]
  have hu := word_lt (B := B) (l.take k) (fun x hx => h x (List.mem_of_mem_take hx))
  rw [ht] at hu
  have e := word_append B (l.take k) (l.drop k)
  rw [List.take_append_drop,ht] at e
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]

theorem encode_lt (f : Fin n → ℕ) (h : ∀ i, f i < B) :
    encode B f < B^n := by
  rw [← word_ofFn]
  have hh : ∀ x ∈ List.ofFn f, x < B := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i
  simpa only [List.length_ofFn] using word_lt _ hh

theorem reconstruct (hb : 0 < B) (v : ℕ) (hv : v < B^n) :
    encode B (fun i : Fin n => v / B^i.val % B) = v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at hv
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv)).symm
  | succ n ih =>
    rw [pow_succ] at hv
    have hh := ih (v/B) ((Nat.div_lt_iff_lt_mul hb).mpr hv)
    simp only [encode,Fin.val_zero,pow_zero,Nat.div_one,Fin.val_succ]
    simp_rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hh,Nat.mod_add_div]

theorem encode_add (B : ℕ) (f g : Fin n → ℕ) :
    encode B (fun i => f i + g i) = encode B f + encode B g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encode]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    ring

theorem encode_mul (B c : ℕ) (f : Fin n → ℕ) :
    encode B (fun i => c * f i) = c * encode B f := by
  rw [← word_ofFn,← word_ofFn,← word_scale,List.map_ofFn]
  rfl

theorem encode_zero (B n : ℕ) : encode B (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem encode_unit (B : ℕ) (i : Fin n) :
    encode B (fun j => if i = j then 1 else 0) = B^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [encode,Ne.symm (Fin.succ_ne_zero _),encode_zero]
    · simp only [encode,Fin.succ_ne_zero, Fin.succ_inj, ite_false, zero_add,
        Fin.val_succ, pow_succ', ih k]

/-- A bit mask repeated once per column. -/
def mask (B limit n : ℕ) : ℕ := word B (List.replicate n limit)

theorem mask_eq (B limit n : ℕ) :
    mask B limit n = encode B (fun _ : Fin n => limit) := by
  rw [← word_ofFn]
  simp [mask, List.ofFn_const]

theorem mask_bound (w limit : ℕ) (hl : limit < 2^w) {v : ℕ}
    (h : v &&& mask (2^w) limit n = v) :
    v < (2^w)^n ∧ ∀ i : Fin n, v / (2^w)^i.val % (2^w) ≤ limit := by
  rw [mask_eq] at h
  have hb : 0 < 2^w := pow_pos (by decide) _
  refine ⟨h.ge.trans_lt (Nat.and_le_right.trans_lt (encode_lt _ (fun _ => hl))),?_⟩
  intro i
  have eq := congrArg (fun x => (x >>> (w*i.val)) % (2^w)) h
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow] at eq
  simp only [Nat.shiftRight_eq_div_pow,pow_mul] at eq
  exact eq.ge.trans (Nat.and_le_right.trans_eq (extract hb _ (fun _ => hl) i))

/-- The digits of a packed sum are the requested Kronecker row modulo p.
The mask limits all quotient digits, so neither multiplication by p nor
addition of the diagonal 1 carries into an adjacent slot. -/
theorem row_residues (w p limit : ℕ) (hl : limit < 2^w) (hh : p*limit+1 < 2^w)
    (i : Fin n) {S Q : ℕ} (hs : S = p*Q + (2^w)^i.val)
    (hm : Q &&& mask (2^w) limit n = Q) (j : Fin n) :
    ∃ z : ℕ, S / (2^w)^j.val % (2^w) = p*z + if i = j then 1 else 0 := by
  obtain ⟨hQ,hd⟩ := mask_bound w limit hl hm
  let D := fun t : Fin n => Q / (2^w)^t.val % (2^w)
  have hb : 0 < 2^w := pow_pos (by decide) _
  have hw : encode (2^w) (fun t => p * D t + (if i = t then 1 else 0)) = S := by
    rw [encode_add _ (fun t => p * D t) (fun t => if i = t then 1 else 0),
      encode_mul,encode_unit,hs]
    exact congrArg (fun q => p*q+(2^w)^i.val) (reconstruct hb _ hQ)
  have small (t : Fin n) : p * D t + (if i = t then 1 else 0) < 2^w := by
    have hlt : p * D t ≤ p * limit := Nat.mul_le_mul_left _ (hd t)
    split <;> omega
  refine ⟨D j,?_⟩
  rw [← hw]
  exact extract hb _ small j

end EPI.Packed
