import EPI.Packed
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
A small kernel checker for full column rank. Neither an elimination
algorithm nor the program proposing a left inverse is trusted. A different
multiplier can be supplied independently for each output row.
-/
namespace EPI.Packed
open PaperOnePacked
set_option autoImplicit false

structure Layout where
  width : ℕ
  scalar : ℕ
  limit : ℕ

/-- An interval of machine-independent half-open row numbers. -/
def Covered (check : ℕ → ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → ∃ witness, check i witness = true

def batch (check : ℕ → ℕ → Bool) (lo : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs => check lo c && batch check (lo+1) cs

theorem covered_of_batch {check : ℕ → ℕ → Bool} {lo hi : ℕ}
    (cs : List ℕ) (hlen : lo + cs.length = hi)
    (hc : batch check lo cs = true) : Covered check lo hi := by
  induction cs generalizing lo with
  | nil =>
    simp only [List.length_nil,add_zero] at hlen
    exact fun i hi hi' => by omega
  | cons c cs ih =>
    simp only [batch,Bool.and_eq_true] at hc
    simp only [List.length_cons] at hlen
    intro i h₁ h₂
    rcases h₁.eq_or_lt with he|he
    · exact ⟨c,he ▸ hc.1⟩
    · exact ih (lo := lo+1) (by omega) hc.2 i he h₂

theorem Covered.join {check : ℕ → ℕ → Bool} {lo mid hi : ℕ}
    (left : Covered check lo mid) (right : Covered check mid hi) : Covered check lo hi := by
  intro i h₁ h₂
  rcases lt_or_ge i mid with h|h
  · exact left i h₁ h
  · exact right i h h₂

/-- Decoding the multiplier is independent of the slot size of the matrix. -/
def combine (bits c : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (c % (2^bits))*x + combine bits (c >>> bits) xs

def weight (bits c k : ℕ) : ℕ := (c >>> (bits*k)) % (2^bits)

theorem combine_eq {m : ℕ} (bits c : ℕ) (v : Fin m → ℕ) :
    combine bits c (List.ofFn v) = ∑ k, weight bits c k.val * v k := by
  induction m generalizing c with
  | zero => simp [combine]
  | succ m ih =>
    rw [List.ofFn_succ,combine,Fin.sum_univ_succ,ih]
    simp only [weight,Fin.val_zero,mul_zero,Nat.shiftRight_zero,Fin.val_succ,
      Nat.mul_succ,add_comm (_ * _) bits,Nat.shiftRight_add]

/-- The requested row of the product must be the i-th standard vector
modulo p. Q is recomputed by exact natural-number arithmetic. -/
def audit (layout : Layout) (p n : ℕ) (rows : List ℕ) (i c : ℕ) : Bool :=
  let S := combine layout.scalar c rows
  let e := 1 <<< (layout.width*i)
  let Q := (S-e)/p
  let M := mask (2^layout.width) layout.limit n
  (p*Q+e == S) && ((Q &&& M) == Q)

theorem checked_row {m n p bound : ℕ} (l : Layout)
    (small : m * ((2^l.scalar-1) * bound) < 2^l.width)
    (hl : l.limit < 2^l.width) (hh : p*l.limit+1 < 2^l.width)
    (a : Fin m → Fin n → ℕ) (ha : ∀ k j, a k j ≤ bound)
    (i : Fin n) (c : ℕ)
    (hc : audit l p n (List.ofFn (fun k => encode (2^l.width) (a k))) i.val c = true)
    (j : Fin n) :
    ∃ z : ℕ, (∑ k, weight l.scalar c k.val * a k j) =
        p*z + if i = j then 1 else 0 := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq,Nat.shiftLeft_eq,one_mul,pow_mul] at hc
  obtain ⟨z,hz⟩ := row_residues l.width p l.limit hl hh i hc.1.symm hc.2 j
  rw [combine_eq] at hz
  have bd (t : Fin n) : (∑ k, weight l.scalar c k.val * a k t) < 2^l.width := by
    have h : (∑ k, weight l.scalar c k.val * a k t) ≤
        ∑ _ : Fin m, (2^l.scalar-1) * bound := by
      apply Finset.sum_le_sum
      intro k _
      have hw : weight l.scalar c k.val < 2^l.scalar := Nat.mod_lt _ (pow_pos (by decide) _)
      exact Nat.mul_le_mul (by omega) (ha k t)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.trans_lt small
  refine ⟨z,?_⟩
  exact (packedDot (b := 2^l.width) (pow_pos (by decide) _)
    (fun k : Fin m => weight l.scalar c k.val) a bd j).symm.trans hz

/-- A sound checklist for any matrix over a prime field, with bounded
natural representatives that need not be least residues. -/
theorem le_rank {m n p bound : ℕ} [Fact p.Prime] (l : Layout)
    (small : m * ((2^l.scalar-1) * bound) < 2^l.width)
    (hl : l.limit < 2^l.width) (hh : p*l.limit+1 < 2^l.width)
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (a : Fin m → Fin n → ℕ)
    (ha : ∀ k j, a k j ≤ bound) (he : ∀ k j, (a k j : ZMod p) = A k j)
    (rows : List ℕ) (hr : rows = List.ofFn fun k => encode (2^l.width) (a k))
    (hc : Covered (audit l p n rows) 0 n) : n ≤ A.rank := by
  subst rows
  choose c h using (fun i : Fin n => hc i.val (Nat.zero_le _) i.isLt)
  let C : Matrix (Fin n) (Fin m) (ZMod p) := fun i k => weight l.scalar (c i) k.val
  have inverse : C * A = 1 := by
    ext i j : 1
    obtain ⟨z,hz⟩ := checked_row l small hl hh a ha i _ (h i) j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have cast := congrArg (fun x : ℕ => (x : ZMod p)) hz
    simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,he,ZMod.natCast_self,zero_mul,zero_add,
      apply_ite (fun x : ℕ => (x : ZMod p)),Nat.cast_one,Nat.cast_zero] at cast
    exact cast
  have hmul := Matrix.rank_mul_le_right C A
  rw [inverse,Matrix.rank_one,Fintype.card_fin] at hmul
  exact hmul

end EPI.Packed
