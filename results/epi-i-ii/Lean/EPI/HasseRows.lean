import EPI.PackedInverse
import M6OrderedHassePair

/-!
Hasse rows on a staircase of monomials. A block (b,t) denotes the
columns X^a Y^b with 0 ≤ a < t. The proof uses separation of the two
binomial factors. Only one power series in X is needed per row, truncated
to the desired length in each block.
-/
namespace EPI.Hasse
open EPI.Packed PaperOneIntegerMinor PaperOneOrderedPair
set_option autoImplicit false

abbrev Blocks := List (ℕ × ℕ)
abbrev Tag := ℕ × ℕ × ℕ
abbrev Sites := ℕ → ℕ × ℕ

def columns (g : Blocks) : List (ℕ × ℕ) :=
  g.flatMap fun t => (List.range t.2).map fun a => (a,t.1)

def admissible (d : ℕ) (g : Blocks) : Bool :=
  g.all fun t => decide (t.2 + t.1 ≤ d)

theorem column_bound {d : ℕ} {g : Blocks} (h : admissible d g = true)
    {c : ℕ × ℕ} (hc : c ∈ columns g) : c.1 + c.2 < d := by
  obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact lt_of_lt_of_le (Nat.add_lt_add_right (List.mem_range.mp ha) t.1)
    (of_decide_eq_true (List.all_eq_true.mp h t ht))

/-- Exact division in ℕ, before taking any residue. This also covers
exponents exceeding the residue characteristic. -/
def binom (a k : ℕ) : ℕ :=
  if k ≤ a then a.factorial / (k.factorial * (a-k).factorial) else 0

theorem binom_eq (a k : ℕ) : binom a k = a.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def factor (p x k a : ℕ) : ℕ := x^(a-k) * binom a k % p

def coefficient (p : ℕ) (z : Sites) (r : Tag) (c : ℕ × ℕ) : ℕ :=
  factor p (z r.1).2 r.2.2 c.2 * factor p (z r.1).1 r.2.1 c.1

theorem coefficient_le {p : ℕ} (hp : 0 < p) (z : Sites) (r : Tag) (c : ℕ × ℕ) :
    coefficient p z r c ≤ (p-1)*(p-1) := by
  have h (x k a : ℕ) : factor p x k a ≤ p-1 := Nat.le_pred_of_lt (Nat.mod_lt _ hp)
  exact Nat.mul_le_mul (h _ _ _) (h _ _ _)

def marks (N : ℕ) (z : Sites) : Fin N → ℤ × ℤ :=
  fun i => ((z i.val).1,(z i.val).2)

abbrev orders (N : ℕ) (u : ℕ → ℕ) : Fin N → ℕ := fun i => u i.val

def label {N : ℕ} {u : ℕ → ℕ} (r : Tag) (hs : r.1 < N)
    (ht : r.2.1 + r.2.2 < u r.1) : Rows (orders N u) :=
  ⟨⟨r.1,hs⟩,pairCol r.2 ht⟩

theorem cast_factor (p x k a : ℕ) :
    (factor p x k a : ZMod p) = ((idigit (x : ℤ) a k : ℤ) : ZMod p) := by
  simp only [factor,ZMod.natCast_mod,binom_eq,idigit,Nat.cast_mul,Nat.cast_pow,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem coefficient_cast {N d p : ℕ} {u : ℕ → ℕ} (z : Sites) (r : Tag) (c : ℕ × ℕ)
    (hs : r.1 < N) (ht : r.2.1 + r.2.2 < u r.1) (hc : c.1+c.2 < d) :
    (coefficient p z r c : ZMod p) =
      ((integral (marks N z) (orders N u) d).map (Int.castRingHom (ZMod p)))
        (label r hs ht) (pairCol c hc) := by
  rw [Matrix.map_apply,label,integerEntry]
  simp only [coefficient,Nat.cast_mul,cast_factor,Int.coe_castRingHom,Int.cast_mul,marks]
  exact mul_comm _ _

def axis (B p d x k : ℕ) : ℕ := word B ((List.range d).map (factor p x k))

theorem axis_prefix {B p d : ℕ} (hp : 0 < p) (hB : p ≤ B) (x k t : ℕ) (ht : t ≤ d) :
    axis B p d x k % B^t = axis B p t x k := by
  unfold axis
  rw [word_prefix, ← List.map_take, List.take_range, min_eq_left ht]
  · intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact (Nat.mod_lt _ hp).trans_le hB
  · simpa using ht

/-- The multiplier for each block is the y-direction Hasse coefficient.
The x-direction is truncated by one remainder on the packed natural. -/
def packedRow (B p d : ℕ) (z : Sites) (g : Blocks) (r : Tag) : ℕ :=
  let w := axis B p d (z r.1).1 r.2.1
  g.foldr (fun t acc =>
    factor p (z r.1).2 r.2.2 t.1 * (w % B^t.2) + B^t.2 * acc) 0

theorem packedRow_eq {B p d : ℕ} (hp : 0 < p) (hB : p ≤ B) (z : Sites) (r : Tag)
    {g : Blocks} (hg : admissible d g = true) :
    packedRow B p d z g r = word B ((columns g).map (coefficient p z r)) := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    have had : t.2 + t.1 ≤ d ∧ admissible d g = true := by
      simpa [admissible] using hg
    have xt := axis_prefix hp hB (z r.1).1 r.2.1 t.2
      (le_trans (Nat.le_add_right _ _) had.1)
    change factor p (z r.1).2 r.2.2 t.1 * (axis B p d (z r.1).1 r.2.1 % B^t.2) +
      B^t.2 * packedRow B p d z g r = _
    have col : columns (t :: g) =
        ((List.range t.2).map fun a => (a,t.1)) ++ columns g := rfl
    rw [xt,ih had.2,col,List.map_append,word_append,List.length_map,List.length_map,
      List.length_range,axis,← word_scale,List.map_map,List.map_map]
    rfl

/-- Each input row must represent some labelled differential. Full rank
will rule out duplications, so there is no permutation oracle. -/
def checkRow (B p d N : ℕ) (u : ℕ → ℕ) (z : Sites) (g : Blocks) (w : ℕ) (r : Tag) : Bool :=
  decide (r.1 < N) && decide (r.2.1 + r.2.2 < u r.1) &&
    (w == packedRow B p d z g r)

def Matches {α : Type*} (test : ℕ → α → Bool) (rows : List ℕ) : Prop :=
  ∀ w ∈ rows, ∃ r, test w r = true

def compareRows {α : Type*} (test : ℕ → α → Bool) : List ℕ → List α → Bool
  | [], [] => true
  | x :: xs, t :: ts => test x t && compareRows test xs ts
  | _,_ => false

theorem matches_of_compare {α : Type*} {test : ℕ → α → Bool} {rows : List ℕ}
    (tags : List α) (h : compareRows test rows tags = true) : Matches test rows := by
  induction rows generalizing tags with
  | nil => simp [Matches]
  | cons x xs ih =>
    cases tags with
    | nil => simp [compareRows] at h
    | cons t ts =>
      simp only [compareRows,Bool.and_eq_true] at h
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨t,h.1⟩
      · exact ih ts h.2 w hw

theorem Matches.append {α : Type*} {test : ℕ → α → Bool} {a b : List ℕ}
    (ha : Matches test a) (hb : Matches test b) : Matches test (a ++ b) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (ha w) (hb w)

end EPI.Hasse
