import EPI.OrbitJets
import EPI.HasseCertificate

/-! Packed Hasse rows for an arithmetic progression of X exponents in
one character. A triple (b,a,t) stands for X^(a+l*i) Y^b, i<t. -/
namespace EPI.Orbit
open EPI.Packed EPI.Hasse PaperOnePacked PaperOneIntegerMinor PaperOneOrderedPair
open BiranII EPIShared.ActualAtSitesMatrix
set_option autoImplicit false

abbrev Strips := List (ℕ × ℕ × ℕ)

def stripe (l : ℕ) (u : ℕ × ℕ × ℕ) :=
  (List.range u.2.2).map fun i => (u.2.1 + l*i,u.1)

def entries (l : ℕ) (g : Strips) := g.flatMap (stripe l)

def allowed (l q k d s : ℕ) (g : Strips) : Bool :=
  g.all fun u => decide (u.2.2 ≤ s ∧ u.2.1 + l*(u.2.2-1) + u.1 < d ∧
    (u.2.1 + q*u.1) % l = k)

variable {l q k d s : ℕ} {g : Strips}

theorem entry_bound (h : allowed l q k d s g = true) {c : ℕ × ℕ} (hc : c ∈ entries l g) :
    c.1 + c.2 < d ∧ (c.1 + q*c.2) % l = k := by
  obtain ⟨u,hu,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,hd,he⟩ := of_decide_eq_true (List.all_eq_true.mp h u hu)
  have t := Nat.mul_le_mul_left l (Nat.le_sub_one_of_lt (List.mem_range.mp hi))
  constructor
  · change u.2.1 + l*i + u.1 < d
    omega
  · change (u.2.1 + l*i + q*u.1) % l = k
    rw [Nat.add_right_comm,Nat.add_mul_mod_self_left,he]

def progression (l B p s x j a : ℕ) :=
  word B ((List.range s).map fun i => factor p x j (a + l*i))

theorem progression_prefix {B p : ℕ} (hp : 0 < p) (hB : p ≤ B) (x j a t : ℕ) (ht : t ≤ s) :
    progression l B p s x j a % B^t = progression l B p t x j a := by
  unfold progression
  rw [word_prefix,← List.map_take,List.take_range,min_eq_left ht]
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (Nat.mod_lt _ hp).trans_le hB
  · simpa using ht

def rowWord (l B p s : ℕ) (z : Sites) (g : Strips) (r : Tag) : ℕ :=
  g.foldr (fun u acc =>
    factor p (z r.1).2 r.2.2 u.1 *
      (progression l B p s (z r.1).1 r.2.1 u.2.1 % B^u.2.2) + B^u.2.2 * acc) 0

theorem rowWord_eq {B p : ℕ} (hp : 0 < p) (hB : p ≤ B) (z : Sites) (r : Tag)
    (hg : allowed l q k d s g = true) :
    rowWord l B p s z g r = word B ((entries l g).map (coefficient p z r)) := by
  induction g with
  | nil => rfl
  | cons u g ih =>
    have had : (u.2.2 ≤ s ∧ u.2.1 + l*(u.2.2-1) + u.1 < d ∧
        (u.2.1 + q*u.1)%l = k) ∧ allowed l q k d s g = true := by
      simpa [allowed] using hg
    change factor p (z r.1).2 r.2.2 u.1 *
      (progression l B p s (z r.1).1 r.2.1 u.2.1 % B^u.2.2) +
        B^u.2.2 * rowWord l B p s z g r = _
    have col : entries l (u::g) = stripe l u ++ entries l g := rfl
    rw [progression_prefix hp hB _ _ _ _ had.1.1,ih had.2,col,List.map_append,word_append,stripe,
      List.length_map,List.length_map,List.length_range,progression,← word_scale,
      List.map_map,List.map_map]
    rfl

def checkOrbitRow (l B p s N : ℕ) (u : ℕ → ℕ) (z : Sites) (g : Strips)
    (w : ℕ) (r : Tag) : Bool :=
  decide (r.1 < N) && decide (r.2.1 + r.2.2 < u r.1) && (w == rowWord l B p s z g r)

end EPI.Orbit
