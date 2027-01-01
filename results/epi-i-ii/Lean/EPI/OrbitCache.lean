import EPI.OrbitFortyOne

/-! Avoid recomputing the same strided word at different syntactic
offsets. This is a definitional hashing optimization for kernel reduction.
The last branch retains the general case for arbitrary offsets. -/
namespace EPI.Orbit
open EPI.Hasse
set_option autoImplicit false

def reuse (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a == 0 then f 0 else if a == 1 then f 1 else
  if a == 2 then f 2 else if a == 3 then f 3 else
  if a == 4 then f 4 else f a

theorem reuse_eq (f : ℕ → ℕ) : reuse f = f := by
  funext i
  unfold reuse
  split_ifs with h₀ h₁ h₂ h₃ h₄
  · rw [beq_iff_eq.mp h₀]
  · rw [beq_iff_eq.mp h₁]
  · rw [beq_iff_eq.mp h₂]
  · rw [beq_iff_eq.mp h₃]
  · rw [beq_iff_eq.mp h₄]
  · rfl

def fastWord (l B p s : ℕ) (z : Sites) (g : Strips) (r : Tag) : ℕ :=
  let w := reuse (progression l B p s (z r.1).1 r.2.1)
  g.foldr (fun u acc =>
    factor p (z r.1).2 r.2.2 u.1 *
      (w u.2.1 % B^u.2.2) + B^u.2.2 * acc) 0

def fastCheck (l B p s N : ℕ) (u : ℕ → ℕ) (z : Sites) (g : Strips)
    (w : ℕ) (r : Tag) : Bool :=
  decide (r.1 < N) && decide (r.2.1 + r.2.2 < u r.1) && (w == fastWord l B p s z g r)

theorem checked_rows {l B p s N : ℕ} {u : ℕ → ℕ} {z : Sites} {g : Strips}
    {rows : List ℕ} (h : Matches (fastCheck l B p s N u z g) rows) :
    Matches (checkOrbitRow l B p s N u z g) rows := by
  have he : fastCheck l B p s N u z g = checkOrbitRow l B p s N u z g := by
    funext w r
    simp only [fastCheck,fastWord,reuse_eq,checkOrbitRow,rowWord]
  rwa [he] at h

end EPI.Orbit
