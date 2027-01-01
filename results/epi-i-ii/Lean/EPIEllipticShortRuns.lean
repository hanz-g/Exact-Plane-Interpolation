import EPIEllipticBothProfiles

/-! Every run has at most two entries. Reflection acts on the runs, including the middle run. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}

def weight (N : ℤ) (l : ℕ → ℤ) (i : ℕ) := N - i - l i

namespace Balanced
variable (p : Balanced n h l) {N : ℤ}
include p

theorem lt (t : i ≤ n) : l i < h := by
  have := p.comp i t
  have := p.positive (n-i) (by omega)
  omega

theorem adjacent (t : i+1 ≤ n) :
    weight N l (i+1) ≤ weight N l i ∧ weight N l i ≤ weight N l (i+1)+1 := by
  have := p.gentle (show i ≤ i+1 by omega) t (by omega)
  unfold weight
  omega

theorem decreases (e : i ≤ j) (u : j ≤ n) :
    weight N l j ≤ weight N l i ∧ weight N l i ≤ weight N l j + ((j:ℤ)-i) := by
  induction j, e using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have := ih (by omega)
    have := p.adjacent (N:=N) u
    omega

theorem short (_e : i ≤ j) (u : j ≤ n) (r : weight N l i = weight N l j) :
    j ≤ i+1 := by
  by_contra! v
  have d := (p.decreases (N:=N) (show i+2 ≤ j by omega) u).1
  have a := p.gentle (show i ≤ i+2 by omega) (by omega) le_rfl
  unfold weight at d r
  omega

theorem reflected (t : i ≤ n) (d : 2*N = n+h) :
    weight N l (n-i) = -weight N l i := by
  have := p.comp i t
  unfold weight
  omega
end Balanced

end
end EPI.Elliptic
