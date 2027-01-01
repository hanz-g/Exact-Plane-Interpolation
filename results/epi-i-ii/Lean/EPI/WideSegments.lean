import EPI.WideColumn
import EPI.NestedCertificate

/-! A segment selects adjacent coefficients from one jet or one
matching polynomial. Only the small selector and the packed column are
evaluated while checking the certificate. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Roster.Five EPI.Sextic EPI.Roster.Rect
variable {u : ℤ} {L H w i j : ℕ}

inductive Family where
  | opposite (a : Fin 2) (s : Bool) (r : ℕ)
  | matching (a : Fin 2)

structure Segment where
  fam : Family
  start : ℕ
  len : ℕ

def valid (u : ℤ) (L : ℕ) (t : Segment) : Bool :=
  t.start + t.len ≤ 227 &&
    t.start + t.len ≤ (match t.fam with
      | .opposite _ _ r => u.toNat-2*r
      | .matching _ => L+1)

def capacity : List Segment → ℕ
  | [] => 0
  | t::ts => t.len + capacity ts

def raw (H : ℕ) (u : ℤ) (w i j : ℕ) (t : Segment) : ℕ :=
  let n := t.start + t.len
  match t.fam with
  | .opposite a s r => jetWord n i j r a s
  | .matching a => matchWord n H u w i j a

def piece (H : ℕ) (u : ℤ) (w i j : ℕ) (t : Segment) : ℕ :=
  (raw H u w i j t >>> (32*t.start)) % 2^(32*t.len)

def row (H : ℕ) (u : ℤ) (w i j : ℕ) : List Segment → ℕ
  | [] => 0
  | t::ts => piece H u w i j t + (row H u w i j ts <<< (32*t.len))

def codes (H : ℕ) (u : ℤ) (w : ℕ) (ss : List Segment) (cs : List Tag) :=
  cs.map fun c => row H u w c.1 c.2 ss

def layout : Layout := ⟨32,10,4194303⟩

end
end EPI.Roster.Wide
