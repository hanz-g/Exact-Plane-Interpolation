import EPIEllipticHomogeneousCoefficients

/-! A family of homogeneous coefficient spaces with independent degree and multiplier, allowing auxiliary local data in the coefficient ring. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

variable {G : Type*} [CommGroup G]

structure System (G S : Type*) [CommGroup G] [CommRing S] where
  has : G → ℕ → S → Prop
  zero : ∀ a d, 0 < d → has a d 0
  add : ∀ {a d x y}, has a d x → has a d y → has a d (x+y)
  neg : ∀ {a d x}, has a d x → has a d (-x)
  mul : ∀ {a b d e x y}, has a d x → has b e y → has (a*b) (d+e) (x*y)

namespace System
variable (M : System G S) {q a b c : G} {d : ℕ} {l r : S} {v : Fin (n+1) → S}


def Row (q a : G) (d : ℕ) (v : Fin (n+1) → S) : Prop :=
  ∀ i, M.has (a*q^i.val) d (v i)

theorem row_snoc (hd : 0 < d) (h : M.Row q a d v) (i : Fin (n+2)) :
    M.has (a*q^i.val) d (Fin.snoc (α:=fun _ => S) v 0 i) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last];exact M.zero _ _ hd
  | cast j => rw [Fin.snoc_castSucc,Fin.val_castSucc];exact h j

theorem row_cons (hd : 0 < d) (h : M.Row q a d v) (i : Fin (n+2)) :
    M.has (a/q*q^i.val) d (Fin.cons (α:=fun _ => S) 0 v i) := by
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero];exact M.zero _ _ hd
  | succ j =>
    rw [Fin.cons_succ,Fin.val_succ,pow_succ',← mul_assoc,div_mul_cancel]
    exact h j

theorem row_attach (hd : 0 < d) (h : M.Row q a d v)
    (hl : M.has c 1 l) (hr : M.has (c*q) 1 r) :
    M.Row q (a*c) (d+1) (attach l r v) := by
  intro i
  have u := M.mul hl (M.row_snoc hd h i)
  have w := M.mul hr (M.row_cons hd h i)
  rw [Nat.add_comm 1,mul_left_comm c,← mul_assoc] at u
  rw [Nat.add_comm 1,show c*q*(a/q*q^i.val) = a*c*q^i.val by
    rw [← mul_assoc,mul_assoc c q (a/q),mul_div_cancel,mul_comm c a]] at w
  exact M.add u w

end System

end
end EPI.Elliptic.Homogeneous
