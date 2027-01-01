import EPIEllipticHomogeneousGrading

/-! All powers of either line can be multiplied even in degree zero on the binary side. The initial scalar must have positive degree. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

variable {G : Type*} [CommGroup G]

namespace System
variable (M : System G S) {q a b c : G} {d : ℕ} {l r : S} {v : Fin (n+1) → S}


theorem row_extend (hd : 0 < d) (h : M.Row q a d v)
    (hl : M.has c 1 l) (hr : M.has (c*q) 1 r) (t : ℕ) :
    M.Row q (a*c^t) (d+t) (extend l r v t) := by
  induction t with
  | zero => simpa [extend] using h
  | succ t ih =>
    rw [extend,pow_succ,← mul_assoc]
    exact M.row_attach (d:=d+t) (by omega) ih hl hr

theorem row_transport (e : m = n) {w : Fin (m+1) → S} (h : M.Row q a d w) :
    M.Row q a d ((congrArg (fun t => Fin (t+1) → S) e).mp w) := by
  subst n
  exact h

theorem row_term {u w y : S} (hd : 0 < d) (k : Fin (n+1))
    (hl : M.has c 1 l) (hr : M.has (c*q) 1 r)
    (hu : M.has 1 1 u) (hw : M.has q 1 w) (hy : M.has (a/c^k.val) d y) :
    M.Row q a (d+n) (term l r u w y k) := by
  have h : M.Row (n:=0) q (a/c^k.val) d (fun _ => y) := by
    intro i
    rw [show i.val = 0 by omega,pow_zero,mul_one]
    exact hy
  have e := M.row_extend hd h hl hr k.val
  rw [div_mul_cancel] at e
  have g := M.row_extend (by omega) e hu (by rwa [one_mul]) (n-k.val)
  rw [one_pow,mul_one,show d+k.val+(n-k.val) = d+n by omega] at g
  exact M.row_transport (by omega) g

end System

end
end EPI.Elliptic.Homogeneous
