import EPIEllipticHomogeneousGradedPowers

/-! The coefficient multiplier in each row is independent of the chosen mixture of the two linear forms. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

variable {G : Type*} [CommGroup G]

namespace System
variable (M : System G S) {q a b c : G} {d : ℕ} {l r : S} {v : Fin (n+1) → S}


theorem has_sum {ι : Type*} (s : Finset ι) (hd : 0 < d) {w : ι → S}
    (h : ∀ i, M.has a d (w i)) : M.has a d (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact M.zero _ _ hd
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact M.add (h i) ih

theorem row_change {u w : S} (hd : 0 < d)
    (hl : M.has c 1 l) (hr : M.has (c*q) 1 r)
    (hu : M.has 1 1 u) (hw : M.has q 1 w)
    (hv : ∀ k, M.has (a/c^k.val) d (v k)) :
    M.Row q a (d+n) (changeBasis l r (-u) (-w) v) := by
  intro i
  rw [changeBasis,Finset.sum_apply]
  exact M.has_sum _ (by omega) (fun k => M.row_term hd k hl hr (M.neg hu) (M.neg hw) (hv k) i)

end System

end
end EPI.Elliptic.Homogeneous
