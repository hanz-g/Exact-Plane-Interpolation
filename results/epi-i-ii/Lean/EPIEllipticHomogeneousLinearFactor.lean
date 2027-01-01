import EPIEllipticHomogeneousEvaluation

/-! Multiplication by a linear form uses two shifts of the coefficient vector. The two boundary entries are zero-padded. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}


def attach (l r : S) (v : Fin (n+1) → S) (i : Fin (n+2)) : S :=
  l * Fin.snoc (α:=fun _ => S) v 0 i + r * Fin.cons (α:=fun _ => S) 0 v i

theorem form_snoc (φ : S →+* R) (a : S) (v : Fin (n+1) → S) (x y : R) :
    form φ (fun j : Fin (n+2) => a * Fin.snoc (α:=fun _ => S) v 0 j) x y = φ a * x * form φ v x y := by
  rw [form,Fin.sum_univ_castSucc,form,Finset.mul_sum]
  simp only [Fin.snoc_last,mul_zero,map_zero,zero_mul,add_zero,Fin.snoc_castSucc,
    map_mul,Fin.val_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show n+1-i.val = n-i.val+1 by omega,pow_succ]
  ring

theorem form_cons (φ : S →+* R) (a : S) (v : Fin (n+1) → S) (x y : R) :
    form φ (fun j : Fin (n+2) => a * Fin.cons (α:=fun _ => S) 0 v j) x y = φ a * y * form φ v x y := by
  rw [form,Fin.sum_univ_succ,form,Finset.mul_sum]
  simp only [Fin.cons_zero,mul_zero,map_zero,zero_mul,zero_add,Fin.cons_succ,
    map_mul,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem form_attach (φ : S →+* R) (l r : S) (v : Fin (n+1) → S) (x y : R) :
    form φ (attach l r v) x y = (φ l * x + φ r * y) * form φ v x y := by
  rw [add_mul,← form_snoc,← form_cons,← form_add]
  rfl

end
end EPI.Elliptic.Homogeneous
